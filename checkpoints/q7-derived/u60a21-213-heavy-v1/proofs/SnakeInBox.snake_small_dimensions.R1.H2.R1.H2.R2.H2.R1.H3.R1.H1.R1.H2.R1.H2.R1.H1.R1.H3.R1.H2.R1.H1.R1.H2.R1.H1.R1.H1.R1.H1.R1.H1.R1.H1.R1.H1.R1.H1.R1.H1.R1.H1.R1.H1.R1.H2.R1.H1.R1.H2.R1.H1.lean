import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 66527500738633)) (leaf 80814775779332)) (.fork (.fork (leaf 4587973) (leaf 132507057823917)) (leaf 4506089))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 61029808201775)) (leaf 39035280089091)) (.fork (leaf 122609976598687) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 99517816152117)) (leaf 98)) (.fork (leaf 4473239) (leaf 4235779))) (.fork (.fork (.fork (leaf 56367819) (leaf 72018481422339)) (leaf 136901614280857)) (.fork (leaf 101716972740661) (leaf 96210421866511))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100617327796375)) (leaf 53331750395977)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4456849)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4243787) (leaf 461630923525)) (leaf 30238650343447)) (.fork (leaf 437334549187) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 139103322218709)) (leaf 43432789811215)) (.fork (leaf 61029808365639) (leaf 4522461))) (.fork (.fork (.fork (leaf 58384741) (leaf 53762445)) (leaf 46440415236)) (.fork (leaf 136905372803273) (leaf 65428391780451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(monoC true 6 3 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4292929)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 871577492225609516479219892256)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4555237)) (leaf 85214231765019)) (.fork (leaf 123709085556881) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 51133264076869)) (leaf 66526426865737)) (.fork (leaf 4440475) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 53926305) (leaf 1010224360840251973481320742936)) (leaf 31339772813337)) (.fork (leaf 4243835) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 123709085573325)) (leaf 4407731)) (.fork (leaf 812149115309177476872504115208) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 649)) (leaf 4555235)) (.fork (leaf 96218744217647) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 443375084243)) (leaf 4260161)) (.fork (leaf 45636067449) (leaf 54483429))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 58384705)) (leaf 55433817)) (.fork (leaf 635) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 53614971)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4227361) (leaf 53332287348761)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 54139323) (leaf 123709085556937)) (leaf 985462536780692576485103419406)) (.fork (leaf 136904298930329) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 466060649233)) (leaf 53332690001951)) (.fork (leaf 136905641205941) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4440501)) (leaf 4440493)) (.fork (leaf 55073325) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 1025081454921766890906921844766)) (leaf 645)) (.fork (leaf 53205321) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 58384681) (leaf 53332287348821)) (leaf 58384743)) (.fork (leaf 128107132035209) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4522495)) (leaf 53332555767885)) (.fork (leaf 53330676293663) (leaf 4276553))) (.fork (.fork (.fork (leaf 49796268086) (leaf 29139004465157)) (leaf 72018749874179)) (.fork (leaf 56628003266567) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 95118829920301)) (leaf 35737416605737)) (.fork (.fork (leaf 54663675) (leaf 4243805)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4506097) (leaf 822053844696854088489839919116)) (leaf 56628003282983)) (.fork (leaf 52212482138) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 688339999733990172990103502854)) (leaf 443509318355)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384695))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 693292363247137775041065943048)) (leaf 136903762026697)) (.fork (leaf 121506572230797) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 132506789388489)) (leaf 464718308107)) (.fork (leaf 1242966761957119472988094644342) (leaf 460288582399))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 4563499)) (leaf 53332287332425)) (.fork (leaf 136901614297269) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 43431850270727)) (leaf 47833655336967)) (.fork (leaf 4489725) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4489613) (leaf 110512261243017)) (leaf 57269049)) (.fork (leaf 4243763) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1084492905179650891422031331382)) (leaf 4227449)) (.fork (.fork (leaf 31339772813353) (leaf 54499815)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4227425) (leaf 127008827564131)) (leaf 4473241)) (.fork (leaf 69827109511271) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 708149458509379421723259224078)) (leaf 44535388905541)) (.fork (leaf 53795217) (leaf 55777923))) (.fork (.fork (.fork (leaf 4587983) (leaf 65427854876743)) (leaf 1143928535577245169356555534414)) (.fork (leaf 30238247673863) (leaf 4456855))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 92919001391241)) (leaf 4227353)) (.fork (.fork (leaf 42334217707533) (leaf 841863304062557166928214392852)) (leaf 172))) (.fork (.fork (.fork (leaf 54696447) (leaf 53331750395921)) (leaf 1148876064014398190837610709072)) (.fork (leaf 4210951) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 57072417)) (leaf 140202833862815)) (.fork (leaf 1079557465668652625655670014100) (leaf 4243789))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4465183)) (leaf 732911280207620468745741565960)) (.fork (leaf 665) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 132506252353741)) (leaf 114912724033613)) (.fork (.fork (leaf 56548065) (leaf 53975463)) (leaf 4522419))) (.fork (.fork (.fork (leaf 42817151055) (leaf 767577834835439091427274276902)) (leaf 101717107974313)) (.fork (leaf 1158785629363652716749034520660) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 841863304062557166928214507588)) (leaf 56171187)) (.fork (leaf 127008828317795) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4571523) (leaf 443777786579)) (leaf 4456945)) (.fork (leaf 101716973494325) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 478275953455)) (leaf 4587977)) (.fork (leaf 106115691372719) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 139104664461493)) (leaf 123709890928845)) (.fork (leaf 16079734143533146123) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 1257824460501553204927940493436)) (leaf 58384685)) (.fork (leaf 136905775308983) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 4473285)) (leaf 435857973953)) (.fork (leaf 437603017411) (leaf 1208304440340565946931072008296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4407683)) (leaf 4424165)) (.fork (.fork (leaf 67626206978075) (leaf 4456903)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440571)) (leaf 58383297)) (.fork (leaf 464449839883) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 55531042054213)) (leaf 35736342749201)) (.fork (leaf 99509896388629) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 35736342732825)) (leaf 118209782210711)) (.fork (leaf 58384761) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4374811)) (leaf 4506061)) (.fork (leaf 105014032031895) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4342041)) (leaf 1153833264669796396540917596242)) (.fork (leaf 132505178595533) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 56154801)) (leaf 4292939)) (.fork (leaf 66526426865689) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 54843921)) (leaf 4211047)) (.fork (leaf 4424149) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4358503)) (leaf 139100905971885)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 56924943)) (leaf 4489627))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4292891)) (leaf 4596271)) (.fork (leaf 135801968418967) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4588003)) (leaf 4587989)) (.fork (leaf 140204578660475) (leaf 4440517))) (.fork (.fork (.fork (leaf 450892194535) (leaf 643)) (leaf 87421577486363)) (.fork (leaf 4432411) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 43891023967)) (leaf 48934106603603)) (.fork (leaf 135804653068499) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4325659) (leaf 46734412161093)) (leaf 70926889394241)) (.fork (leaf 4211023) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 67626072694811)) (leaf 4210999)) (.fork (leaf 53823291506) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 4276569)) (leaf 4260225)) (.fork (leaf 132507057627309) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 455858856691)) (leaf 54532587)) (.fork (.fork (leaf 55614063) (leaf 56515293)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 87421577420827)) (leaf 123709622509769)) (.fork (leaf 439213826761) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 762606125262424593148619816980)) (leaf 124808194449539)) (.fork (leaf 647) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 48934106112023)) (leaf 671)) (.fork (leaf 4210975) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 42280214599)) (leaf 58186665)) (.fork (.fork (leaf 47834058006599) (leaf 4506065)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4227393) (leaf 2163392811492445440261135065858036871672676356)) (leaf 42336097181701)) (.fork (leaf 68727597867061) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 35736342749209)) (leaf 639)) (.fork (leaf 99516339658901) (leaf 53401953))) (.fork (.fork (.fork (leaf 4571561) (leaf 57629541)) (leaf 4522465)) (.fork (leaf 101716973658265) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 54712833)) (leaf 434515632827)) (.fork (.fork (leaf 130307497500845) (leaf 33538661785629)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 455724622579) (leaf 42334217674757)) (leaf 136905372803301)) (.fork (leaf 130303739076653) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 1049828770395719859609753681960)) (leaf 123710025179351)) (.fork (leaf 99515801968661) (leaf 56711925))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 4366867)) (leaf 53582199)) (.fork (leaf 55530505150469) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 53331750363153)) (leaf 99509627953173)) (.fork (leaf 461496689413) (leaf 467805692693))) (.fork (.fork (.fork (leaf 42145980485) (leaf 30239724216359)) (leaf 599)) (.fork (leaf 70927023611969) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 76424849481731)) (leaf 114908697059469)) (.fork (leaf 443643552467) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 1158785629363652716749034913876)) (leaf 41877512257)) (.fork (leaf 123710025162959) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 68725987057749)) (leaf 56631493189671)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 70926889590881)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 58384671)) (leaf 931005867666333555936184696888)) (.fork (leaf 4374813) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1109252612881106658073752371264)) (leaf 139103322218701)) (.fork (leaf 4473267) (leaf 53746059))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 121510330736797)) (leaf 4473301)) (.fork (leaf 4497955) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 70926620958809)) (leaf 53778831)) (.fork (leaf 121510062301325) (leaf 452771472107))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 96211495673871)) (leaf 841863303177095435342177665044)) (.fork (leaf 53331750035473) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 57730333745221)) (leaf 955748349207967563039883952259)) (.fork (leaf 57105189) (leaf 56498907))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4374849)) (leaf 4268551)) (.fork (leaf 473846227747) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 1158785629216065251710269030484)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4276601) (leaf 138003542139035)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 62126769446957)) (leaf 103915996995637)) (.fork (leaf 118208171548823) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 65427989127267)) (leaf 4555181)) (.fork (leaf 44) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 48453926946) (leaf 43433863536647)) (leaf 69826438291503)) (.fork (leaf 105015105871919) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 101717107974297)) (leaf 54876693)) (.fork (leaf 58203051) (leaf 681))) (.fork (.fork (.fork (leaf 4407727) (leaf 56875785)) (leaf 4210991)) (.fork (leaf 112711552868493) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 438945358537)) (leaf 866625127531766708720460546126)) (.fork (leaf 4211071) (leaf 55990941))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 66528305913909)) (leaf 851768033450220264447797690392)) (.fork (leaf 1129071441495703231432567619656) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 66524816023605)) (leaf 72019286728707)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 931005867666333557036501762104)) (leaf 4506063))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4538849)) (leaf 673482905652376172523805573128)) (.fork (leaf 53332555767837) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 51132727140421)) (leaf 98416693764227)) (.fork (leaf 4587981) (leaf 43085619283))) (.fork (.fork (.fork (leaf 476933612333) (leaf 134705544192197)) (leaf 140204444672231)) (.fork (leaf 48856629288) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 713101823203226734181090525200)) (leaf 4407703)) (.fork (.fork (leaf 623) (leaf 4473257)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 127005338443943)) (leaf 4456953)) (.fork (leaf 123709622509721) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 131403384938543)) (leaf 439079592649)) (.fork (leaf 139103322218653) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 120406926254107)) (leaf 4301323)) (.fork (leaf 123710025212113) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 58384687)) (leaf 132507192074449)) (.fork (.fork (leaf 7194383321030331514884) (leaf 473711993635)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 53598585) (leaf 53221707)) (leaf 111610833232003)) (.fork (leaf 4424133) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 95110776004621)) (leaf 45501833335)) (.fork (leaf 4243795) (leaf 4374825))) (.fork (.fork (.fork (leaf 4538779) (leaf 4268551)) (leaf 67626341195803)) (.fork (leaf 4276533) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 85214097530899)) (leaf 132507192058031)) (.fork (leaf 444985893593) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 577)) (leaf 4424093)) (.fork (leaf 119307280507029) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53286355050)) (leaf 4358525)) (.fork (leaf 4235779) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 44964896879) (leaf 633)) (leaf 121510062301261)) (.fork (leaf 1228113899115955198964373258352) (leaf 4292961))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 56695539)) (leaf 4522421)) (.fork (.fork (leaf 123709622493337) (leaf 458677773053)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4538837) (leaf 121510330671253)) (leaf 66526426882133)) (.fork (leaf 4325697) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 451026428647)) (leaf 4309253)) (.fork (leaf 34636696870935) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4407775) (leaf 86322064891931)) (leaf 25839664226311)) (.fork (leaf 4555177) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 673482904471784551806394269704)) (leaf 827006209981051255601953816590)) (.fork (leaf 123709622509781) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4588005) (leaf 48933166964805)) (leaf 47832446984199)) (.fork (leaf 4473335) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 35738356146207)) (leaf 45631544647683)) (.fork (leaf 56187573) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 137997098901595)) (leaf 4506085)) (.fork (leaf 52883652708) (leaf 131404458745903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 135805324288227)) (leaf 5014110)) (.fork (.fork (leaf 4243837) (leaf 4489665)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 16084304263614980227)) (leaf 4571547)) (.fork (leaf 4489693) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 53332690001999)) (leaf 693292364427837485998026178568)) (.fork (leaf 4522451) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4424185) (leaf 140202699514015)) (leaf 14844816416771)) (.fork (leaf 4506055) (leaf 688339999733882083300511727622))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 441898509007)) (leaf 128104447402121)) (.fork (leaf 4276505) (leaf 4243715))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 1247920940039705221737177874552)) (leaf 132506789159081)) (.fork (leaf 861672762837928402911926845516) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 107212249784323)) (leaf 53330676293649)) (.fork (leaf 641) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4440533) (leaf 51129505521691)) (leaf 114912455598217)) (.fork (leaf 56531679) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 48934106505287)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 66527500754985) (leaf 87421711769627)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4555263) (leaf 4211019)) (leaf 851768033450251791294591041608)) (.fork (leaf 128106594902153) (leaf 56627600613383)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 39058595863)) (leaf 70926889607285)) (.fork (leaf 457201197817) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 68727732084829)) (leaf 871577492225609516479488393296)) (.fork (leaf 4522457) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4211039)) (leaf 99517413531813)) (.fork (.fork (leaf 51407077454) (leaf 95115071037483)) (leaf 4276563))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 673482905652448238364382052364)) (leaf 1109271653573455062324326301760)) (.fork (leaf 121509793800269) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 52642485)) (leaf 1084509830362490931464203714614)) (.fork (leaf 50601672770) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 122) (leaf 69827109511223)) (leaf 792339655980340863884071403552)) (.fork (leaf 458812007165) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 127008962797667)) (leaf 139103053652125)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 657)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 454113813233)) (leaf 48933703852103)) (.fork (leaf 58384693) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4473337)) (leaf 4588031)) (.fork (leaf 464852542219) (leaf 4473289))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 106115557138605)) (leaf 970605442699177659059233914888)) (.fork (leaf 4555201) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 931005867666333557035696324664)) (leaf 68725718556749)) (.fork (leaf 1010214688548219814063071363096) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 85221748859011)) (leaf 103915996749877)) (.fork (leaf 53332287348809) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 140204444672215)) (leaf 4588001)) (.fork (leaf 69823216672815) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 34637770743847)) (leaf 24740957888517)) (.fork (leaf 35737953558581) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4391285)) (leaf 4210967)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1262776220732490710621275799678)) (leaf 4325657))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4325753)) (leaf 445254361817)) (.fork (leaf 4432411) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 47830836387863)) (leaf 40669405231)) (.fork (leaf 57662313) (leaf 4424073))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 5021876)) (leaf 846815668756404478836625424406)) (.fork (leaf 935920755438411884356153589818) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 648721082183211673325238550535)) (leaf 4505993)) (.fork (leaf 53330676293661) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4489723) (leaf 140204578889967)) (leaf 250)) (.fork (leaf 4260169) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1163730740281207899548793618518)) (leaf 136904298930377)) (.fork (leaf 4571549) (leaf 4571545))) (.fork (.fork (.fork (leaf 4506083) (leaf 47380054034)) (leaf 4407803)) (.fork (leaf 4391247) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4555259)) (leaf 68726792233005)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 585)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 470893077275) (leaf 851768033450251791294591041560)) (leaf 134705544077493)) (.fork (leaf 56630687948871) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 124807791796355)) (leaf 58006419)) (.fork (leaf 58384725) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 119311441272983)) (leaf 4227357)) (.fork (leaf 37934560485379) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 55974555)) (leaf 46732801122309)) (.fork (leaf 100617059377319) (leaf 4342113))) (.fork (.fork (.fork (leaf 57285435) (leaf 4522395)) (leaf 4489727)) (.fork (leaf 655) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 66524279136309)) (leaf 454248047345)) (.fork (leaf 96214716899371) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 437468783299)) (leaf 1064700371882249584611865968782)) (.fork (leaf 80823433846787) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 42951385169)) (leaf 58384647)) (.fork (.fork (leaf 140202833862871) (leaf 732911281978543932467369508872)) (leaf 54335955))) (.fork (.fork (.fork (leaf 673) (leaf 46574649350)) (leaf 461765157637)) (.fork (leaf 4588017) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4506059)) (leaf 134705812644067)) (.fork (leaf 55528894341157) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4243781)) (leaf 53331750412365)) (.fork (leaf 4424129) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 53385567)) (leaf 54494462076)) (.fork (.fork (leaf 4571573) (leaf 4555257)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4260137) (leaf 1242968575382764907675556167798)) (leaf 4391251)) (.fork (leaf 4506031) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4243717)) (leaf 114912455172233)) (.fork (leaf 53332689936415) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 18144022454287)) (leaf 132505178595473)) (.fork (leaf 35738356211759) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 137997233135739)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4374801) (leaf 30239724199943)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1178586625400023222798062420060)) (leaf 653)) (.fork (leaf 70927023825015) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 139105067032699)) (leaf 4260193)) (.fork (leaf 137997233119323) (leaf 4358465))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 58039191)) (leaf 470758843163)) (.fork (leaf 4325725) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 70927023743041)) (leaf 42336231399437)) (.fork (leaf 70927023349823) (leaf 4456919))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4571571)) (leaf 18144022437905)) (.fork (leaf 132506789388457) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4522453)) (leaf 1158785629363639204299945443412)) (.fork (leaf 58022805) (leaf 478410187567))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 56630151012359)) (leaf 35736342700049)) (.fork (leaf 68727329169461) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4342045)) (leaf 24740152582149)) (.fork (.fork (leaf 4325683) (leaf 136904835899561)) (leaf 4522391))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4358445)) (leaf 105015105904687)) (.fork (leaf 29138736029701) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 990405230067978467210733617168)) (leaf 57088803)) (.fork (leaf 1168683104938148213610415063128) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 43756789853) (leaf 53332287234073)) (leaf 455590388467)) (.fork (leaf 130) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4522393)) (leaf 66528440279095)) (.fork (leaf 21441483431939) (leaf 5021748))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 15971647750865510403)) (leaf 4325755)) (.fork (leaf 931005867408065628105368862776) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 45099130993)) (leaf 120407194820635)) (.fork (leaf 35737416622125) (leaf 133))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 132506252353737)) (leaf 56630151028807)) (.fork (leaf 66527500755017) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 56629748359175)) (leaf 124801482793059)) (.fork (.fork (leaf 4292909) (leaf 47832447000599)) (leaf 4276501))) (.fork (.fork (.fork (leaf 4292893) (leaf 4292973)) (leaf 52231030431771)) (.fork (leaf 631) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 85222151577731)) (leaf 69827243532351)) (.fork (leaf 95115071037453) (leaf 47834057990151))) (.fork (.fork (.fork (leaf 4342099) (leaf 66524279119897)) (leaf 463241732871)) (.fork (leaf 85214231748619) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 95118293082253)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4391295) (leaf 475322802985))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 55040553)) (leaf 85218258313243)) (.fork (leaf 99517816021045) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 119311307448473)) (leaf 436126442177)) (.fork (leaf 25840603750407) (leaf 44025258081))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 99517815234611)) (leaf 4243739)) (.fork (leaf 86322065793051) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 43433863553039)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 42682916941) (leaf 4260113)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 460020114175) (leaf 14844950634499)) (leaf 66527500640329)) (.fork (leaf 123709890896077) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4473305)) (leaf 57731273482279)) (.fork (leaf 1183538385630951721292142985310) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 54352341) (leaf 125908377215173)) (leaf 4505997)) (.fork (leaf 56908557) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 4440541)) (leaf 4301323)) (.fork (.fork (leaf 4473317) (leaf 140204577906811)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4563499) (leaf 445120127705)) (leaf 55056939)) (.fork (leaf 4407711) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4440477)) (leaf 35737953542169)) (.fork (leaf 14844279480323) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 53332555702301)) (leaf 54680061)) (.fork (leaf 871577492225609516479488393248) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4309289)) (leaf 35736342732817)) (.fork (.fork (leaf 120407060602907) (leaf 980510172086854270676569718796)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 625)) (leaf 55958169)) (.fork (leaf 4588027) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 26)) (leaf 70926620958785)) (.fork (leaf 48051224604) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 69823216607263)) (leaf 4260129)) (.fork (leaf 4506001) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4456951)) (leaf 52229017165851)) (.fork (leaf 673482905652448238364382035976) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 827006209981051255601953849414)) (leaf 4358453)) (.fork (leaf 85214097530891) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 4489645)) (leaf 4276521)) (.fork (leaf 44535523123217) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 70927023824991)) (leaf 1178595087991454503742496538716)) (.fork (leaf 970605443289509498214958530568) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 123709622395033)) (leaf 4309317)) (.fork (.fork (leaf 4424177) (leaf 85218258296859)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4506029) (leaf 72019286745091)) (leaf 4407799)) (.fork (leaf 120406926319643) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 881482221023039860632889884708)) (leaf 52822711)) (.fork (leaf 575) (leaf 4424141))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 53025075)) (leaf 57731273269289)) (.fork (leaf 4424105) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930391)) (leaf 29140078370853)) (.fork (leaf 822053845287203943693542834188) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4325757) (leaf 70927023808609)) (leaf 95115071070253)) (.fork (leaf 105015642808479) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 136904835670185)) (leaf 4325661)) (.fork (leaf 131403384741935) (leaf 4227345))) (.fork (.fork (.fork (leaf 40132468775) (leaf 125909316690019)) (leaf 1119161876109595754168954421316)) (.fork (leaf 1059748007188411278803332268172) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4391293)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 58384665) (leaf 86322065875085)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 136903762043093)) (leaf 99513654485013)) (.fork (leaf 95117218521101) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 50064736314)) (leaf 4440573)) (.fork (leaf 4276565) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 70925010329633)) (leaf 139104127393965)) (.fork (leaf 48934106505241) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 70925010280481)) (leaf 132505178546321)) (.fork (leaf 96214716899367) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1109271653573455062323789299776)) (leaf 1163737994057491022557568221270)) (.fork (leaf 53959077) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4489713)) (leaf 629)) (.fork (leaf 693292364427837485998026178580) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4424109) (leaf 4309255)) (leaf 35737416605713)) (.fork (leaf 4391241) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 119310501748873)) (leaf 134705007239381)) (.fork (.fork (leaf 53565813) (leaf 7129)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4571533) (leaf 4227369)) (leaf 140200686117039)) (.fork (leaf 99509359501333) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 140203773255855)) (leaf 55253571)) (.fork (leaf 827006209980988204657079271438) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 117110136348821)) (leaf 473980461859)) (.fork (leaf 46734143692805) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 53332555735117)) (leaf 457066963705)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 58384767)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4358521) (leaf 58219437)) (leaf 1049843277800734667185996464168)) (.fork (leaf 18143888236565) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 66526963769429)) (leaf 4530727)) (.fork (leaf 53008689) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4571585) (leaf 464584073995)) (leaf 58384669)) (.fork (leaf 4440461) (leaf 30239992635415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(limitC h true)⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 72019286777859)) (leaf 66526426767385)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 103916265447477)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 53328528744465)) (leaf 53942691)) (.fork (leaf 4391271) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4358523)) (leaf 69823350956063)) (.fork (leaf 1247920940039705221736103870584) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4555261)) (leaf 4358451)) (.fork (leaf 138003407855771) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 16084238292916330507)) (leaf 1015176725534081272640691126410)) (.fork (leaf 44535388905489) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 99509359386645)) (leaf 96218475782191)) (.fork (leaf 458543538941) (leaf 119311039013061)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 55630449)) (leaf 51944013910)) (.fork (leaf 53332690018391) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 4538845)) (leaf 122606218076311)) (.fork (leaf 4538783) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 29139004497941)) (leaf 615)) (.fork (.fork (leaf 107211712913411) (leaf 106115288703129)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 43435608825863)) (leaf 96214716899343)) (.fork (leaf 4358441) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 95110776053797)) (leaf 105015105675311)) (.fork (leaf 140203907735727) (leaf 4440451))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 812149115899509319876720754696)) (leaf 1084509830362490931463398277174)) (.fork (leaf 140204713140347) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 140200686117023)) (leaf 57645927)) (.fork (leaf 4210971) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 55450203) (leaf 457335431929)) (leaf 4596271)) (.fork (leaf 58399683) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4538765)) (leaf 46843117578)) (.fork (leaf 4325729) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4456959) (leaf 836910939368709853920291733522)) (leaf 4522389)) (.fork (leaf 135801968320663) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 100615985504407)) (leaf 54303183)) (.fork (.fork (leaf 4276503) (leaf 55531042086981)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4424089)) (leaf 56892171)) (.fork (leaf 110511187435657) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 40266702889)) (leaf 1005271996146377638875499642902)) (.fork (leaf 70926889607261) (leaf 4325687))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4456841)) (leaf 125909315919971)) (.fork (leaf 48933703852101) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 30239321546759)) (leaf 58384717)) (.fork (leaf 132506789404841) (leaf 4522493))) (.fork (.fork (.fork (leaf 4456857) (leaf 58384737)) (leaf 56138415)) (.fork (leaf 583) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4243741)) (leaf 822024830477183337389646970892)) (.fork (leaf 31339638497305) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 4309321)) (leaf 812149115899509319876720771140)) (.fork (leaf 4309265) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30f63938bbe98770fac5df4c39809a2efa61bc9f5177d30d63638bbe98670d145df4c31977e00c415a4adb95b62efa617cbbf0dfa0ad2616c9bb177d30ae3478bbe98530bfc5df4c27901a2efa612c4c7177d308e0958bbe984323cc5df4c1f8b422efa60ec209177d306e1f18bbe98332ef43848bbe982f2ef41c08bbe982b22145df4c13977e14dc5de4c11977e25bc5de4c0f977e0a645de4c0d977e1e7c5de4c0b977a11945df4c09977e03145de4c07977e1a6c5de4c05977e0c3c5de4c03977e27ec5de4c01977e0a2c15a4bff977e1e4c15a4ab7956e2efa5fecbbf054a2ef25fdc473177d2fe60688bbe97ef27445df4bf58d4e2efa5f9c31b177d2fc640f8bbe97df1b6c0ee4bed8d12149c2bf877704ca23640ac887311f6113c03e4be3900a0b0a5edc3950a112ed65da858f05f12f661bb8b2d16562f643c889d30b4a296c5e786c517b6137a5f5c8ed0d4a14fc5f485ab08be2fac5da8b8317c20cc423882f9070e163c149813302e62f8a5f5c2eb07aa0be25f1c66517c52fa65c185f117c92f9e142878f16e62ddc4694be58fb22f8e57283dc97c32ec45078b09160e09d40c686eb176d2f7e4e08bdd8b4a27ca5edc92d08492f665e68377017a1e4438085a50c8227cc5a78bc384a2295e4cb8a5714a2294c48584df011e125a52bcbaf118603dc3e9808f1216295c26f4bd797a62f345eb852f1382169443e80bd177627cc128808f1786137c5428b49054d2f0e34a852f1382169405e887d17852f5e5e68bd310fa14bc05e8a89151e2f561538b450c812f4e34a8bcd841e2f464258251132e2f3c5e88a5314ae2f325e8cbd1059e1d74425834104a2274c0478b2909bd2f4607b849711862ebc528890a979f295452c8bcd975e242c5e5c7d311852f2617583d508bd2f1e22a8b51169628a401986230c822a141534bc5884a137a5e1c64117762d3c4f984df04a2023a5e0c25300c92ef64c98bbc977f196c5dec77908792eee5dd8a85151a0a9c5a389d2977719045a28b4d054e2a1c4e94bb988962c143c34bb788962e7c3c34bb593562ece4a78bb1941e0d7a5d7c6db0b812eb63788552975706442a94ba992a6154a5d3c1f90aa52e9611c85529747154c15c81c29743154c45581c2973f154c1cf81c2973b16dc3244b9b844a19225ccc7310c912e5e1fc8648972b01643244b93940219225c8c83d0f6d2e3e4c687b6971b1f143db4b8b89161eda5c4c0eb0f6d2e1e38987b6970b1edc154848097071edc4eb848097031edc411848096ff154c0ec80dc96fb154c1d780dc96f7154c00a80dc96f3154c51a80dc96ef1edc3df839a96eb1edc242839a96e71edc072839a96e31edc459839a96df268c3244b6d87ae19225b5c649006e0ad25b4c6490d660ad25b3c649064a0ad25b2c64910620ad25b1c6490e8a0ad25b0c5ef01b92d7e12c80dc96bb1d8c06e4b5b876203725acca3701b92d5e23780dc96ab03744e688a696a7037418b88a696a3037426d88a6969f037448288a6969b03742dc88a69697037411388a6969303741fd88a6968f037402d88a6968b037450188a6968703743e3839a96830374246839a967f0374076839a967b037445d839a96771bfc3244b3986ea192259bc87b0c912cd61cd852d01b92cce1cd819f01b92cc61cd896301b92cbe1cd862101b92cb61cd88fd00012cae1cd821f00012ca61cd83f300012c9e25d81c2964b07fc0e14b238072070a590c9e703852c7e35b81c2963b0cac0e14b1b80ee070a58cc98303852c5e32681c2962b0afc0e14b138f76070a588c48303852c3e0e18a470aa52c360e1871b0aa52c2e1c981c29613070c1558552960f070c4ee8552960b070c4158552960710cc15a4b0181320ad257fc7e705692bf620a848095f701ec2404af99312120257bc2c109012bd63e0848095e7121c2404af181ce1202577c8b509012bb60d9848095d718fc2404ae9890224243db4ae7890216fc3db4ae5890210ec3db4ae3838604d44534ae1838623e44534adf838616b44534add838608644534adb944a0ad256cc93505692b5e2fb82b495ab1d9c15a4ad388620ad2568c66905692b3e16d82b4959b1f8415a4acb856a01cc3244ac98c960ad2563c2b505761922562c2b501be1922561c2b5115a1922560c2b50aae192255fc2b50392192255ec2b51486192255dc2b50e32192255cc2b5113e192255bc45705692ad629d88a6956706ac4534ab18c66229a557c29d114d2ab63d188a69557119c4534aa98192229a553c9cb114d2a9635088a6954727f44534aa18d9e229a54fc34f114d2a76453876d01b92a6e453809701b92a66453899d01b92a5e33688a6952b229c3f280dc9527229c08280dc9523229c2bd80dc951f229c1dd80dc951b229c01280dc9517229c50b80dc9513229c1b380dc950f229c43680dc950b229c29080dc9507229c26e80009503229c0a1800094ff229c483800094fb229c2de800094f70ad419b864894f3058415a4a77924a0ad253ac5e3056929ce12482b494e31d4c15a4a6f88360ad2536c001010a229a535c0010cae229a534c001058e229a533c5010001299612d800094c70ecc0004a618036000252fc00111ca0e6a52ec1f50001296e000882f0735296600089170735295e00085d107352956000840d0735294e00080710735294600089810735) (ReplayFast.packedGroup 6 0x2f7667981b497772d545a98b5116960ddc5dd8bdf125a0a9c5e2879117ba274a6e6c06b181a218a5dccba317422ec613a8bb119922ee26e5cc91024e1f5442e4d1b81de346a6e4c4cf074d371e538866110b9336e66d88a49b8b21245e74bc195b6327c5678c27094e2f026e1c47b18be25f26dfcc9f185e36fa6e0c7ff0c9e047a6dfc8c5184a170a6decc95023d36ee6488ad10b3a060a6dcc9230f8536de13a867a9b6b2dbc31e4db3830e26a2699c39511452f8e1988d3b0452060416e80290c3a23bc5f1878b17d634ca6d8cb9f1793112c5e482f89b5f0ffc3b0831c9a0b34144514dad830a36326d5cd030015331e2588cc70c8136a65ed8a3c9b4f173415b4d2191da16ac690845e9a7f11d469f838c9b4b1e2c0924da3877202da690cba31a41368662488fb0cdd34866908b050f0e0be46648d9f87aa09d41754d9d987629226ccc5191b31366e25984451b33183c4348bb89b2f329c1114d7195ca35c26cac777020d364e14f85f29b230bb40048b0a9b1f232429f4d8d96de327c44a4d8b9aee117c2d588ec9b1332bc5244d878a72073a6c2c4f30f85360e5f4853e9a7334e41614d8199821df26bfc6030fd6090a6a3cd4711d935f645b87c90a8d35ee057844b176219ea6bcc4b30f0e21a42224d778a3209d417583d505f1358e24d8d630be1357e66685f109360e1c35284710a7e0cc44648d5f0ec935d66598d649a2306e46884bb5976a00625e9c26d17a534ee69d82a29a2b34543324bb78a322eda6b9c9c5145a0be26b8cb8307ba23b417c80fd145a1d944e2872a9adf0b0c6b6c59b0ea135ae1ca85949ad3216c6b3c4cf0005359665c86f9164207aa6b1c2f911da35861ea8d469abf2e8422582f911da183c39584b3145a271269cc3fd1a713576439844e9ab7142c3f54d598196355e0a3839c9a3f32b468f4d55892618241034d53872a1a8a6a8c4b3176f11143078869176d353e653872e988b2cbc6224ccd999a0be26a6c2e50e01348669082f89a97142c2544d2f8dea34ba6a4c72b0ec9351e22f85aa99d333a44bd4d4598fa23a25e7cc4f179d350e66e871e9a830b940a480670c1534fe0a48067128d2efe64d8bbe9a7b273c5024bbd964a2c9c5dfc4210eb22efc09b8bbc9a7728e45dac2d51a2b05cc68a8bb5052534e63018125095234de37a878a9a6b11541bb82e51a4f349c3054d338dea0ff4698c60309512f965f28891007934be141807c97670f545d980ae9a5b14e43694d2b93ca318c35a4d298f5a2092693c067116e05243e4854708e9349623a814900cd348e1dc81749a432e842258bc991da2ec45e485aa9a3f2d0c5bb8b7d0395347607e89749a3725ec68cc77b01ae171c5044d178fb214fa68ac13311d9344e0fb8b6c9a23276411886e1087e2f4a687ccc709621dec50485c701ae25ec0778751040a166c2f0848f0f920e442a387ad08ea20940a4840500ce061c30589a905ca00cc3808455138204b42d28bbb125a2f144e989f304a2338c1614d0d91b221ca685c53903892bce5058af30b91342664c853118461722683ccdd0e1934161ca88f69a07133c0984d01989e06fa67fc147023933f61348cfb916e07443e4889c99e733cc528890b092e2f5c258877b1412171c06b897b01de22da67ccb0d082133de6288b8307161c3418989c91032164461f8b2f16662db267ac183154e099a679cbaf118603dc5eb84b10ef628242e380d712f603bc45b4cf199aa274a677cc4b03b533b63bd88b7141203bc2e3897b01ad33ae2d28791054d33a607788b699b7336c5264ce799c223da672c3a3028e24325e7cc7511492f1652d8bc5179d2eee1bb86c507d216944e087910e022eea671cb2b14ad33861ca8a4c99bf25c41d14cdd8ff207f266dc39500213366526839514792f665968b2b13a6296c5468bcf09be2f642128bbb125a1c0466b86c497bf2a14543864113a61c045ef4cd79382169266ac9f304a12f4e0da88e103422f4a5f2c5f117c9334e22582f91762334617583d4999f33243c34ccd84ea0bac1ea845f0b5623b2665c4b30c1e112a664ca0f0dd52ec65d8818c97672ecc0544cc790fa2f4a5e6c0bd17992f4647a8bd0998b1b6c4a24cc38cea0b82660c7ef095932fe08588da997b16140f64cbb879200ba65cca230df532de1b98878996b14ac0cd4cb392c2187a658c2850f1d32be22880b8995b26e43464cab85fa202a654c4c50251329e1f08044994b27b435e4ca386762112650c4f702c9327e49385e4993b09343ab4c9b883e022a64cc0f3117d325e2b281d6992b28cc3834c9386fe220a648c96d0c59323e14b879c991b14cc5de4c8b834e2ef2644c9691779321e3138bbc990b0a445de4c838f2e2ef2640c6db0bad31fe36d824098fb2ef421c864898f72ef4050864896df2dbc5de4c798b022ef263bc1e9177931d61e28bbc98e700ac5de4c71943e2ef2637c6f7177931b61b88bbc98d721d45de4c698a522ef2633c199177931961648bbc98c72ef43e58bbe98c32ef42b18bbe98bf2ef40ea8bbe98bb2ef41d48bbe98b72ef45178bbe98b32ef43828bbe98af2ef41bd8bbe98ab2ef44408bbe98a72ef429a8bbe98a32ef43bf8648989f2ef42218648989b1b6c0414c4b931e2ef2624c6531779311e1628bbc988b1b6c5134c438db6168a620c6db07cd30fe36d84d50735)) (q (ReplayFast.packedGroup 6 0x2ec41758d610a7e2f743a880430d12149c2bf809f0daa2d2c5d285d30626382c198831912ea35c425989cf140a1ddc46c8873016636647078151040a178445b87c90a8e11d40a4806717be251c3bd8a090b8e035c44e8c9f071631ec70b8977182e31bc1c6826903a22adc56689650b91383e7078bdd0ea2010c34485270afe027c36a8b4b1c160cc418c89751ae212cc6cc8721073227844768bb105d6358429f89cf140a1ddc46c88730166081449185e106de099433d8ba50ba60c4c0de83d90d2e0e5c49f8b451bb62f5c6718251165a2cac3e18cef17ba081449187c30bc235c42598b451bb62f5c6718251165a2cac664860f089622dc3e4854708ea05240da8067096234d4687860b025a19041728ddd17b227cc2668e0d00463752706cd7109663324307844b185e38343e88e1916061d2a706cd7109663324307844b16ee2dc47068b031c262c6423181591c2a34ac0578cb3184e2bba677c787116e1f242a38475029206d403384b11a6a343c305812d0c820b946ee8bd913e6133467788b717ba248c3e181951ba933be6fe8c2719de02ba5efcddb17ae12c40da4dd5815e17843e4877b1412171c06b889d159e37543d58c7917be308c6fb8c1b189e079c2a7827303a12f7e46e8acf185e170c24c87af0d5133be2f087c90ef628242e380d7113a305c6118df7184a306c62781e70a9e1eac0e88311188e370c1ef84369c3332d407a8cf9187605626cccd990889383e63d8b4b174a174c189838b11da2f743a880430d12149c2bf809f0daa382c198831912ea35c42598bb10cf60bac6b0853f139e28143bb88d910e602cc1028923112200f47078e19196a17842228397168a376c5eb8ce304a22cb45958cef016608142f08ce304a22cb45958519199225fc3c388b70f92151c23a8149036a019c69a8d0f0c1619041728bd913e613345ef4cef8c1e112c5828787116e21a43e4823713c2151c23a8149036a019c2588d351a1e182c3bd812d0c820b945048ddd17b2171c4f980d7099a22746778c9f1c2e25dc638868b18e61eac0e880af01f2150404a8de099df22dc61887c305a233bc3548acf0bc21f243bd8a090b8e035c44e80651bee309460d87ab03a209cc6e24cef85a22b5c46e840297bf19645ef8e1718e231cc3d580af01f202541e34bdf8cb22f74059820512461f0c1688cab0059385e64f863c9c3338642bc8a151c2d3866225860f19921e1c4ab83651c2f1f0c0578c730c79383e7078bdd0ea2010c34485270afe027c36a8b4b1c160cc418c88ed17620bac6b08891007a14fc4e78a050eee236443980b3040a248c4ba8d710cf62e942e98313071631ec70b8bdd040a248c6b884b318f63324307844b0af228543e180af18e618f270bc78712ae0d9405787c318e618f2707cbdd0ea2010c34485270afe027c36a8b4b1c160cc418c88ed17620bac6b08891007a14fc4e78a050eee236443980b306de09944ba8d7109662e944198971035a174c18983d90d2e15b47068e0f1c2e08142f08d71096631ec5a58b451532338c1288b2d16562c1422588b70c1e1f2428c854712fe11d40a481b500ce34d4687860b025a19041728ddd0cb22f6470889f30d52133459b81db1c322f7c6778b569c33311c0ac87ab01f204041e34e178f0e3324709860f1606112a70acb7716e205646258c8709d5384e2228b7716e23324434860f0e42112c6188cf9183230ec0ac8c4b09d538463ea89490059383e5ee875100861a24293857f013e1b545a58e0b06620c644768bb105d63584448803d0a7e273c502877711b221cc05982050bc209944ba8d7109662e942e9831307b215b463d8b451532338c5bb8b71165a2cac34c884f09a2112c0ac860f1a56312c28c8cc9196625fc3c388b7036a34d4687812d0c82377432c8a210faa076c59b86a89c1b2dd45b8874b16762e5c1094e0b968a2c1c2258bdd0ea2010c34485270afe027c36a8b09116e1e1c7058cc912ea183c2598d709c172d2c5a48b47103a0c6450283310eee2a440da88d90c8221cc0598d0e9c132dd45b98e0799521622702ccaf16ee2dc409c8c871069336e64c8c4f1922336c44d4e038caa0e42700cac7158205440378bff15e6302c5f74ccd96122c1c6664bcd979a0a9a6ffcc9504c537f6617810d159e08ba577ccc30a2a2bbc3724bc382220ddc22a812d16aa2eec5e14d1181de34426fdca99044137e63ba8c5d134137de3bd8a090b8e035c4bd80ef0bc2248c3e487c30a8e308c69f4df593e617a26f9c9ad0e8e2b226f8c90f09ce0bb4223825f104208bc0328aa915422a5a6f7c5cd09cd37b627385cd104137ae41f84369bd320745024de78eee23626f2cab704652ece5d982f89bc71b6c1064d0d81661ddc6864de1897a302c3414dc5993237126efca89151e2f54088877b1412171c06b897b01de22da6eec04909f605ac5e283e913a52fa62f8849b070e033c114818105ba00a430e88ef100a1e2c16186f517d212a429f86030d4a0ff26edc0f7092e230c4858a51175d33366668dd99b62333a5dbc76107fd2f862598add15c22c1c5848be1176e19ec15980af186e071a6ebc5471a4b34943054dd591ba36fa5eac37713821e443808bd495e7326455b8af29ba7326455b8203185608ca6b0c2f91ac22fa26e8cb6f193e2252668cbe119a20be26e7c2050bc1) (ReplayFast.packedGroup 6 0x38c60a381031c612e1e0a38561170d2db60a384b516d93e460a38a4a9f1f133c0e98b869f1b133c08b8b6c987f133c3d08c3e9f17133c3004f89899e29127c3c4cf11153e1626783bc9f07133c01d4f81899e0d2a7bfc4cf0e753df626784529ef7133c22c4c65872a021c6324f79872a031c61f4f77872a0d727bac395110d3dce1ca89e89ee30e541404f6f872a02ea54bc0d310b22a5a6fdc0d3062a37ea7b6c0d313a93dae06986ac9ed3034c1154b0b934a22bc5854e79934a20e473c4f67934a159c60a4ac9934a246c5644cf9934a13b467c4f65934a053a7b1c9a50d553d864d2831e9ebf157c1258c649ebb157c3fb8b6c9d3f157c3948e9e96af157c29e8b569eb7157c0d48c3e9eb30ee40108e30974b0ee42e98ba49eaf0ee41a38e9e9eab0ee43d38b569ea70ee428b4f51877206727a7c3b901c13d361dc844c9c771a0417a8e3a9e971a042ec8e789c871a041c28e429e931a0412f8a969e8f1a041a488529e8b1a044214f438d020de27a0c68112053cfe34084129e7b1a043d84f3b8d0213e279cc6810ae93cde2ea83a116153cd62ea801318293cce2ea85fb152d29762ea867d14b93cc62ea823d19f13cbe2ea88ff1bf53cb62ea88cb17dd3cae2ea8a309e5317543dc4f278baa0ab2792c5d50d913c8e2ea81409e4317544c54f1f8f560a241824f1d8f5611542664f1b8f5627045e84ddb93a61aa41f4816a9beb274c3548df51bb53c663fc891917493c5e3fc800f170d3c563fc899118c93c4e3fc859116d93c463fc82a116ad3c3e3fc869f187d3c363fc88469e171fe435c4f0984f638ea783ca4f1c753c1641b8cf89e07055c67c4f018e4233e277fc0e316153bf62ad8b0a9df70cbc73c4ef98aa239e277bc32318293bd611d8ac89de713a45644ef1802e390a777c9151c853bb609d8dfa9dd7135c6fd4ee9903637ea773c5b31bf53b962e78dfa9dc724e454b4ee182f22a5a76fc05110a53b7620588529db71f6c5f74ed980de2fba76bc5731c613b560ef8e309da7128c7184ed191a238c2767c15317493b361938ba49d9722e45c34ec9883a3192763c8e716d93b161f78e9e9d8706b45ab4ec18c722d5a75fc97316ad3af63188c3e9d7721cc0594eb982220dda75bc45502592f4e5048bd2975f13ec5d74eb5925a2ebe2128bae99ff32bc67f4e2599323892708ccb91c21387661b8e1c9b8332546e04dc79922371a67acc9119e9368664a8da09b3b32bc6ce4eb39962164a758ccaf00093abe65f83ec9d5b32544d84eab99660a6a754cc9111353a9e5fe87a89d4b32cc2814ea3996617d2750ccb312653a7e54d88509d3b324442e4c9b9936167a74dcc950ffd3a6666185149d2f32bc2754e9598f6076a749ccc30f653a4665788349d1f32bc0aa4e8d995e0ca2745ccb90dbd3a2664a84369d0f325404e4e859962234a741ccb10aed3a0665881e29cff32941fa4e7d992a19ba73dccc3141939e657487489cef326c0b34e7599861912739ccc301b139c6659862e9cdf32e45104e6d992a047a735cc9505ed39a665c81ea9ccf32e42c14e6599720f1a731ccaf038d3986661835a9cbf330c3724e5d994a026a72dcca508693966652899e9caf32941304e5599521172729ccb90df1394665c802c9c9f32441334e4d99561522725cca50bfd392665287729c8f2b9c44b4e459922250a721ca9b11113906648850c9c7f32443024e3d9922060a71dcb0f0ff938e665489669c6f32a41474e3599521e52719cc51010138c65878a129baf30bc6eb4e2f96f232d44954e1796de385a6fecc9f1bf937ee56d8dfa97c332bc5f04de5993237926c6cc711b1936d664f8db4977b326c5de4bcf99322f3a695ccaf1a55370e6618dc29bf332546fc4c4d967a31325f7cbff17dd33e66188cf89b9b330c6e64de1992a3782716ccaf1152304c2aa4dd3959a14c46e94dad98e236b26cccd99080138ae6578add15c20e3c5fd85549c532dbc6388e169c4f32a44da891f03e61892712cab71852282a711c15912822362710c4cf0c19387e4bc842a9c3b32bc4bc84a11491375e64f806504d6170a6a0ccbb0fd138166248e0499ff2ddc5b88c711b1a31241d18cff09d52f565e285a517aa0b940da4bbb993620225e3cc9b09852f2e51e8b6f1c2d346e68d8751116e08142cd85e117962f1c3e48251025a151c5dd84751a8206d25e3c8b7178e1f246eb87f29c3728f46fbc3950f1938561e182829c2723745678dbe9c3313bc46c87330eed375661f83b91031376e1678dda9b671eb441284051b6538360148cef85ba2ee60c08d63845234ee69d80cf070e358c1758bb9093633bc2f84bd9870e11c268dc8b71a362f0a6eec6d51a1f027c69ac57f1993149c5f1c6891ad92fa60af8a5f94be2fa46668be299df33341984a5f9a422fa26b6c0430ea22f72679ccf30ea2166c59682c297af2f5c0da4cf399e606d25e5cce30585335666a8d6d1795335659582c297af376c2588bd6979733cc0da4baf97962eba6efce0f1bbe1692707ce0f19aa297c52b4e0f94b6274c6cccd991c1e037449e839a9c1f383c453886f01b9383e000895b073536666cc8e0f0002185c1cd4e0f914e0da406e4d9981ba05f41cd4d7199360b8c4944e0b959a326455b8965183a17226b0ccc3055d2f166718251165a2cac36289f3125a2f144e94bb191da))) (q (q (ReplayFast.packedGroup 6 0x305c6388c6b217e2fa456790c387963fd285fca5f1af943065a88ba49ea73d4c8608c4906da42fc73850c19bfe26cc5b090131da542fe3488f56a17b300c1ca829501813afe5d08ebea1771a945728d151a2e34842f850b99aba379c3528d3d07fa346c6988d2ea16f35345e64d6d9f76331c5a28bcc999333242bf877704ca041c0ac8243119e13443e6858297db2fb46b650b399aa35bc6ef90b3213a33cc6788a56a16b3f8c6b48dfea0e73ef4839508b9876422a732c6591cc942ce66b8ce91a323eea858cc231fed42be0d18ff6a15b3ef467550ab8932109c85250a99a623aec7d690a72122388a853cd311d763eb40068e22a14b3ecc67550a19f7a4282851ccc71f762a145e650a197a2426c78d509f9d6e28a47d98a851f6d427652a8a591fa9426e5428d4c9bbb37a46ee8de721333aec68d509793c22c0c34c84fd1e0230347fe50958c5633e2849cc3d2051424653b8bfb1db1423e3cd8a790855366e28c8d9aa11b2b947da508b9d62367423c8fd8a11333a468c4bd995ca2f62843cebb20dd34766a48d1ca10b278428c8f6d199636dc0118c331e09420e5728d16a10300445ed87151e9a41fe6238b4520fb37fc80b906a9a3b2b9468e5043a08635ca83dcf1d1f722d147d95079991a01e42b48e8ea0ef2b8c56e904d1f5941d656e8adf1cd21c9473350739e362f445a28d4ca0e32a446638a8b168a3eec5e6506f840a35bc2f0906d9a4e411a835cc471cf941a682c8cd2a0cf2a2c5e6905715223ecc6758bc51a6e3534832c5e11a4d418e82b8a911f663c6c78e8d4d178a41866928d3720a9417e59e8b3f1bfd41765848b0720b736dc6bd9059973e333a594ca5f1afa34945488a8b19ae41168228d4c9beb37d459486a90d8a05aa594cb2914ad415e7018db2a0ab17846be50539c5a352a828cc6f1fc5413e6ff8e7d202f26cc80b504d82de2b1c498504b8cce116c6e6504998de09cc1348fe319b23742823ca9115162f52822cfbd168a33aa821cb09160e14646a85041a0822a4c5488a8b1f7a35345a78b4d168a295c6758cf0a0832a4c5458cd7179a40fe5a48b47207b33c452b4baf80c6137c48589d30d520a244088723175d33160318cc49b7f17ac6488ad71b7e36bc42e4eb580c6137c48589d307d23ad26f5c06309be242c3548049175d325664a8c6b1bd540ee6178c9f0796170a6a2cb0d028e26bc6a25039980626942d786caa06f157c4b580c09d2b2a642af82d31d2940d61dc8461018140ce601868100aa1b2a723cc010baa1c3c7235031980617541f886caa05f2c343fc84b71a8940b63fc8799018140ae54c87f9118e3a52814cc010382391a813cc0304361b2a812cb0d02323512811cb0d05e23512810cb0d0156351280fcb0d0cfe351280ec6290181406e54c87d71d29406654c80fb1d29342655b8ad31a11405e59f8c930245405659f8c930d0d404e6608270a02333040c54c99956e3264203500f956e326439e500d956e3264505500b994203a26a7cae31a9d365e5718d96a0132b7465a837ca00f32dc56f84f4a00b32d45bc85e6a007324c53f88b0a003324c53f87bc9fff30bc64f87369ffb30bc64f80649ff730bc64f84029ff32adc64c8a0a9fef2adc64c85c89feb30bc64f822e9fe730bc64f85c29fe333044a54fef967e324c25f4cad995a2df42ac4ca396e6328c30a4fed993e2dbc2a14feb993e2dbc4bb4fe9993e2dbc0d84fe7996e2dec1434fe5991e2cc42884fe3989e32644524d01993234027f0cc99189e0ac27efcc99189e153a7eeccb516f2093a7edccb516f205a25bfcb79196a1d6a653cb75194e2dfc3d24fd9995a2a0c4ef4c4594f6133c2c38c449faf29ec2af810f18893f5603184df12161b1475a4c4d97fa1fe43a78c4c9fa729ec3fc83cf18893f465fe85df18993f3e53d88df18893f3653d81f1188932066508b71190131fe6508b7118fd3f2e565893b0ee13f2660c8813042938ce5738147124238ca7e3cae7099e17747194fc595ce0e541238e329f872b9c3fc874d1c653f0657384191c653efe573815d1c652fa645b81d117d2195438b4d11916e34440e84e03916e2fa47014d29871a34a4202851297a70e345e980d70b8d35360da8d4d0c81331e66381b49b6736cc0da4fbd836a0b941bb4fbb836a12c42974fb9854e1eac31184cc97a30a9c3d5879117a13ede15386230259367e6cf82f897b30f7401e87d9112134561ee83311a2a2f627dac3dd007a34543854d179a2e0f7268ecd1d07b9343e19884ef1a1e273c02e4bb5866200f45da84709ac70cc424d8bd89a7b34f41984ddd9bba0c641984d5b82b2090c6b18d5a9b4b05641218cc91282041a69acd3504ca05626a5c1591ac6352a5dccbb90ce2090a6cac2431b2a3322677c2c30e9633bc1e18da49c1b0b0c03e8e0d12be049269bc2c31a6e04927d9c0330c8136de6db80ae9a7734ec2dd84ee9f631ccc2774e158e9601f46778e149f5f1d2c03e8d6d143a113a7d6c74b143a02ca5f1cbe306de1d2a6aec07d1aba35b26a4cd4911d9361601e849b0e15297e52f8d849f571d844fb885297df1d8424e8bee9f531d8420b4fa78ec2013a7d2c76113fd3e8e3b08826982b17341d68c149f43173407f8bee9f3f173411a4f9d8b9a27e27cdc5cd0c853e662e686d09f2f173403f4f958b9a09f27c9c5cd047d) (ReplayFast.packedGroup 6 0x3adc87e8d83178a335c8568b45233235328d0cc6f1c2d467e70b8feb18de33f48cece0b1a7d466e56881271d3946666558ad11a8e35dc3a19114a32f0c4467d8d3f232b09cc0f38fdf1a16001c7398dc3190604545d84d598afa205c6ac51939afa17841028ebb1bce34f45d08ba3223146463e68d7ea133421c6bf9098a31f2a2c8c5cd7d0bc2081475d8de71a7a2e848c5515d951e2a348b98de117e645728c6ca8f151a08dc8b291670459462e5d1911c99f344c48aa50ff978a351c8a58d771bce278475d82050bc235f487f8d251c2639ae7de8f1ca10f1a941fe8bdd1b2a35fc8434ab5978a3ef478e8c2517aa411c8c48ab51ffa3ffc7378ac1095e2abc08486730fda36447ca86991cd633e28c4c1451ec619cc7378e530cb21a646c84ab5978a3ef45ea8f1d156a30947ff5187959e30947fe515b9cde394c32c915aa30b2fe43cd8ee4a30716746e351819c0a36da8bfcc87023a3e44739517d89a236228bacb4b22e945ee56f8add1cd12ab63a18237155944be5e29047215a2d2c69e4b2997ba2f1452f8db91652081475d8de71a7a2d2c8975179a296454c6be51779c8228a475b8fb71f7a2d2c5a28d251f6645d65489154a2e730a4736517197e244928b7c29f1d5d45b60f3916b9fda336487251639b06351c8b18d769c37386c64d4e6b982639aa8b0cde71b06351c6bb897f1b3e34845f59160a2d32a3c54682371c8228a45969165175e459e5f98a7721d945960d78de0a2c72b4411b8743165a38fc7278de114d616745378a7f1d692d9e5b38bd4a2c3458432c8491199e3ec46d886cd0d322ecc50a8e52a2c3360c6a38d7712fe34845f583fd1b3e39a4737869909a236c47118ccf0b62255c5d94aad9c7e2ab46f0515f83ce43928aec1af045945160618db1228a333a8adcccf0d3236c28accc271bae3ff466780231b61455e5a891559a7a35f48a9cde722a3178475d8204a2033adc6be9100a29f34bc10250f396962fac1fe8b7716e2379c71190f31f612c2e7b18a8b17e230947978ffd1bae2c54585514d98c639ca8a5cccd1a4234f2720ce031b6539fe69e8de69ab32dcc5b88d591cfd38fe71f8abf1c8145268788d1d1aee410c6a38d7d1b0617841028ebb1bce34f45d08ba31b35451e5388e4ea28b2b3c8a1c10d1ff545063159138a27f20a47d6513d88c644ee61d8f00a2732fc453c8ee4a26f2c0c780513597e608b2899cffd15a635f469f513197462e846cf912b19a541b65e2912d19ad44be8978b5120da34f2897cbc519ae35f4692912d9a9a2a148564d7b9af636dc895cb05199d44a65148fb91e3a449e5428fb29c4b2b34712512594f2271c772512381863b94890cac71e01447e56788dd1ff544762bc83652233333c6654d539d7634c46598b7716e2354c6b58d2b1c4615c44678d2f22322eca88dcb7316e2132c73f511996e62dc436188d71cfd445e0a88def222220847fe5115824e38fa6accd591fc1444e8788d1d20864412886d0f11a3a35cc56b8a9917aa443409388dd22223fec18e8bb71c7d444628c857906ca3542887cd471aee27843a18ccd15ae2f1466b910d1a9a34946be85e1040a3aec6f38d3d22123fec4aa8e3ea21b1d0c56b81271c7d442e6698bb31906079c81791038a9a39ca884cd832212351a883d10513c22b3c5a588dd1afa3fec2f082051d76379c69e8d83211a351c884c57906ca37646cf5063968a2d2c5f583fd1a62418c54c8bdd21fa44246dc90bf040a349475d8bd51bce2d9c69e87431b0635dc6a35109978a44247de8d25220a1d0c88385e11af9442678e8b4b221230945678b4b17d60ff4698874313c22d9c7f990ff12aa17847229103040944266bb8d471b0634f46f38ebb040a178487f8e131b5e2d9a883cb4b17d60ff46988b45040a3eb47018a731b6643ac7d95105969635dc6a38d7d1b0634362f08d3d1a1a0812881ca731f59418e8788d1d178a2a4482b8b2920c6410c7d98c250e86278475b90fd15ae3fcc4aa8e3ea20334947de50ff968a2f1466b8d4d1afa349287ecb2d19c637ae6ed8a5514b2296c6f550fb97e643b287ccfbd1afa3492879d0f31a5542365c1908ca1ef2d2c5f583fd1a622d145e28d8317b243dc8788d1d1ae62d2c5f583fd1a622d146598bdd16ee2dc469590f920de418c75d8a11012a379c82e90f31f6143e66598b7116ee34ac54c8b4b178a34f46f38ebb040a17846be8d251f7a2f5475b8f1d1422025468790f319c62a345968ddb21e234746b98db70a321d0c5b350f7a1ea04048318f1d1a7a3ef46f38d251d76373c6be50f597d60ff45ee8d351c46421e8438d3ca1e7321c8794b6795a2049c71f50eb95a2049c72250f387b204747c88d6b097231ec5968c7321e60ba44718bb120462d9c87550f398e635825ecc5f121e22e0c5ec50f197ba37a46ee8de7210d43be5bb8b7119163a5a876c5451db143ae7af8c03206934765c18d1ca1d32b9468b50e79d5a3e5441050e584e63f7a871cb9b00f23f1a870cb4f169a3c3a86fd05714522a4c5488a8b207e3ecc5a78b4d168a295c7dc8cf0a1bb36c42f850db999a17c286cc0631b323d6a86bcc771fbd43563a18ad11de61fec71e50d3a0aa34fa868ca8314fa3ac2867ca2b1ced43362878feca1972d245a38c3ea07f3c7481f8bd0a19325347ef50c795162a446a68bcca18b)) (q (ReplayFast.packedGroup 6 0x351c6bb897f1b3e2ddc5b88e05176646ac6d88cd3199e322c7488cb311f635942208d2ea3b3252487e51d7a332360c6a38d7713c22b3c8848ffca3ab337c80d51d3900e39128e8cebb1a6205341ac8d2f1afe15c41658e68a39f46646c18d471aee27848848ffaa39b3ecc75b51cb9b06351c8e58d831a4a441c85f8d7d0bc2081475d91991a422fac1fe8d311a8e35dc4bf8d9f18e6385c3868a3d19ba34cc8e48e23214e13446d88cd3199e320c73983c11a5e11042b88d64a3972ecc6c18d471aee349488390bf168a35f42f082051d761d0c65591cb21fa29cc5688e4ea39746646c18d471b3e35dc8d58db1199e255c4bf8d2117d60ff47208a2916ee2dc475b8fb30cb2456c7288095119e32d478f8e231c52341c69551ab8d322c0c50a91aaa14f349488390bf18e6385c3869199161a1a645819097195639045a290fd1d6e3ecc5478a8d1e1a360c6928d7d0bc2081475d9199197234845f583fd1a62351c6bb87b508fe28a45968e231fb6429c7208b4521fa3adc7d99199145229ec8158c471e3e04046c18d471aee2a3c54682371c8228a45968a77175e06bc6f050a78856429c4bc8baf1a5e0bec0348d7f120227ac8e351c996ee2dc46258c871d21471e1658e54a12f46646c18d471aee1d0c5398ad11292393a883cb45233232e46c18d471aee27846cf8ccd1c82441c56791091f663fec75b810d21fa333c84b8db0a38b46646c18d471aee1d0c7de8eb721fa2f54539894921d546ae6198f00a36b2f1478e8bf1236946565679158a3334664414908ca33346643d7908ca18b38145d951a3821a333a8d7c91f0459466e6459020a35b3aec591cdcf1af946768ce8cfaa33346646c18d2117d60ff46988d471aee1d0c65591b3220217841028fad2332360c6a38d770e8632ac8d991010bc2081475d8d2117d60ff48c28e231646297c84682371c8228a48d68cb3043a1cb478f8bb317e230b473651ada3322a6488085e1040a3aec6c18d2117d60ff46a38d77230a388c7208a851d6e3ecc0c28feb147a2f6c8e084b9211a28a45bb8b711a5632d446091391d9a3c7c638919914f201b4271804709722a648468d831a8e35dc5c28b9f1b620a7c264862b1da63a2c7728b7f17fa38148d6518594f246128d6cc951d1245a619a9012a36743f45689146964746646c18d2117d60ff46988d471aee1d0c5679147220217841028fad1d6e3ef46c18d471aee27846cf8acf22b22ecc8cc908d1c0639045148a79164636c46678dd7182e302c6118c251dca34a478f8cb50622442e6698b9522152c8e53c8acf15b627843158b031dca30446058ef302363fca8a3d14721f9466684687af2331470e4bc8d9ca33342348cc91c3211a46647208a29164646cc8cc916914e6360c6be85e1040a3aec6908beb07fa351c6bb8743235946ce7db91b321f92c8e84691991c8228a4591919b105242328cdd19b211a46648d78d831a8e34845f583fd1afa17841028ebb23462d146bb89e11c8228a487e8eb71e3e3ecc862911f217e32ac7148d8709c628f45ed870d19ba311c7208b4521fa3adc7d98ebb1b0634845f583fd1a62276c39f8d2f1afe2a3c5468ebb1bce34845f583fd232a32cc1a6821d1f6246ac71151959d12324c05a8a8f151a34845f583fd1a8e35dc7208a29165a2ddc5b88e8b1a5632dc8548eef175e02b48ca4b239f6e2c8c87e51c39b0634845f583fd1a6235f42f0820510523eb28e0cd831a422cb45958d8716ae06147f551bfa30e42fa8dec8071c7d46ee6c38e952373317470b51b79b0634845f583fd1a6235f42f0820510523eb28dacc2d1cd946ce5398d831afa17841028ebb1a422fac1fe8d471aee1d0c8d650f39fe6255474e51699c822d1487e8eb71f66360c6be85e1040a3aec6908beb07fa34c46a38d7713c2384c85f916913b634ba8b4ce41168a43f475b8fb31b0634845f583fd1a8e35dc8b48cb30fbe0edc2178e231766312c07a90f2a363453473e4b2394e6360c6be85e1040a3aec6908beb07fa351c6bb87432359468e6bb8cb5059a03d46698e23160644ea8cac91f1db92c866bb8ac714f640ac65a82cd01ea334c89d8e22a337360c8469199233646bc7208a2921fa3c7c4148e41168a43f475b8fb31afa17841028b21159e360c6a38d7713c2380c6cf88dd22b23fcc5d98c171836308c1888be9232a34a2590d0bf1c822d1487e8eb71f663aec6c18d2117d60ff439f8b21016a35fa590cebb1b0634845f583fd0e7e35fc69889db1a5e32ac6f38d471aee036c5908cb3069a08747d891a91c452c867148a3d17b6361c3868c711d76360c6908beb07fa1cfc6bf8d3113b634bc6558e41168a43f475b8fb3151e2a346238d471aee036c6cf8a29165a3a246498b21199e36c48d38b03162a468c07a8e23215225e45918baea35f360c6908beb07fa351c6bb87431afa17841028ebb14e646b65688cab0e7e39144038d7ea35725e46a38d7701b634845f583fd1c8228a459690a91cae13c45d751a9848a25e472b4b23923e395a590cb2116463bba8d3ccab1bce360c6908beb07fa351c6d8829f0a1e2c0c58a91a301ea0f347118ed30942063c5d991a591c63ec28d1ccdd1a8e35dc23f8d2117d60ff45bb8b71205634ac53d8e1f1c45466e7de8eb721fa29cc5e28b4519ae35346a38d770e86466a8cccd251f7a) (ReplayFast.packedGroup 6 0x34845968b2b1f2231cc70b8bcb0e1a0e2c6b58f0d1e2235540c28d35233232e46c18d471aee25fc6cf8b7716e2321c74b8e911fba32cc5cf91069a6b38bc8f58ba51a6a360c6908beb07fa388c2e584771b4a35745448a8717ee08b448f89b51b06351c6bb87b51a422fac14f89011caa32dc45e91a4964b2ecc8d58db1199e255c6b28e511966199c3e68b251cf632ec88d91c11a89446e234911b239635726a2cd831a422fac1fe8d3117ba36e410284771a5d472e2e58d7ea3d72e54806cc83205d3e466c18d471aee05446908beb07fa2f745e28bdf1b7242fc1028d251d763ef47118f1d190e381463c8139097204746968f911cfa39cc4248cbb1a7e2b34806515b9956360c5e2915b215a34946be85e1040a3aec8ec90bf233247146908beb07fa351c6cf8d7723d6360c8ec8bc522b642b469290bf2332351c6398e171b0e35548e58cb50d32334c5ca8c832041472e6c18d211656456c59691c523b22f148568d25217e31cc70b870d1e222a6c5e58d6b071606146c18bc5215a34946be85e1040a3aec6f391991a422fac1fe8d311a8e35dc4bf82b308fe367c6668e411452172c23b8d7f1a5e472c7118e051f72266c6b28e69199e32dc45e829f234947ae5d991ab1b62334c6678b9523d632d42688e2319163514810811d1b0e46e487751eba332255c6c18bc5215a34946be85e1040a3aec6f38ceb1a8e35dc4bf8d2117d639045148d651ca202543778cb70cb23ee47d88fb31c520cd40c286791eae0e2a8edce051c5d456e655915b238a2cdc6c191991a8e35dc8ed91c50d5e360c6a39199238a2cdc8ad8c731c2e1c348f58dcf1b0646648e2915b18e6385c6908bcb1ad61c3459b8beb07fa3aec8b091e31d7646646c18d2117d60ff46988d471aee25fc2e584771afe34bc1658e691966429a8f1cd831a422fac1fe9199238a2cdc8ad8c731c2e1c3475d9161179635ac75d8de72332360c6908beb07fa34c46a38d7712fe0acc23f8ccd0b9611dc6bf8d2f2396388c8e48cb3126e47847344dcf9b9e2d145e28cd71b0635f46928d4d233247148ad8c731c2e0e2c6a38d7712fe367c6908beb23c632cc6b28e69199e32dc24882cb053e143c7ac88e31f62172c6ca51e3a3c62d145e28cd71b0635f46928d4d2332456c8e28d2118e62f2c6b58bdb1c2e0e2c3868b371a8e35dc4bf815117d60ff46cf8de722c247948f351e3a38a456c6398bcb1ad62f6c8e48b45178a335c6c18d7d1a4a35347de91991a8e35dc4bf81511a422fac1fe8bdf1a32172c23b8d5d23c62a3c8cc8d831a8e35dc4bf82b308fe33342b889791cd24134716849105963e6a8f1cd351b4a0b2c734899b06c6478a8edcbb32356334c5ca91db196a47ac8dd90210e1a317c70b51dba332360c6a38d9f1aee46ac6d88ccf12ae2d144bf8d2117d60ff47208bc51aca394404a88cf0cb22f547d98d251e3a35f46238e290bc21c341028cdd1d76476c71151eb996a1a648158cd318c62e5481751e9972a3f6a7cdcd4f1fb23e6c26c51e79aca39a46678cb709220a7c28791a5a34a3d628f2cde71afa34947de83fd17be34645e28cb32392388c4a8810123c73ec478e8c4720d621247448d3f212f01047058cfaa14f15c48e48e22a3bb381471151e1917a3ec28e5c57112f239a48268e2d117a29b45418fd91f363b8a8b0ccb509a240ac6258e22a2b732ac5a28bc519ae360c5ee91d9217e34946a68db9040a47148cc8d2117d60ff46988d471aee25fc6cf915b23b22f746dc82051d76471459b8d83233234845f583fd1a8e458465a869909a2334c7118b951906312c8e55161968a2f1466b8d8317ba476485f8d251a9a3ef46dc82051d76471459b91991a422fac1fe8d311a8e35dc4bf8d9f22c247848ec8bdd1b7208145a28bc519ae42fc6928d4d1f7a471475d8de72332360c6908beb07fa34c46a38d7712fe2f142e584771afe34bc1658e69133615c41b18f1d1c463ec463c91c9190e238c8ee811ca3c32ec46678d6523c22f144cd85711e3a388c62391c9011a477a8f0c4771a5d456e5d991ab1b62333c4ab915aa20f35946675163989626548ef91c8a2b7456c33384771a5d472e6a2901aa3bf3a5425c51619d76379c8cc8d831a422fac1fe8d311a8e35dc4bf8bc5196645847348d2f092246347d880571e3947767c88d60a3b346646c18d471b3e35dc5679109239e475c0868c0d199e36c434c9136a38b360c8cc8d2117d60ff46a38d771c8228a48e29125138e46145fe8c0b17e2475c8ec91011e3e178452f8c71040a3aec71191dd23b547668cc8d831a8e35dc3a191d9236547166aa8d83238a46646a38d770e86390451491df2332360c6a38d7712fe367c7208b45239632cc8b191cb1966360c6929107217e46646a38d7712fe367c6398e171b0e47848e58cb31b0634945a28d7d0bc2081475d8de7233234845f583fd1a62351c6bb897f1c821a6485385b1126e34bc7d89097088243f47348eb709223eca8f0cdb119a6333c5ca8c83204232d46558d64a2c72ecc8d58db1199e255c8b18949109e43f473291cca2c732cc6c18d251afa17841028ebb1bce46646a38d7712fe34845f583fd1b3e39045e28e531cde456c26880f11f66388c7d88eb702ee43f48b18f1ca3bf3edc87e8a7315a2252472751dd9a0e385a8edd1991b0634845f583fd1a62)))) (q (q (q (ReplayFast.packedGroup 6 0x351c6b98a9922b62ca45e290b5156a43c468e8d73168a2f1466b91e70a32410c88291111a4a353488f91891ec619cc8ef4ab5956a2b3c5a28b4b22b639045e289e10f6a43fc69291751f663c748c38c2506ca15e47f991930326255456f8ae31c6a172c8434ab5a08644148888d25156a3ef478e899b08ee42e285ac7af17b13bbe35283fd1a622f74697906f2171477e6238b371696456c2e58477210e42e416586670ae239446db90f5196a477c70251e78f6a11fc5a5915b0d4a0ff469885cb08ee421c8f38eef1afa3492777c9e1188e2b3c5a28bc519ae2f7c68c8d4d1afa237405a82cb1fe63bbc60b8c1b1846324c67d8d3f04e6212485a51979606421287fcbc519ae3ef46a68e131e39479e2f082051d7634bc83bcde71a7a2b7c5498a9515c641dc71385450459418e655915b153245dc87e8a7321e234748f28d471ae62ca483191e7159e2d145a5915b21e234745e28cd717be346487f85192086441469e8d251bce353475d88dd21d6081439a85e11ec63fcc60b8c271836308c8cb8db6a3cf2f646b491e69ab327c46ac51e7a0864414692910c9ad32b3c3a18e4ea1ff2b3c8ad87431c8a201c39f9086a3cb32ac5a28bc519ae33448ad8cf91a4a35346bb89e116524794834911ea3cb479487f8d6917b141a66cf83650af241a26b4cb4b22b6334469e8de71d7608142f08b45178a335c67c8d251a9a3ef46bb89e117be34647098acf11ba3c747f98c17184e306c6118bb319f634fc1888273109241ac6b48dc4a1ff1abc87f51e995a6308c6eb519597be212469f8ad318462bca87fcb371696456c6688d3d1bce3aec10285e1168a2f1466b8cf91a4a35346bb89e11b3e31ec5ef8d1921fe2b3c8ca88dd188e2ecc7f98c791836308c67d8d3f04e6313c4248dc519b61ebc38f836119ba3c348158f131c0a47a28f2cb45178a335c668915b19f234946a68d770e862a648bb90fd15ae44526d0c2691ba1458e6598b3b0cce15c48b18bb2a383322c71151d98cbe43ba8e2cfb721f9458e8b18e22a2b732ac8ad5199911e38228add15b2332360c6908beb07fa34c46a38d7712fe367c5e291c50d5e3eb45f182050bc235f46928fbd23b247048ad91c51b0634845f583fd1a621abc7d682050bc235f46928be32332351c6bb897f1b3e2a645ea8da11b0634845f583fd1a62456c8e286af1f5a08142f08d7d1a4a2a645ea8b3723b22f8c6f391991a8e35dc4bf81511b3e31cc5e58e1717b635ac386838b23ca479c65a91eb2056334c62591ce9b432ecc6d0866708ee3eba6d0d1d71cde0b2c2e58d7ea3834704856906d031212e433c81851fd61c3451e838b17b636846c18d2117d60ff46988fad040a17846be8d251f7a2f8c6f391991a8e35dc4bf8d9f237a47845f18d31228a11dc7d751e19aca39a46678cb7053e38248f08f589b432ecc6d091210186466c5ca8cd29b432f8c69880950cce233c78e8faf1c4631c419f8da0a28b2f144cd857123ba3c728ebca1512ae37628e7c8151c4547666c185e11afa34947de91991a8e35dc4f08d9f17be34645ee8bc51b7247645679109239e461c8eb83cb182e302c61190ad20da33ec69f8f1d228a19e413988491dca29ec66d51c5a2b646646c18d2117d60ff46988d471aee25fc3a18d9f1c8228a48e2910f238212e43b48ab30bc2081475d8fad1bce2e5c7c88a8523663adc7d98d351c822a1475b8fb3030a3fac1c5870d1d7646646c18d2117d60ff46988d471aee25fc6cf91bd23a2441c7208a29133615c45925107829a34ba69acbb3233644846598855012a1bbc7288f1f1f6232dc19a8be69f23360c6908beb07fa34c48ad910f156617841028fad1d7639045148fb721fa351c6bb87431a422fac1fe8e3f100e0d646bf519b996a0c340618e232336334a8deccb5018647ac66951d19bce0ff46b28e69199e32dc14f8f5906b2478647191e11afd2c968ee8f1e9567360c6a38d770e862f148808d7d23663494856510fa2b647146c18d4716ea2dc48878b9716762acc8ad91c5221e2cec5cb8b4516ea2dc46398e1700163dec6818213196a108c4ca8bb1053e3abc0f38d831a8e35dc3a18bc519ae2f7c59283592332360c6a38d7712fe1d0c6908beb07fa390475d8e231afe47447d98eb7237a43f2592c2050bc235f46928d3f1f7a35345668eb7222a43f2559cbb3156632d48dd828d04252ace5a291991b06351c6bb897f0e8634845f583fd1b3e2f1466b912110aa199c7288ab31a6205346974ab3840a17846be8d251f7a353475b8ab31c7e43f2890cd651ca6333c50a8db0a21f2a648ad8d831a422fac1fe8d311a8e35dc3a18fad040a17846be8d251f7a3adc5b390fca38b46646c18d471aee27843a18d9f238a360c6a38d770e862f1466b8b45221e42fc6928fbd1a9a3adc87e8ad1222947168e291b32202297c5679109239e45148eb810d181a302c6678ee5224236c28e2cd831a8e35dc3a18e4114522f148568fb71a4a43f485f8ad1239e255471f510f968a46646c18d471aee27846908e412212447c7d98eb7221e43f28ecca992332360c6a38d7713c22f742f08db91afa442488f8d2517a9456e655915b2332360c6a38d77224a302c60989c7153247648e2839912fe34845f583fd1b3e2c948ad91991b06351c6bb912517e2302c5fe9185138e2a648ec91c51972) (ReplayFast.packedGroup 6 0x4754714518fa10e130471f4bd59956456c89390f11a3a35cc5e28cd717aa14646bb90432292351c6928bd920da463c6a64ef1a21a31cc8ad8b4b1a7a379c75d82050bc22f7c68c8dc31ce6320c5d8811511c633ec68787f1039a0224778518fa1fa34947de915b1cfe29cc875805f1f323e545038f25176e1b5c0938b4b178a2ddc5b8873f13b6421c777918f23663c748d490f51f1634ac659825d220a37827c5d10d170a2e0c47584b91a063e2c6c391bb1c2e3fac5b58c6f18e61f746a08eaea3532a3c546897917ea1f7c7969165045946ce5a5915b188e46cc659821d069a43d48d48d0ea36744346388e29147a2f6c7448c931b0e138c3868cdd1e862a3c546915b16ee2dc48d98d2b1d1643d465b8bfb1de208b405691e4a36744347148a3d17b631c47448c931b0e138c3868cdd151e2a348ad8b7716e234ac74590f5196e25e47788f2d032646cc116518f969639fc65a82cd01ea332c87a8b031c3d479648f8f46a367247c72a51279c823adc893917697ab1d0c8ad8e7f239a45dc87e8a7321d62f54692917917b21d0c8ad8e7f1c822f148bb90fd14e62b4472290eb100e3ecc6758b4b0e7e421a8e6ce41150a47348d9510da2b6443473f86af195647948c78d251f7a3adc87e8a712246462c545915b16522b3c8f3910f0dae1cd40618f6322863642891d18f1a4a3ef475b918b23ca43c468e8d7322b6443473f8b2922221abc3a18cab23cd463e8c591e5151643c468e8d7322b62ca45679149231e27847fe8ffb181a302c0869123232544ee6bb913b19a53026604810d023637cc58d8d90a317462c6559062a31744348ad86af1cfd418e8ad906323162d4468691e5221a39fc59491e70e8635dc6a3882917b1462e8ad906320da34948bc8bd922b62ca48f290f11a3a35cc831906d1a4a45243a18e41150a3ecc75b918b1956479a8c5d15b221a0c8473f51e5a1e234746b9915b20c639045148bc5215a3edc6929179229227848f28bd923164514886915b0d5e39fa8a2d0fd195634948a4874316a2456c8868e7f06b2421c4038e3e99b7212466d51e59956479273fc6a507fa34c47d68d1b1cfd47965e29063215a33ac8f2915b221a2d444148e7e9eaf20fc7ab51e59a4a452472091e51f654436831915b165243c468e8bc51ae644348a291491a4a42b48368cab138e43c468e8d73229234947de9111208614646fd8b51138e29e48ad8bc516ee2dc42708f631eda3cbc3398c1317fa2fe45f88e511ca643d478e8cb705de32cc687833523362f9c665866b19163374748515f9a32305c6138c1b184636dc67d915f1a7d443e8f390fd15ae45626fdca79159e3ff47fd8c0d181604346fd8ee71b22466e5818f04a2b31cd45038f6322b23cba890ccb31a5545164f0910d21e234746b9906322b62ca45ef8d19178a2b3c8a28a8b224a46145e08bfd18162fc47fe8dd72076463c2bc905b1a4a3ef48368f1d16a231e469e90f51bce381409c8ebb0972081469685e11d1220fc67d51459956390451490631f6e1d0c8ad8b29159e43c468e8d73221a27848c58b51178a42b469291e121fa1ed423f8bdd0d5e172c23b90871dde41dc8379156a3c329cc72751cf9526455a8c5cbc520c642b46928ceb22b62ca435283fd1a6239048338fb32316447a886ccab221945666058ffca12b18ac53c8c0d181642547744b0b984a3fca8cacb51232944368788d1d1ae6418c8ad8b29178a44346bb91491a8e34945ec90ad20da43c468e8d73229234947de8eb716161ebc8f34d438f362fe47974b0b96a243c468e8d732292410c28c8bc51a4a3ef453c8735159e281c5858f1d1ec61b5c8ad8d3d1bce3aec10285e121e234746b98c2f1a863fcc6eb811b1b2218ac5818f2f18222b226a1ca7922b62f7c68c8b7716e2305c6058c271836308c7978db719f634fc65a879b0622079c87a8d2b1a8643928cad04722a94436886915b232a45648bc87af17b146568ad8b29159e418c8868b511a1a1d0c87e8a731c9d41de35283fd1a6241dc75d51bd99a233e28acd15b16522b3c5a889e102a2418c5e28d251f7a42b453c918521ea1ebc5ec8d471b3e45645d991bd0c5645047728f1d17fa04e4702919518f2473a8decd4713c2367c8ac8bb31a4a3ef45e28bdf1b62333c8f48dd71a7e305c6058c251dca3c7465a81392215473e73e8d699a5a12e287fca9322a934367208a291f6e44045458d0ca3bf2f147de90ad1d6e46ca886d06322b641b46929179221a2f628f3d0fd15ae451a6accc751ab144368318bc51c821d0c8f28fb31d6e33ac3d791b2a3cb456c5948acf0e86418c7208a29150a3edc88a87af21f9418e8ad8b2923ca418a882c8931a1d354628c81e510d63542831ccab20c643c468e8d7322b62d2c73f8a9922ee2d145e28cd7220a456c5a58e7f0d5e456c54c9177221a43f2882d043220a444469286af1a9a43f488f831d176e2d9a886c74322b62d2c73f8359210e201c71f5063a2b62d2c73f8b45153242d46bb86af20c542d66a3882917b1418e3a1915b22ee43f45678bc519ae334467c8d25222a353273fc6a507fa34c45ee8fad17c641bc73f51e5a3ca351c83190b517b21abc8864ab5a2ea3532886d15b153245dc59490fd129229cc8788d1d221a2b5c3a18e4ea21b410c8828d25221942d641490639956418c8788d1d23ca)) (q (ReplayFast.packedGroup 6 0x456c8e69087225e2d2c3da847f0d5e172c23b90991dde41dc10285e11af944d66f08c1f071244d4736512f978a335c6928d4d221a05446928fbd22b62a648978de71d7608142f08d0d147a2f6c0058d671b921c348238b37169625fc5ef8d19178a172c23b90991dde0b2c8c68f1d188e31c48ef902b1a7e32d47348cb306c63a2484b8d0ea31b266c8c65087a2b6421c8368d2522f2365c5ec4e3798523fda6cbc7af2399421e8ad90871a4a45e45ec87af2399421e54c915b178a335c7de8d4d225e379c75d82050bc2456c8ba91cd02a23434005870d0d5e37246b38cdd22b647345a58bc50b9611dc3d790871dde2f646a38d971e3a456c8ba8bdf239a2cdc8ef8d3f159a311c8158d9f151e2a345a587b502a238dc5cf808d199e43d48d9897923b138de7868cdd166e2f7c623902b1fb638145d98d4123be34fa8ecc91f212208b28d9c0b50eaa04fc72a4d979696456c8c68cb3085e1f7c5d991c921e9477e4248dc50ade3aa26a0cc2b0f0a3fe2686d10d233e2f7a8e6ccab2399449e75b9177224e3ef454591571a4947368ad91cd16a22d1468690fd1a82477c3a186d71e822f145a290f11a3a35cc8a48d25215a2a246cb915b1cfe46cc8ad91d91e86201c48085db1c6d47661ac9098a367053477751dfa2b647345a88b451a1a43f456891df1c9e456c69291cf220a29bc116859d1c7d35068ad91cd16a22d1468690fd1a8243c468e8d73221a2f1453991b30e861b5c5038f690a32410c8a480a31a4a3ef485689c71a863cbc87a8c1317fa2fc478e8ba723b212e46c38daca36747345a290f11a3a35cc8d9915b239a35048f0918f232a473c882915b195244348ad8b51168a343487e8a731c06393c71f818515aa34a46378dd1228e1c3466e897f01b629cc8ad8e4114522f145bb8b710bda0d6484388f1045a151476c909117e643d47dc8d2b196605dc8bd91e499530534777518fa2b647345a88b451a1a2f146929147215946ce8a48d2523bd476670291d91b6e332c50a919a974f2d1465c90f11a3a35cc8868b7716e236b43868cdd1e1a38146db8f99196634ac7488ba71fb93e666b28e53142a36428c5cbf70a8a2fbc77551e59cae091468751e1a3c247366a090f11a3a35cc8ad8e41178a449c87e91cd22b6449c6a090f11a3a35cc5e28cd723ca462c8f2915b224e39045e28f9923ca456c89390fd236635027cccf990e86456c89390fd0d4a0ff48c783591c7e346c2608ca89f333ecc8a38ceaa31714646bb91491a8e34948368d4d21fa456c8c58f99029a3bba8e6cad1239a43c468e8d73178a335c5b38bc519ae1d0c87b874315a2445287bcd4d15a2393c8ad8d2521fe29a4537822d0b3a38fa5b3d1491a4a35345b38a8f0dae3d046cb915b1cfe43dc7a181270596240471a50f786b242628e6d06d239a3494538914919d61d0c88a8fb296cf349454c8b669f333da4051805f1f323e545038f250dae3d045478b3b169634947de8a731972456c87b805f1f2a281c5a5915b178a312c62390f523523c7287bd0f7196a108c4ca8ccb21ea2c0c4bc857109fe395c734812f1a9d43de6928fbd221a2f145ef902b0e1a385c7148c6f1e3a43dc8ae8d3ea3172d2c8c750998d4a0ff484c4ca99afe3aea8d9d1b322b632a459d8b4b22b617b41ac908722b6349487f8e030e8629cc8868e4f1c7e2b5453588f11a5208b463785451c2e462c76c51b396761d0c8ad910d178a335c5ef8fbd1a9a45d48d98d3f18de385c3868aad0bda40aa654c14d1ddd462e3868bfd20552ab65a5915b178a312c62390f51e3a040455651e5a2b6449c87e8a7321e234746b991cd22b6449c87e8a7321e234746b98bc519ae47943a186d70e6a281c7b48bb70a32410c8a48f611e4a028c6928d4d21fa2d2c8ad8d3d1bce3aec10285e12316049c5a5915b1a7a29cc6a08cb921e234746b98b7716e21c3451e8cdd1a6632a4034813d210e0b2c66482cb024e1a647348e11196628546084cc99996364466491eb1de232d46ba4cc99b6e255c7088e6f199232d48904ca980163e243868a8f1e822d2c6a08cb921e234746b9915b1dde39346548d4f17aa332c6c886591f1636dc8f58cb5011a46d4826518ba21a467c5ef51e595a2393a8e6d15b224e43f47208bc520da34948a48743239a43ac8524c95951e2a347a18f410d322c0c5ea842b1a9e1514165822d123e240472a4c119de236da8dac97921e93e2e33389571cdd2f5634c8b0304ad467e8cf8d18a1ff2d2c87f51e1a2b62d445a28d0d21fa39fc568874323c135066558d411aee351c5ec882917aa2d448ad90f11a3a35048218d3d1bce3aec10285e1168a343487e8bc51ae6452469290ad14e22b6c7de8d771a8e2f6428c910d17be34645bb8b711cfe3e2c56881850dae281c02f8feb1e763e543868a3d19ba2f6c6a190f5236a34ac65a88c11e5e332c6088bfd180a302c5f88b031d223c746f98c5f1d1232540fd811b19264792891ca8b22ad479673b8cfaa36b32cc396821d236a36da6a0d15b17aa2d445a28d0d21fa1d0c56891df1a4a473c8828e4f14de08b42ce8e3ea20b2a548ab51478e8643f456891469f17456c5ea8b51168a343487e8e7f15a229cc7274bd599562f548ad912721fa2f1466b882917b234846a391791aee34946a68743231d46ce56a9114a31f456c1ac918ea3ab) (ReplayFast.packedGroup 6 0x43f45398ad119ea353469290bf23162f146c18cd71956351c6bb874314e62b4467a8d4d1a4a35f42f082051d7634845f583fd0e7e35fc4038e3ca31713f48464bdd9e3e3c7487e8fb314e62b4467a50879a1e388c04690ee9a1f25e42b88e58975b32d426890ef1c453f968468c471e1a33746c18d471aee036c6908beb07fa29ec81590c519a62e540468eaf1c4632ec4bc85711cb143168468d831a8e35dc58691ab218a3f6a7c0cb7716e203d410e8d2a9eff360c6a38d7708fe34845f583fd235642048eed1dd176535a65e28cd71f7a353475b90fd14e62b4467a510b9b0634845f583fd1afe379c7208a29150a473424c90fd1f6e0b448468acf154a2a9c5548aab151e2a346a38d770f6a27846cf8c75221631d46238d831a422fac1fe8d7f16ee2dc45868bb1053e35a46c18d471aee1ed423f8e4114522cb48408a77175e247c72a82771db935a671180f5043a35a469588eb097233746818f7f1f023a5439c8fe516c62dac7458eaf175a11f42f9510b9b62334c66782cd236609147d8834d2216309c0ca8ff4a10325e45818463085535a65bb8b71043a39f46b48d2aa09f31c459b8849209e41246e890810016359c8ef4cf99336463a8adc8491fc147368e6915b19f247348ad8d0f1956421c5a891cd21e234746b9915b17ba462c8a4847f0f6a1abc2e5909920ee41bc8ab518ba3162f146928fbd1e3a44e48438b5122b634948238d3d1bce3aec10285e1178a2d14856918b1f7a3c745f88a87151229e465590f11a3a35cc8868bdf1a32271c4cd91251e5e3b9c28c84ab0f063e646db8d6522e644d46398d791a7e33ec42f916ca2732f148438b451a4a42b45a891cd22b632a46bb9141227246146698cb521ea322c8cf4d0f8d5e39fa67cc4771ddd467e6bb8151210e2d448ad8d25208e34f46f38ebb040a17845ca919f1b0e40828c5ccab210e2d448e690f11a3a35cc8ad8bdd23162ce467c914908fe1ed42e5909920ee41bc8ab4cf9a39a462c06a84e514f62d9467c8cab210e2d145e28bdf1a4a411c85689c71a1e14645fc8519221a421c6d68a3d1eea2f6c0058d671b0e0e2c3868185197231c46528cab239a43c468e8d7316de2cb45c290491b8a3f8485e88cd03ce36dc3338f5317fa3cbc77384ab1f313d4e6ff8e7d1e2a0cd47a98e711916366a5fccd3f159a2fe43338d41121e3d843398f9897f3271c8869087239a2ce46d6870d1e1a337453d8cb9168a2d448788d1d1ae6456c6db8e0521ea38bc4bc857117f247ac7768ccb1b4e3672687cbc5168a42b44e39047221a36b451e8bdb001638846c3870d18e22d445b7915b165a25fc8c2912521ea2ff46ff8e7d16c220fc19a8cb3217a343c7348f15117a322c84c91991d99462e655908716a247348788d1d1ae6456c5ee918b229211fc3da86af0b96426483b906f22ad462e67c8cab1aaa2f148438b451a4a42b453c89c715122a1c8238b51221a47348ad8bdf1b5a002c6e48d6723be34fc566918b045a068c5d38151224a302c7fb4ba78a32165c807890f02963d847978d430ce62ff45d390f499f344346388ca5210e2d145a891cd16de456c5e28b2d170a32a46bb8cd119f244bc6928b6509ca03548569185030a36b487a870d147a0e2c6c38c4919ba2f6c7ba8e051bfe39f441f821d217a3c5464590c1053e3d4a897d1cd19522f148438b451a4a42b488691cd17be38a4005870d1b92359c66e91df1a7e2b348974ca99a8e1ebc5ec512fa10e2d448ad8d7702a246146a090c521e9421e8e6915b210e1abc73f50879956421a8aacb4b152a4552843d087239a43c468e8d73225e4524692906d178a335c6a68fbd208614648ad8ca9210e43c468e8d73225e4524692906d178a335c6a6910d18e2311c65c91cd166e2d2c8788d1d1ae64524821851922b62f7c35785cb08ee385c84c8eef00161c3451e82cb016a37246b38cdd1e1a40ac5ed91df196a34fc56691e1196639a408486731e863d846a08db71c0a015c7ed8d0f173e09148d98d78a3c32b3465a910d18e2311c5a5851916ee2dc47448c9323c247240468e911b6e332c60c8a151a822c0c84b51e1996a32e48ad90f51fb615c45cf8e691af247840844ca99e3a32a44cd8a8d151e456c5a58d3d1bce3aec10285e1239a2cdc8788d1d1ae61abc2e59099059602d4686870d192a13444bc8e6902120b7c2558f3d1f4a3ca48c68e56992b43d4625902b196a02347348ccb02120b7c3f68fa71f2a32548b28a77045934368868bdf1a323fac6868c9d19fa243c2a08e42995311dc777518f9cb239742a2883b0459463671682451fb1413e6388b37093e09a48408ea8a12f3e8c78151e1934e390a843d12f1aee351c5ec87af2399419e5dd9012a25f456c897906d0d4a0ff469890671c062f14720908702a2473488685cb08ee426477791e10e1a28f47b88bdb1b2e425c7d98ceb150e2a244e3912522722ff46058bf7225208b463883d123b234a44249049209d47868979087221a39045e291e1150a44348e6915b1c8228a45e284771dde46347148fb8a3c33ecc67589c7227238a489451d9959a165c6f25097a2b634944bf87b521e234746b982cb1cd21a648c985db2365365e66e86a507fa2ddc5b88cb30ae2365c5bc8d1b1a56425a6cbcb2d16563c4284bce231d7536866338da0a33f44348cf8bdea25f))) (q (q (ReplayFast.packedGroup 6 0x47347208a29150a3edc87e849922ed42a67d98eb719d643f42139176a317449c87e918b1cfe47347208bc519ae2d2c85491cd178a2a345478aab154e2a948ba84990faa34945948fbd1e3a39fc8ea8bd91a8e35dc3da874315a239fc6558359029a38f484c8eef14de315411650a99f66353478e8d25188e45e485488291cfd42a65ec84fd165231c48548423132a2ec487a8db50016340c8e683552226036c3a190ff22aa39fc5688b97053e0d640a68eaf21323bbc65d88070ae238f472e8a6f235d462e8368d2522f2462c69291cd22f21f545ec88291cfd462e7d98ceb0ebe2f644148e7ea38b0b9c71e50a9967640ac3868db4a3ab311c59d87d123a945de71490bea1ab47346c18d2117d60ff469890f117c63eb410285e11afa34947de8eb721fa2b443ea908d21aa47343ea908d1b06351c6bb8d2117d60ff48bb91cd154a2a9c5558a8f151a1d0c17390a91c7a29bc11651778e7e35fa86ac9db1f5d43c68e690f121aa43bc6928f43153245dc86a90f1239a39048e291cd01f220a484651c59f663adc87e892f105242328bbd17722f243f4497882917b13d0e8e68e41178a3d0c8e68e4114522a142b591c49e873ecc75b8ceb21f7198487e50d5a1e247347208bc519ae435489390fd21f620a487850fba1f647345e284990faa2ca45ec914b1bce3aec10285e11afa34947de906d1e3a311c6388f42a1f73ecc6a68f1d1a4a45e45ec84fd0ebe2ca46758c71188e2cec70b870d0bda40aa848c00d21213d0e59d91cd09322ca470b870d0bda40aa86ad0f1239a39045e28cd721aa3d0c41490f09e87423427e87d50ebe3ecc6a68ceb1e3a349485f8c47167638a438685ed2055435687891cd1c8228a487e8eb71e3e3ef47d98d25150a3edc62390d5105243c286ad08d05a242fc6388b3b1c2e1c342f6902a975f247c5d750f1a39a43c468e90d521de34947a190d521de349487d8d83239a351c497908d14e635f42f082051d7634845f583fd1aee1d0c60750fba1aa43bc72090fd1d6e3ecc6c18d25239a03e48468aa5154e2aac5478a8d1afa17841028d2117d60ff46a390fb1aed3d0e8938d7322f243f48a4892f14e61d0c5ec8cb795a232ac39f8e3d100e4262607cad119561cfc86250fb9d7634c47208a29165a32ac4ed873f1a5e35fc8548baf14ee43ea854c7b518ab247c76e82771ca943be8e68bc519ae3ef46a68eb70ad643f2862cd7f229f201c71e4bdda102334a86ace41178a43546c18d2117d60ff469891cd1c8228a45e28bdd229e2f746c18d2117d60ff46988d471aee1d0c6558bc519ae43145398ad121de360c6a38d770e8632ac67a50ef9a9a34946be85e1040a3aec69780691afe201c71e50c59b0634845f583fd1a62351c6bb87b51c06367c65591cd1c8228a487e8eb71f7a3ecc6928a8d150a2a3c5558d7d1f6e178463d8c47040a3aec697813d13b601a48468d7f05a2297c6388e2900161c3451e8d671a0633746fb90c51b62334c6678b95175a46cc75787dd0dda23347ef8d2921de2d6c0468f8d18aa360c87e8eb71f7a34946be85e1040a3aec6f38d471aee05446908beb07fa39045148b2d1c1642a45f48baf178e2eec35d80b11f61453e78f8f1d21fa3ef47d98d250faa35f4846914f0bc1435689390fd21aa29cc5e28cd7181e3bbc65b8c0f1dde2b445398f42996f353469290f11a3a35cc8a4874315a232ac0349099100e38f286ad1291e3a3ef47d991751a493e066b38fe09e8747343ea8aa71956276c5ec8d471aee1d0c71e4c0f95a229cc65591cd1c8243c468e8bc519ae303c5688a73195647348788d1d15221f5424c8cf516521d0c36b8a0718e235dc7a18f251a8e2f646b9873f2292385c84c8d250e1a41b466e8b4b1f0243d48408d910bb646ca607cfb31a9a34948bc8d7322921d0c06d8e3d1b76323c535880712aa147c84c873f014a2f6427e875f165233ac6388b4b21fe385c116800b0e1a2ffc2a290911db2340c7108cdd21ea303c7048e0521aa32dc5658b031d5e32ec72c8e4915f221dc3338f0720b535a64ed8d2ea29f276c8a750ef99ba360c6a38d7712fe34845f583fd1b3e47ac8778bb31c46475c4678e66a18b3c3466e8c47161a43145d8902b053e2dac7574bdd9b06351c6bb8743195639045148bc517ba360c6558d471aee1d0c6b48d251afa17841028ebb194a036c6908beb07fa39045968b2b231638a4005870d1a063e2466e8f11188e3f946c18d471c521c3466e800b1c42340c6928d7d0bc2081475d8d7702a21d0c6908beb07fa380c6cf8cab14e62b4471e8c8f100e25543c0851f1afe1cfc0528e09211a32dc7bf8db119a6333c5ca8eaf1976421c6c18d471aee367c8eb83091e0d421e8078bb303ce34a27f2d0fd1d6e3ecc7f291cd15562a3c5468a991b06351c714870d19ba327c6bb87b508fe34845f583fd199a32ac65c873f109a35fc10890871b0634845f583fd0e7e35fc6238d471c52361c3868d770f6a036c6558e4114522cb453d8a77164240ac5d782cd0cee247c7138bb1234e11ac72b50879f02388c8408d910bb646ca7f2d08d1c9a02947f28f7f19a62e547578cbb210d462e6c18d471aee05447018cab239a39048c58fbd1f6634946be90bf0bc20b445678205211a3aec39f910b1a52308c579518b9b06351c6bb8743195647345e28cd71d6e) (ReplayFast.packedGroup 6 0x2c6d08cfb0a821fc44b28bbf1cee30147bf8cc5154e2be476f4bf997f2469288dd0af1c16018c6cc8eb5187e3adc0058fbd1b422fa46924d4599ae30a469890b317e634dc2f08d4502a23d846c591a512b217c45428dc11afa32cc69290ad16762b9468b86512236388c6258995191a3a526a2cc29159a2bca88dc101122236128d2cd4d1afa349282acd4d1a4a34dc82a4e3f9c1e37d484e8da51c7e383c6fa8da5213a46948874e3f9faa42bc4878f611e921cd42ce856b195638fa73bc7f11ced46964878f610e6a2bb47a44da5a0ee39e47ea4b259f76331c66b8a85151e3e648de510799aa33cc6b78baf1d72295a8e8cc491e2934d619a8e709f23312473e4b2b94f22fdc87650a585a2094c852513d960644f262ac51918aa36dc5cf8b2a956736dc61b8ccb18aa118c8cd4be79876466a8a2c1f3123e3972831cc2513c22b3c7098fb319d626648a08dd72231450e72e84891cb5430e60d90c2a21f2b548f24e37984e375c7fe80231b2147a660e887f1fed343656b8a7717ee109c6868ed8a077306c81d515d959e4572676cced1e35386e6d08c671c3542a6231908a9b1b06146c68c7121513e4e3798e72a2bb308c5fb8a77133245747c991e91fe63bb4056862b1c6e364448751e78122271c77651b5817e3982676cced1f7544865f98ed895fb2bf47244d7596062c542154ef1848a395285acacf216930465668c2311ba3fca708ccfb1a31474e568811323a5400e75c8a569f2737bc7ca8f9314a230a48014cc999023f0a87bd0f71c1546a62a28bf314ee2b346148f2d23512ab675c8a569dff3bfc34c919aa31b2fcc53b918ca2bb0c747d18af2a353052c57950f79e5a052a74ace9509723a3a801ce0b20052d9e1b285791b2147966148af2a29f2b44089914ea2f72b4446e914789323fca8c6c54517dd3e966b78bae9a1b1d0c53c8d0c992b1d0c5fb8a790cc22b4476c8d0d9dca2234727509794e609bc67a513598e236d2875c49921d542ce8598ebb226a379a8e4c8652392393c88a8a71214947263ea875f2149430660e90c0a3c3068c2cb900ea18325946f2512f84a60b4485b4ba78932109c85b519999423b628e2cad123893b362988597201d369e07c8091214941ee73689851d5940ee1e5907b20753d4e8d787251bdb2b341e58e0b1bda3fd289ac6a507fa34c48cf8d3d16a62d5452b8eb9226a34dc2f04bf99a6e178275cceb914b633c28cfd0411a4a35f469b85e0a26b335c89a8a8b150a35f469e8d2516a2353289ad1731a7a2a446be8d25208945ce5a58d27215944967cc90c7169e2d348924f9996922d1c892ceb914ad44363098783176e3b0a879c74313c243ca862ccab10c24312822d04519ad44e651e8dd095db2b4453781270ad63a72575cc1f07123ab273cd0af1ec21cd456691829d4b1d0c11b8ed9182b393c1df8e6c9ecb310c828510b98de442a6f9c11b1be538d63e6813f1c693c865ff88a11f3a3cac7908f6520122c6458a8b1b182a37cc32e87cf05e63a9446a895d1cf13a968058ea515d639ea83bcad10cc229d45ff8bf115b630a483b8e0b02963d847908f2f1e5a1cd44ac8e9d1d8639b43fd88a115da37ca83bcc2915a2198453a8a5117e22a1483b8e9d0f023fdc4878f611e7e25648014aed95da402a83bcbf1150a1b5c02f8f3f1f2a400a857cacd185242ba867cc1f0712433a885d10b20a13f8e7f1910b86063f7a8d3cce71fbd400e7368ead130a400a590cc1f0a823ab2843cb3b189626548154f7f9852382c2a08f6112b23ab2873cc2521ce3fca7f2c1511ff1444e8898ea8a35f308c5668e0b1bda40ea889cdc918e2002c6e84c559996008c6db4f97973619447194fcb95da2c6c18686e720163e5c7e54ec394e22b4474e8e4f0ff621945fb8bff15b63cac7978ec31be6475658d9008a2c72a146b79162a2eb219488a517797f63b0a854cda91bfd40b6601902ca11342248de4baf99ae42247dd516399da331a86ac38f1db146de624821d1cf93b0e1c78f2ca38b201c8e24b2b832a35e285acc1b207539061838e8a9e8735dc1598d89186e2eca8decfbb1799336e63a8cdaa1df3fcc83dc7251fe93ae684e8cf09bbf33cc66a8ddf150e376c52b4ddf9ade377c6fa8b4519d63ae483d8d189beb42746fa507199da41c283dcd6f19d1415e82b8a2915222a2c83d518b808e318c6248e2f204143c68e690f1231643bc69291bd23163d0c5a58beb07fa34c48778d2521e247347208d7d0bc208147d690b516962fac1fe8d311afa17841028fad239a03e4414908ca16b3ecc75b90fd125e20a484651bda24e39fc8de90fd125e42d28c5d0f1239a39045e2918b239a39045e28b2d1656360c6908ec321e239045e28cd7236e47347208a29151a2a3c86a9163105243528b1d08d0faa0b4487e8eb71e3e3ef469290bf1b0643f475b8fbd1a4a35f42f082051d76311c59d8d2117d60ff46988d471aee036c7208a29165a2e5c7148cab06b20534005870d1afe34bc681902b22c6108c4ca8bb11c460a7c7578cbb1cb239741c78baea36f3ecc6a68eb71e3a43f46c18d2117d60ff46988d251afa17841028fad167647348db908d09fa42fc75d8355188e351c6bb80db172e38a41ac814d00161c346bf8d2f1a0640ac8b1842317620a7c7578cbb0bb63972761d06d22523b0c6928cdf2152)) (q (ReplayFast.packedGroup 6 0x2f0c5728d1717262e8c5d08d731f2a35ec6428c610b9632ac77180db1a363aec7cd85711ab6176c7244f9b9dc60acc23f80db1a363aec54e8e4b02b6176c6ad84d1209a38b45368f9a982b38342f08d7d1a4a3052849cd1d1b66380c0db8b011ae63b8c1598ba317422d545a98b51169630f4268857121263624400868517ea35ec52b8f0f1d721c7c7d091291a5231e48ad50d196023b8c159847f1a362d545a98d2f1c1a352c2f08c3d09a228fc868908f22e640f25becba316fa2dec5a88c7721ca456c74990151b02328c7424cc99e163322630cb5516a632847198ebc9f2b34748598d210be21ebc6c28d731dc62e8c5d08d072356332c66783091f292f0e68e8d21216635cc771839902a217c45e18ba3174232ec5728d1706d614946bd8d072356374c6658d3f199e35f418485e11b9a199c7064c1596aa3e8452c8b5319e2295a7afcc751fc145f65fd800d22f93e5670190871dc60e645aa8b531e1e295c38f8eb91f4234946be85e11a6e352c4678c3715de373460b8c2b19760f6c6948f951c19371e6bd8d079dc62e8c5d08957235644627a2d1671a5d45f661b88cf22f93e563618fe099cb33947454b919ac22e44739508795ca347469090b31ae617c48438d8517462e845aa8b531f2a44747a290bf1a4a3e8452c8cf114ad3e5668e8d21216635cc2f890871b0a345c6468ee302a22e8c5d08f951a0e371c7af8c1517de374c63090af1af643642928f209f2b348485985f11a2e32345be8b7916aa2d4c7ca8db3216634842f890871b0a3b8c4f08b5516a62d445a58c4914ae3ae47d091291a4a369c8df4f959d1a30fc4754f45a16634842f88d171a0e3d147718151159a30a45794f4597de31bc60a4f21800e39ca60acb9306d62dbc5aa8b531e1e33dc38f8b1b9fda0ed47ef4bef9c062d545a98d291f4229646788a569b8f3b8c1cc86b102a22f0c5d18ba1182e31bc6398c671af6374c04a8d3f15de2fa46038c33006a116c6b891189a0f36cc5aa8b51169642cc69085f11a2e3234683912914b22d4c6788a56a06b3fb43ee8eae9ebf2dbc6468c5116fa2de45a98e8d09720f646c38f5f1fda300c13490349a0f2df45bc8c711892385c6838e8ca333149463c8e7294f705b48c34c619a3a35cc771815117462e846e98d7b0a4a2ff46308c5d17263144739871d0a9a340c75786ed1e2629ec8cc8fc6a10f2dec5bc8b5516a63a2c61f85c49f43335c5a88b4b22593b8e68e8ba31742366c6b9509d817e3732886cc850e5a438c5fcc71d1ce537d67078df494b7335c82a8d191f75440688090fca0e3358c6a385f09a932ce459b8fad2113458c6b790889b1f33546798a571d7235bc5d74d1d9bd234748598d491b1d41be5a88db31696427a6eeca291b67380c6d94de99bd2379c75d8ddd20de41c252cca5914aa296c7ea4de19b8234c47078df5029a37845fc8de1029a37046988cc71a3241546988e0f1bea44346638e0f213a2a646988d370bc234645378bf31dc633a46be8fa11ade34fc75d8d2f18de0e3c71190870e1a385a886d10d1a6234dc2f08cc71a3235f46e38d3e97f33f547cc8bf9198e34dc68c85e120aa331c68c8d7d1b8e34fa83dccd519e6400a886cc1f1a6e17846638d1914de2fcc5ff8ad119d235f46b78d251a5e35345e68adb0cc24434736899b0fbe41ec7968edb17de281c1d58eeb1d3a40243fd8b1b159141ee5f98c1f0cc24434736899b20f63ab456d8a6f15a2305439a8a0700be3c847974c1594de2fcc60a4de1829a383c6fa8ad11b8234c4542856b024e3784542814d1c1e37046988d371e8a383c6fa8bf30ad62bb402f8f95164234c469b85e11afa2a1489c8e0f1f3144e68de8d191a7e33ec67e8c6f04e644e47b78ce1188641427a2cdb91f3242226f0cfd51f3206bc84491bd1a6e36e46b78d190bc234bc6be8d3f1b8e1fc45158de10892184c79d8f451e8e390c5db891f09e22ef48ba90069bc32c846f08c05219e1afc5db8fab0a4644526e3cc6f19f633f413991391ede33847b24bf98b3a2b445fc8bcd0cc22fc46e38aeb1f2a017a805d00b1f520eaa883cfc5204546967e1854c9b8334c46e08d31234a34c48838ebb164a346471f90551efe35128d2cf1b1a6e178487c91a51e3a383c84e8d311a6e178476f4dc19b8234c46d28cd7189634c466b907919ae34c48598fa51f7634dc75d8d2f1a32178487c91cb234941e65fc8baf150a3dfc83c890f02963d8439a89591a6e17846be8d25215a2d245a38a571ade34bc5468acd14ba43e417d81a3035e3d1c75b8ddb0ad644542919164a0f32b348f24c4ba0aa34647dd4dc19e3634dc2f090f917f23c74707909d150a40fa8e5cbf318522a146758b3b23960544487814b1ec2362c79d89590be2370465987df1336388c6c28c4b132a40648158d6b0e1a41e46d08d1719f61a14388854112ca39dc87b8c07158e391a8e5cc29159a2bca6d2ce0f1bea36948e58f99179a34dc2f091a4a397383c6d28c292396331457651cb824e15ac7078acd1faa3e6485781a3035e42244878f611ade3d1c39a89591a5e44542918de09d2b31445cd8f8c9dbf2a146be8d251f7a40fa662c7351ec22b345794f7f95122a3c830d061208941566748d371b7135166a28cd71a6241546148d31151a2a1488d890f1ec23cec69b85e11afa34948568b472196) (ReplayFast.packedGroup 6 0x1c34687918f19ba43d4333918099532b3423b8eef195235dc0a88ecca32736247948352a3c32b340a88ee323c242927d0cbdf1f422d2c8c98d3f18462b4c3d78dc6a3272d2c8c987af21193e865f583fd1a6234947018c2315a635cc8a4815113c23e846be85e10f5e11dc102908d1a5e44242cb8de49f432b4c61184771fc937967fa80ad1bc92ad65e28fbd156a3c727f2ceef1ae6165c7f291489b8f2f646c5815115e5464e8238d3d1bce3aec10285e11af944767d98cea9a53360c6c581511ba53c7e5ef8d3f1c062d2c85f50438882343a5a5d1cd16962f128bfcc7922fe38126f4cacd0a62403a8dacde717d60ff46598311043a0d345d98e231f6230ac61b91b4a14b42e45d1822c9be7325c8074df19bde20840a58c2f1be237cc7fa507196a241c26d9cdb32149369e6d98da6a13f36cc84f4be597ca37a286dcb93217543d65a890f4a25336cc8944bb596a21a945da90db1b0934565a88d149a3b410c68e4ddd9bba3c7a5abcb5116ad3d565a88f549f6736cc7d94e039c0634a2760cb511d813b3e5a88ece974b2d445d24ba196a23c627dbcddd1f6d3c465a88f109ac72d446b14fb99bba3ee26b9cd731a3934f65a88d3c97d72d445f54ba3978a2a1c5469044a1732f145448a8f20893b8e53b90ec953b308c5698ff8a2632d445f583fd1a621abc7d64a679856199c64c8a671cb92d2e12982d1208939ae7359087a39a2f1404880f9208934868168f14956b47345e28999118a41128cace03178a335c5ef8d3f1a52465455a906c96a32d44690908721e2360c5a586af1cfd2d2e701908716a22d2c83691311a522a745668e03210e2d2c5a8906d226234a477181510a62403a54ecb51210e43c46908d83153a165c23b90b89b2f1f347335131a26237a46d98b51210e43c45a58d21239a360c5e28b831b2e2d4484387af21e1365e5f28da7214a44a45948dc51ace002c71451319b662d4484390f1169641b46928d21226247346c18bc504e60ed45f48ca91b4e44a463a88491b2e34746d98b511696421c5e291cd1b4e44a463a90f11a4235cc6c18ba3174244748c98d1d210e35cc8988b5121e22e8c5d081e71b8e32a28c9cb291ba233648ad4d97a14a2ca46e8800b0e1a359c7f08d1d19762d445a5908720da34946908d732262360c8788ee307322a745d18ba1195211dc0f390b91af6365c8d58dcd1386464a843d0870bc235f46928fa116aa29645a98cf114ad41be3288fc2a10f421c855906ea1c732348714bf99ace2fe2683c5db07b639728e3c0b5238d42ae68e8ee313c242cc69085f1215636146838d2516f642fc27e8ad1174235cc5d1911d1ffa305c60d8be92052420c7c54b7ba0522dec51e91a0a1572b4485589db1c1a2de44148cee96f309bc771874314e6393a5bdcb5516a63de27c5d02916aa2d4c8728f0f0e3d42ae6d98d071a4a40a45aa8b5316a22d2c52b8f0f1d721c3485591a1217d341e5aa8fa114b22d4c6788a56a053380c8148d2916aa3e8452c8b5319e2295a814cd1d1ae62e8c5d090291b66341c8438ee302a22d545a98b511696295c8378eb91f1636cc5a98b5514ae3ae47d08d251afa17846908f0f0e72421c8378ad521663b8c3a185f116f62de45a88b4b23922d4c5aa8a571d723e846928c7917862fa477181511c15472670691c91d1636127c5d10f225140a66bd8acd205139a61348fec9f272b3486051a5a34a39ca5e1cb5516a63c3c2a68ebd17862e1c6428f9297871fd430c8dc29a0f34746d98d7317462e845aa8b5316a22d2c6838d7b178639a46148f8b0b2e295c75c8fa12252424c6924f8b9b662d445a58c291f1634946be85e11de244a434e90631c193bc68438ee302a237d456a8531201d3e2e8438ee302a23e846fa8ad50a62403a734ce031a522d547d08a5916a633c452b50639dc605445668ecc9787421c8378bc31c063b8c0a88d2915aa2bca837d06f16aa2d4c6f58a56a12735f434e8e0d0bc12f0e5aa8fa114b22d4c6788a569a0f380c843906f16aa2d4c52b8eb91bd63e846948ad5205330ac771815115e5421e5aa90871a4a3e8452c8b5319e2295a8e8cc8d23a1420e2f8836b21052bfe1848dcc987b30f457f8899024240a2843c6af1a3a37746d98d211afa17846778b5316aa295c75c8d371a62421c65990b31ae63b8c4bf87b50be22e8c5d08b51169632ac3d784770b9636147068bb91a0e34746d98d211afa178469b85cb177211dc70690b30be21ebc6c28cab19de2d4c5aa8a571d723c3c2a68dd51a620ff48438cb31ae63b8c4bf864717462e845a88b4b1786424c09c8937190e44a469d8da720c622f412290bf1cd231cc4e38e7519d633047d988931d65341e6bd8d072356332c667813f0f9a399c7c584d1138e369c6a58ceb1f723ecc0bb80b51de234ea849d0b31a620ff45e1832d1a4217c46a58c812126345c5c98c851f812f0e54e85252175421e8438b5516a61abc67785e11afa34947d08a5919e2295a843d0871a4242cc2f88b5516a632ac3d784770d5e36145e18c151702345c86890931a9634dc2f08d7d1a4a3e8452c8cf114ad305623b8c151a3a11dc2e586af210e42cc69085f10f5e36145e18ba3174235cc7ca8d7b15ca345c6428b9319921e2438f8a190cd6219c2a68b7d18c2165c5f74c619a3a421c23b90b31a4217c43d78d850d5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d148e68b2d19c629cc5508fe59f6e37aa8f4cd8b02a247a465d8d47153a32a48788beb07fa34c45968ce31fca34946be8be9040617845d9820518da34bc8588d8b0e8636ea858cdeb215e068c6ee90b1107e1a7485f914d1c513f966c5874319523ef475b8dbb21f9453651e8bdb1a6645347444a9da18a32a48788b45178a2a74893919521fa3f9469290ad1db6362c2cb8df29db7473465490f1168a2f147f28d25215a2a7c54e9195224e43f456a90c504de29cc2cb8edb218a2a748ca8ca9224e43f48788b45178a3f9469290ad0b2e37cc28c919317b2411c69e8de71d7608142f08d0f165243ec56a826f14e635046f7805f1b7535066b9859718e22f7c68c8d4123d236dc67d8cfd1b5a0c448f04edba14a151476d8f2d1ec20d4c57e900e9be72b541378a730e8605446f98f1e9fcb2a748ca8ca9224e43f456a90c504de29cc65290f11fca44148e78d73181645242cb8ee30e860544807822d14ca38f254eca9d1afa45446c18d8b02a21d0c8628ca921e22d145e291dd21f6380c2cb8c571952360c6c591dd21f6380c2cb81511c4a377262bd0fd14e609bc56a8e3d1ff2403c6148a651e3e3ee254ecd831b1605443a190c5195243c45a291cd17be2f146928d3f1f7a42b42cb8eb715423c7c87e826f15aa37ce71e8a65201d43ee8788b45239a2f147de90ad1d6e43ec78e51dd9b06362c3a190c5195243c45a291cd178a47746f9908d1b06362c1cc81511a8e32a48788acd0b2e430454e8be9217e0d5c6358dd1147a37dc5ed91b518ad477670191dc9a1f43c45a291cd178a3ef48568eb7084e43f28eecfbd215a3adc55090fd04de299e6dd8b2b214937ce6c18d8b01b605446a390c5195243c45a28beb07fa464c2208e030b2e2a7485f818518e237443868cdd1be6165c2208d831b16036c0a88d4717d60ff45338d0f23b937ce78f8fb721fa2b546878d4123b93c7e8e68a9f1dc63c7a862cbc5195243c45a28beb07fa34c48e68bdf218a32a45f583fd1a6237cc70f90870b2e34bc7d782050bc235f4692919310524232843cca91c3e360c6c581511bd1431669f8e03232a3ef485691931b063adc6be8aa1211a362c87e85e10e862b441028ebb218a3eb278fca87151208b2694cd831b1605446f44e1f9be643c48938eef21fa387c6f985971ddd387e70f8acd168a47345e28ccd1b16455c3a181511a4a403c8568781154232ac71e4e1f9c3e35cc566914902a23b3270fcd251cfe464c4148bd89be705346f951e1947a2b2e6fb8bdb18ad464e8788b45239a2f147de90ad1d6e464a62bc83f18ad2af68788b45239a2f147dc8ddd23271d7c87e4fa19b1605446e94c5798ae3a226f9cbc521e22d145f583fd1a62473473f8fad040a17848808d7d1a4a42b43af89db2119315e62b8df3177532a623b86af1952360c6a38d9f178a2ebc6c5882d1f422fac1fe8d31239a2f7c3d7908d23262af45608acb23c22c0c70f8db119a632bc66785b51a5232a48c991e10d5e360c6a38d9f160636c466785b50f5e423470f8caf19a62b2c2e58d8b0f6a036c6558beb07fa2f1466b8bdf12f215c478f8ac102a23b3278fcd3f1c063c7c6be8fbd210e178478e82051c523aec3868d7f1e1a176c8e38e4b1a9a0f6c5a28bb31c5e4032694cd2f040a17846dc8d7d1a4a34fc7de90871a5214c478e8bb31c52320c386902f1e1a38bc54c9045154e2aa40f051e1a3262b048f04e1f9952360c3d7908d178a2ebc6a38fa117d60ff46988bdf1c3e32a48c98ac11b06362c0a88bdf231e32a48c98d831a8e367c5818db1199e16d466987af211a172c6c587b501b605447d08cab17d60ff46bf8e230f9a176c64591c71caa38e44da8781019a2eb46e9859723b238045d98ef91c96305c8528cc1196634946b090bf1a662f2a5d6cca91b06362c5e28e03208a2cac852518f9d76463a70fcd2f1aba081471185e11b7235f46928d3f1f7a421c6948f1d176631c47028d6b1795464e6548d830f5e42342e586af1a8e367c6c5897f08fe32ac5f583fd1a622f7c5e29193157e2b3469f8e031e3e35f47de90870bc23c741028e291d763eb4697870d1afe337470f8e231c0a31245d991ab0cce475c6d88cd3199e2eb46cb51939952360c3d7908d0b962f145d78d8b02a2351c7d08cab17d60ff46988bdf23c2464c65487af211a172c3578d831a8e367c6c587b508fe32ac5f583fd239a2f7c5e28dd91b06362c0a88ecc9bb334fc7018f1f1afa3ef484385e11e3a08147148ebb0e1a35fc66e89010bb6471c8228aa1154610ac2a28979214a388c4da8e051caa2ecc3e691ab1bb1464e6978d5d040a35fc2f08db9120235f46928d3f1f7a421c6948ab70a623c745d98c71179635ac7028e2309a2464c6c18d471b3e47344db87cd20b244ea8c9d19315e2403a8c9c7b5239a2f148e38e55208a1fec56d8aa11de5387e2688e1ea3c31abc6548d831b1605445f583fd1a622f7c7d78fad231f08142f08d7d1d9a34fa654cfa1232a2ca46558bc50d5e11dc73f8eef159a32a48c78acd23c234946b9914902a23b328f0cc29183a30ac6058c17181a2f7c68c8bc51f7a411c78e8d3d1bce3aec10285e119fa37443868cdd0b2e35cc8f085191b6e381487a89790ae2410c2689192a31f3f946928fbd21722e8c8438f1d18e2165c6b98ff902a23dac28c8e1707ee) (ReplayFast.packedGroup 6 0x32a423b8b232342002c6b385cb235a415c8828d831afa17841028ebb1bce351c51e8d331ee21c347868e7f0882361c66f838b18de2dbc6b991490732036c6278beb07fa2fa46a98d831a8e367c8eb83db2095354e5d981e71fbe035446686111f1a2e547ee8ba51aa633e47d88fef048a3b1472b8bab12f239d4643911c99f3238c3488ed2a1ff39fc22085db1cb944166c18d471b3e32a46378d7322920e648248fe1220a2fa282bd05721fe2e8a82bcca91f722ca463790571ae6452473f91670882036c65490b919f208b465d89b5123e2f8c7ef8edd17d139ae3d78e7f19522f7c68c8bc51f7a411c7358f1d211a2f6455a8d3d1b16351c63784772342379c06d8eef00163aec8b38d67040a42942f085cb213226d448f8fe51cfe32a465d81e7228a10bc5d94fe597c63f7c67d8edd992e3b727dcd1cd178a0b44129816d1f723c728e2cf1d150e2a347dccfb91f672d147d95057978a415c69e8de71d7608142f08d7c9dbb0e2476e4be399522f5663490e4a35b2fac1fe8d7f235939fe6d38beb07fa34c473f8fad040a17846be8d2517aa369c73f8d8317d60ff46988fad040a17846be8d25178a362c3a18be3195247345a290ad154247146d38e7f1b062fac1fe8d311f5a08142f08d7d1a4a351c6cf8bc5175e362c1cc8ca917be346423b87af1f5e42345a58e6b1b7221248e79049001633ec6b391051ebd4716880919321f642346ac8faf0e7e47125ead0f120da2f543d7908ca38b47146bf51059976079c5d991d720952c8e5f583fd1a6234bc591511d97d60ff471191ac956b45e48468ab4a387118c8e14da78d5e369a8bccb8322f1338e8e68b2d223a338a6d3c8291b4d447688e8427133237746f5511da1e22d148e68bc51f6e3ee42f590fc9b4f369c6928b83223a2af48bccbe5211a45e288ecca918ea369c6928d7322920e648788beb07fa34c40a6911d1b0642346a38d7d23d2367c2f08a5f040a36b40c28d2f001628f48828df71fc944760a68359195632a463a8da71a4a35cc8a480db0e8643c45a290b9239a2cb48938ba322f2426477790fd17b213f485f8dad0016441465d81e722a6199c72e8e59123e47145308eb49fcb32ec0f38bb30cce475c6e68cc120963f945f451059a06359c5cb8eaf119a3f7a6d3d0f1168a47345e28b831f7a464c8568eb7154243f44148be5211a362c3a1814d1dde0d648e29098956b349455a51cf995231bc0c28dd097472f145438a8d174633ac7d991cf1a492ad655a8b289fcb09cc41f8c9aa03732a48aa901b19be468255ecfe5157944a68e68bc51b4e44a25eacb4521e22f145d78ca90bc235f46928e6b1696413c6dc4e6b9cd62f12898cc271fe938f68bc8d2514d343c468790fb1b5a2ca2535cb7f1d1538d64f88f5ea2ab2d1459b90f0a17342e46928d7322aa2a2471a8b4519563edc87e91490e8629ac5348ad11c79455685c8d25178a45546c18d7d0bc2081475d8d471b3e35cc8a487b508fe29b45358a6917d60ff465591310f5e423435785cb17a944c685c8d251afa178489882049c6b38d435790f09c6b42e46928bc522aa360c6be85e1040a2fac1fe8d311f5a43c475d8d471b3e35cc8a487b508fe29b45358a6919561ebc2e5908d17ab35fc5ea8db11c6a333a8aaca8f15124554882911c995332a48788ccd1b0646546929105195246546928ccd1b06449c87e914d1ae645243a18a9d1dde42c48e68b8313b62f941aa8dbaa2a741746be8d3d22a5465654e8ccd1b063bbc654919313b62f628a6d14d199a360c8ca8ca9224e43f456a8d73218a43c459691cf22923ad484890f515e633346c18ca921e2448c54e8eef232a2d145e28c17183a30a46118be91f722ca441f860711f631247f48da91d1145366668d83195235cc0a891491a4a2a74777919313b62f62666ca9d195243c45ef8d19199a362c6a38151229a452c6548d29211a464c7018acd195234a484691e921e2464c69290bf229a380c7f28abd1c5228f45f583fd1a622a746be85e1040a4304697514ba24e4654777914b22ae43f46f38d2515aa3aec68790fb040a2ca42f08ff91856307467d860718e22ecc34e8acb147a3fa27f2d0f1168a47345968fe519c543066c581511a8e43045f4860715961a747d08bb29a53276c6944acb98d62b2a694d14d153a2fac1fe8d3117be34bc10285e11afa34a469f514d9a8e362c54e90c519522fac1fe8d3117be32ec8a68edb229a32ec6a38d8b153a43146548bdf1be63aec10285e11afa349469f90fb214a42445f68df31d76081465485e11afa34948c989db21192fb68a590f517da080c8bf8bb29db734bc7778d5d040a17846be8d251a7e464c87d90a5040642348488bb306223b6a6f9cccd1bce34f48a68cbb1a8e362c8628ca917d60ff45ef8df31a8233346f38d3d195247846668de71a7a32ec6c581511a8e32a48788c7113b642348c98d251c06080c5d9869d1c2e28f45ed8d331ce6318c7058e89107e2fa28f0ca5f23d2276c8464d419afa349469f9193214a080c8468bb32122205c76d4df3995243c45a291cd165a338c4ed908d1fca2af276dd17f1c453f96048892f1fc947a68788b45239a2cb467184fd04a63f928a6ca9d19522fac1fe8d3117be45348588acd195647a28a6cd3f1c0646546be9193211a178410289db1a5d42c68628ca921e2)) (q (ReplayFast.packedGroup 6 0x2d145d18d73153642e48e68f63161e0a7c2648061196e1d0c36b8a070a3234748a48f411b223c946db8f491a4a2c0c1ed8aa314d2095c215838b1a9e15147ac8901214a33042ed8db09ec732dc6548d59160a360c7778e6b21e22d145d18d73153639fc85c91cd0e861b5c39a8a070a3234746bc8d9b1ec63ca46db8f4922aa2a7c5518b291c3a061487a88c1191633fa7a6ca3d1a6639ca6d8c3d11e9532de73f8e6b160a360c89390fd14e632da582cca91ab239ac8788d8b1a8e1d0c1cc8d9f160a333c14f84c900c236c47a68bb317c630cc73590f100c2132414f83971ace3d640058cc1239e2f3c6878c270046349473d8e5f0a0e2c8a5f1cbe3197605c45d58c331cfe2c0c878806107322ddc5b88d0f184e008c692913d1e0239ec74c911d196a33046598d2b1ad63b5a5d5cbcf16de473c386838b209e0d847ab4be39a8e3d345d98d9f160a333c6d88e6b21e2132414f8d8b13c21d0c6548c7517c63f7c2b78bab239e2f3c6878acf004634948618be89eaf3d5c5d5c061147a0e2c66f8f7717563d627a6ce7f1a8e367c5828ccf1b622c0c73590f11b4e0184264829f173e362c3588743195231d45a291cd03ce0c448bf8f4d1cd643c403084c9053e32a42e284e3121a359c6c38e3117c63f7c8e78cc1192e15bc5e78e9f1a1e324c6928be907962efa7a6ce8b196a2dfc3608047067a27bc6b38d871a6638c45f18fdf239e39cc6608c970ade2f3c60c8e9f1a1e3c046498d250dba2efc5f44b059a8e32a463a8e6b160a334c63e8b951e9a351c5828cd3172a31f439f8cab1b1627843a18ca91ab231d473590f1168a39fc5f583fd239a2f148aa8bcf239e002c3868d6719ba413c3088fdf1976440406d8beb07fa34c45bb8b711d7634bc6bf85db1cba32cc2508e23118234aa880c2050bc235f48808d2514e642b46dd8c0f153e42948768d5c9e9b2ecc0f38311190639cc38e854d1ace413c3088fde979f2f147358baf1cfe2fac1fe8a5f1b7244041028a73181e3aea8aacc27032a37f2827d0f1168a32a46d38c4f1fa63c4a735c7af195239ac4248da7209e45546238bcf0e3e342c6708f4d19ba3c34815830b0022079c7028ea91fb60b5c5ca8eae9e9b39ac6239155168a31ec654884908ee31d4627871f072e359c670902b1e9a3d4442d83830022172c8358dff1d52405c4d9849f05ae3f9c738808d081e2ec478a83391eb12f3e8aa8c7b195239ac4248c4f179e3d7c8ef8611148205c4789504fa09e349482391ad1696423469e8de71d7608142f08bd91b1611fc6a38e6b08ee3bbc8e68bc5215a2a8c5508a9f1b4e41b433c8ca9109231d473f8cab17ba32a47358c7517b2362c1598477211a3bbc33c88491cfe313c5968e1d21ea31245b4908d0b9642645ec8d8b1cd611dc77786791952212463a8cbb085a24042ed8cdb19522f7c68c8c9704e63be422d8cfa99b7371466d83971ace2d8c691885b0be62d7c6ff4b69a2b61c7c6b38d0b19c2216c18580111bfe3aa441f8b6b16d240b47578ec9053e322c5d04bdd9766079c8ad871f19c2337478680111c0a3aa471790f516d640345ee51ada39a413c6928bc5215a2a8c54f906d195239ac42484771cfe46b48e6904f1a4a2f148568aa31542369c8368679175e32a4735884908ee31d46d991a120920614005870d147a337c6c391131ace2f6c7bb8f7516d62f3c7af88cd03ce404c6fc8ba12316363469a8e7c9b6732a47358da70b9632ac23b8e7f17d60ff46988b291b72360c1028d8b1a8e3aec697847f12fe367c6bf8db319522fac1fe8cb30cce15c45d98e2303ce45fa6d9cdb3195239ac63a8da719562c143e68cd31cce255c5d981e722b61c7c66e8f0d23b647aa6d9cccf1b6246ac8408bb31c46079c09c917ea35b42345ec8b291dde362c6a391cf0566002c6b38f5f03ce404c5d98e1d21e937e65d58ed316c21a447388df8a02732a48d0800b1ace2f3c4668a3d1eee1c345969049205a361c0c28b6f18ea313c5c28c491b1a31945b083351916404c7698ba0a09f35cc8a489e1209e45e46548e6b109231d46d391cd178a46b456787251b66364c8618b9517d209cc41f8dc51ace342c42d918b1bfd364e7358ca9239a2f1456787251b66430c33c8be906ae09cc6e28cdb0e3e0e5c5b18ba11a46364a8d6cca91cd6172c8d68d73229211dc5918849217e4684824800b17d2359c5e78f5f220a325c65d81e722a624042ed845b1df12eae5c28bab22d23b12827d179195239ac4248c751b4e313c8e68c7b168a4554623904f217e2b3c39290c317d209cc6e28cdb0b961c7c1cb8d6719c2127c16b83611e1a40ac7a8885b1d8e41ac6ff8b9513662e947ed8fe71da2103c19c8f149cd732a43d78e6b1a4a45e46b98fb92292036c32390bf18de11dc8d08b2300161c3451e838b1ace340c7868d330b9646b482b8d831a8e35f42f082051d76379c8948b451f62199c1ed90fe9f632ecc0f38be31fbe2fa446683b51d5e2e545d28fb11b4e318c6438fdb20353ec67398e751966238c7a88e7f088242e45f58fe71f623d6445e82451982395c759854514fe157411651299cd634943d791791f7242fc6548477164646840058d670b9646b482b8d831a8e31bc6b9914901b644a40c28f7122da43945d98cbb0cce43fa7b8c7af1cd634948bc8fb9217e369c89481850cf2) (ReplayFast.packedGroup 6 0x2962529ca8d14a535d60a88d751f5f32a46bb8d1d20e20ff46988f7f1c1d35d68598ca902a235dc68e907107fa34c469b85e11afa34947de8ae51a8e345c6118ad31ae637bc41085191aea36147d78a6322aa375c6db914f1532109c4cc8ded225a3c74870854d1ab937b63d78df4a29f32a485981511aee34746f788211846351c6ba8d851f5e298c5698dd720e20ff46988d370bc235f4692914f1f32400c5d387af1be935d665481511aee347483883fd1a6234dc2f08d7d1a4a308c5698d731f46445c1688253208a29647704faf82a234746118def10423e8c7d78a591aea42cc6548ded1f5e400c83d8f991faa29640a88d771ae62b948788d1d20e20ff46988d370bc235f46928d471a2e3dac1fb8df118aa2c446428b930a4a44fc85089db1aba34bc38e859710763f1c6508cab1c9137c67d78a5902a243c46118ad3156e34746f78821029630bc7fe90c3153e40c479a8b171be135d6770917b0f5e37d2801cb4f169a400a89fcc23156e37bc410814b185e26645f890b520623cd27d7cca902a235dc8788d1d20e20ff46988d370bc235f46928c2315a637bc4108cd7175e35bc8a78a851a9a2d3c5a68ebd1f5e42cc0a88d771ae62b948788d471a2e347483883fd1a62052c7928c550a4a32145c9913f1c6629e46508429195635d27d7cffd153e2a1c6f788212186308c55b81511a3a052c61790311e6a2c5c6f8514fa16632a40a88d771a3a41c41fe8d311a6e17846be8d251f7a2b946a38d1718462b4c6b98def104241146758e1311ba432c81f8ff50e3a31546aec3112331294e8228a589bdb42cc0a88d771ae637b46a38a531b0a32a40a88d771a3a41c41fe8d311bde017c4ed8d2f1aba3e9439f88290f5e35fc8a78fae94a729545298c2315a6054468e8fa3222e0b441298ee0a1d3351c8744a63973e35e46b9514fa29e37d26f6ca5514a6308c55b8def1042054468e8fa3029630bc6f68def1042308c56988dd1fea298c0a8890f1502304455382d11c2614c42cb8cab15ed37b67708bf714ea3cb45318dfd1bda37c477e9031162e3cd257bcf6b07ee3e8c029890f1e72052c72c8e4915ee200c0f08ea1157645da531ca6314aa29446118ad3156e05444878a811a3a2d9c7b583f71f46014c6f7814b185e29841c78b09204e14c42cb91af07962a94542899919563bec79f8f3b15f2056c8008bbe9df7397475081a51df60bcc58f8ef516263bf2552ca5514a62a9460d8f52954b37b48d789651c160f2c0a8890f029637bc7d18f6b1a3a3cec8bb882100a60fdc7a48e13154a2efc58e8d910046165c57c81a51d4232ac72e4b09a2ee34746178f2d1e6a1c445888b091f912a0668e8023161306546c84b07960e46ac6bb9070a2332c1c5849118a0bb2ecc82e9070a06f42cc5c08d171a2a33446a34eb588da2e845ca8eae993f382c67d4df1959e327c6f8518995224622752ca6f1d4942a658390a89f9721944468fcaa1172c1c845503b959e40ea8f3ca7917e2479a8adcc7522b536666cc8eb4a24b2a548924c03980640da80ecc03203940ce5409032a05b2d0481650bd968242f2653cb35194d3f665708fd89a8f351c2f8515f9afa457a879cacf21e5474662891d0a33332148cc4b5196a23c626e5cad11b9537b660d8dec9d9b2b34766514f94e6453a8e9ca7323a542565819094a3b314c48ec51c598522bca861cacf21852f9e2318be6a24329bc8904d4394f2350a81fd03f238a29627eace0f1fa93e667078f989f673adc7d98fb696ff32a41888c7909922d145a68b4f173e216c15e88eb0d82171438e8e411d162dfc62491b7190e3a24739833506a2347c7488b8d18fe3d6c100512da25a335a5ddcb3f16822eea5e4cd63179217c2878c519199635ca735ccc7237a35f469f4cc7950a35f469f8cc6a16742cc654cca91cd643c45e290fb157a338c69290bf22f22dbc63791cf00161c346b38f7d1fc6184482789db02e22a827f1ce6b21e22f1487d8d2519c642fc8e7800b1efa359c6548c6f1fc63d92550cc431fc12f165e28d2515422c8c73590f11b4e35648bc91e9217e473c51e8f7700163e247108d870e1a06145b78b8301b632a463a8b451cfe313c5968b8516e632ec0f38df7173e2e548c5904f085a393430883611c122d8418090432022447470d8c8b1a4137de6548b7303ce32ec5e28d2515422c8c73590f11b4e35648bc91e9217e473c51e8f771bee1c347868cdd071606145c180db168a3f745d0829f1eae369c5508e6b21e22f146928d5922f247a485f91cf00163e244de8e4c9eaf3d647ab8ca918ea39fc5c28b7716e22d742b79043223a31246958e9702ee31648334b73954239ac8788da7178a34946ac917923d242fc8e7800b1f1238846818d670e1a32a463a8b7316ea3f7c72688cd0ade3abc7038b95137a2e82550ce6b21e22f146928d5922f247a485f91cf0016359c5508ca8978b35645c18e6b21e22d146548bc51f7a464c8568eb7211a2f6487e8e3d1956002c6b391cd1dde2a862be8e34a39b4734550874314ce39fa5c1cd731cd62e0c6c5914917ca34948c94d59995231d46b98e6b1cfe369c6ac8b051b06449c77790fd04de29cc5d181e7062232dc8bf8743140e43d428c91491e4a42046928ccb14d2320c7a64ba39b4e39ac5828d83224e43f473f8a7319523564777826f21e2))) (q (q (ReplayFast.packedGroup 6 0x44448045159940e1b5c5678c2f1a3a3ff47fd8c0922b13f56654831d176e138453891bd07fa34c469b85e11afa34947de8eb71f5e3b0c74e859d1b3137b68598d771a8e35cc88888291b09453e65491bd07fa34c469b85e11afa34947de8eb71bea3d845b38a59969e37ac52b4eed85a2447a556d1bd07fa34c466a86af1f5933ce1848dcc99ab32a466a8cf31f4a2ab26c7cca9216646f41fe8d311aee363c7d68f9919ae3eec5a48b471e1e1c7c69b85e11afa349454c8bcd14ae2b3c7de8eb71a8e35cc28c915f195620a43578d851bd61f548bd8daf22293c165a48b471eb5426e6548b4f169a3d6a801c75f0faa35b28decd771a3a41c2663cd3f1f76335c6638f99237940fe7de8f1d1e3640fc801909aa22f2f44675cf1d1f312c2e5438a8d179934566548d39169e2d3461f4d399952380c8638e6b20e234e42f04cd199a22b9468a4ead995234da7b0d12d1be92d9e5a68b471a4f349c8964eb9995235bc5d7907aa1d343a48594b0f961e366c6b94cc79a7e331c7dd8b4f169a335c5564def99521c7c1cb8f131b462ccc5dd8f0e979b41147cc8bcd1a9a35d65a78b4d155942de82290031f3242da830cca9216605446bb8d7320c22c3c6cd8d1d20e20ff46988d370bc235f46928fbd1aea351c6f788210a32243c8aa8db71d722d9c6c28f611d5a384c58c8b0b0932440c1668ceb0f5e37d2585d0b3195205446bb8d750a3235cc8308def104245546db8d1d20e20ff46988d370bc235f47b08ead1c262c6475c8ac31a8e243c5b38d85161e366c6418acf1bae2c2c65490b31ec205446bb8d7320c22c3c6cd8eb9172a351c4878d1d16ce361428c8def104245546db8c8320e20ff46988d370bc21c742a68d67205e0b348af91bc961739cc1888a9e9ec342cc65481510a3235dc6b990611bde20848aa8db71d722b0c5878d9b172a351c4878d1d16ce3614641810d159e41c41fe8d311a6e17846be8d251f7a35d47b08a99161632a485981510a3235dc6b990611bde20848aa8db71d722b0c6a3890f1a3a2d9c6c28b0f1b36320c83883fd1a6234dc2f08d7d1a4a3ef46ba8999084e2c645fc91171e3a1ebc6fa4b0b9bae2c2c60b8c0b1e0a29c47748cb5201a153473983111e3a400c8504f05995205445618d771a3a41c41fe8d311a6e17846be8d2517f2445c886cd251f7a3c743d78df49d73054428c8d7320c237bc41091551b6e04345678dfd1ff6305c6128eb9195242cc5679061021a37bc4108ffb1bfa309460b81511aee35cc5878d9b0a3245546db8c831a3a41c41fe8d311a6e17846be8d47150a0b446c28ac3153e440c18882cd1ce646f438e8d6722bd3ae65618ca9216605446bb8d7320c22c3c6cd8d471d5a094c6c284271906347483883fd1a6234dc2f08d7d1a4a3ef46ba8bf9169e2d3488b8f1d1d72295a88bcca9169a2d3c1888e73187e1c725fcca99198e44b48508df506222fe48ad4e379952432a881cca9190635dc68e907107fa34c469b85e11afa2b0c54f91eb0622440a830cca9216605446bb8d1d20e20ff46988d370bc235f46ba8d471ae637bc410890f1af236448308e37222e2c548618ac3221a42cc0a88ac31aee351c0618f051b094436756911f05a2126454f8d85062242b46fa910d1f3246f2886cd7d1a3234fc67d915b022a359c38e8dc2a15b32a46be8d2519ae42b47dd8d1919f604546e190cb0e39445e65490b3222e3ab40a88d771a3a41c41fe8d311a6e17846be90611c6e35cc6bc8d47221a0b446c28a9f06220a7c7ff8ae51a2d443665481511aee347488b8ead20c241c41fe8d311a6e17846be8d251f7a40fc85981511aee351c4878d1d1bde208488f8b671b0a38dc6b98d7906220a7c7ff8ae51a2d2a7e6928fbd1e3a3e645e84fff97263ffa781cd251f7a40fa88bd0b31c6e2b3c83081511aee34744878d911ae635e46ba8d471bde20847d19117216605446bb8d471e0632a485981511aee35cc6a382531b0a35e471b8427153e35d48308d1d20e20ff46988d370bc235f458c890f1b2234947de8eb702963ca479e8525172645bc5c98525190a16a447b8f0b1f8634cc6508e7321161cb4269910d19013c0e5728d16a22f42d45618f051b0a444488b8c0d18163c0c5638eec958742cc6bb8d470a4a2b9468b4f05995242cc0a88d771a3a41c41fe8d311a6e17846be8b191a8e3c1485981511aee351c5c98ae51a2d3c165728d1722c61c74681829f1d5d2b1678e8df4a2c732a46428d771a3a41c41fe8d311a6e17846ae8e751e360454708ce111f7544366548525221a388c75d91630d5e377a71bcacf02a234744878d911ae637bc41085191ed6052c6178c551b6e430c6138c331c6e40cc7fa8aa91d5a2a7c5518f35158a3c12756cca902a235dc68e907107fa34c469b85e11afa34947d7890f14a63d22557d0031f32428a7ffc525233234147574b1998f231dc770cf1b1a7e3eea830cca902a235dc68e890f1b223ebc83883fd1a623e8c3098def10423d8461290611dc2304c5888b191ffa3ffc55f8ee91a6e17846be8d2514a63d245578eac9dc3054468e890f1b223b845f88c251bde20840a5890f185e42d48c39033162a3cd45618eec9dc332a40a88faf1aee347483883fd1a6237bc4108fa31c263b82830cca902a23ebc6bb8d1d20e20ff46988fa3118a2664770cee120c2) (ReplayFast.packedGroup 6 0x38467088f1aa0fb41846118ff89b1f32a48de83fd1a62363c83e8b8f195242cc79e8d771a8e35246c285191ae644b46658de320fa3df46f691bd07fa34c469b85e11afa41dc6bb8d73225a366c28791bd07fa34c466a8fad18de2e5c5a290e8a0ef331c61490771f46244c5618db7186633ca5c7d05514b63464851cd7521453cf66548d73225a46f41fe8d3119aa3eb46cd8d370bc235f479e8cc718de2e3a79ecca9216635dc6a38d491b0a14646b9912d1996366c6f1907d1efa37b48de83fd1a6233547d68ebb1a6e17846be8d25161630a483b890f02963e8c79e89131cf230ec3098f2918522adc6188bf5102a04047318f351fb2409c51d8e9a9cf3388c73c90b3195246f41fe8d3119aa3eb45cd8c511b8242cc6548d77237a0ff46988d370bc235f46928b0b20fa3df46f68de320ee3e8c489814b1e52243c79e8c29156e351c6a48d850a3235cc8968ccb186233547d68ebb16722e6c8718e2317ea30ec40a81012116398c79a8ca11fb2409c7e381a5190a39846db4b399aee43a26e0c00b1aee34dc2f0907d1efa37b46f190771f46244c4878dc11672351c6a48d850a3235cc8968ccb16de01e464691151f82426c7ae8fd5166634646ea8ec918e6319c6db8cfb142a3cea73ccd1718722e3c6398db719e7285404a8e989a9346f41fe8d3119aa20a47d6512d995242cc6f1907d1efa37b48de83fd1a6233547d68d771a6e17846be8d4714c644b46638dc120ee3e8c4898d49195242cc6bb91bd07fa34c469b85e11afa41f47be8ded1bc644b466390771f46244c5318d471ae614646398db719e632a48de83fd1a6233547d68f7d1a6e17846be912d198e0c846e04cf39b0a02544ab8cf29a93352473c83211b0935268de83fd1a6233547d68b9f1a92385a73ccd730a322b0c6db895715ff025457f507798522b347fc4ec998a22dbc6988fad167a2d047648e950a3637425b2cc5116c93706654907d1bda363c8de83fd1a6233547d68d370bc235f46928b0b1f7a3adc7d78d1d229e370454d8bcd20ee39e46cc512d995246f41fe8d3119aa3eb45ce907d1efa37b45b78d8f1aee34dc2f08d7d1a4a34746278c6f225a43a464490bd1aee0dac87450bd9fbe2f547f08611217a2cbc59c8f7b19522d348708ebd137e3e5c62150bd9d2a3b1c7e290bd00f23f44764512d995231bc62791bd07fa34c466a8fad173a41f47be8ded16de363c69b85e11afa349468e871f1ace4384005912d1bc22ce4789851b1fd9378e8de83fd1a6233547d68d731bc632a465d91bd07fa34c469b85e11afa3e1c6638c6f171d378e6cd8ca9237a0ff46988cd51f5a32ec69b85e11afa378c6a28cc6971f2e5c6d54f87997635cc28c8b971b5631cc1018db69ef744b46f04d4598de2e745cf8d49234e3fb26f1d1bd07fa34c42cb814d1a5d35266bb8d731b36002c6a48c8921d1469e3ee83b5234e3aba837cb9b190a41ba6ffcd77143643a26a4cb9716de35dc6818eaf0dda43a474a80931f8d36ae14f90cd1b563aba5b2c70d19ee2dae59e8b411e292d166288b6f053e3fb4005870d19ee340c59e8b411d5e2e2c78a4f3b9e76308468e803508b639ec6038c331ae236427bece29195235dc6da8c7116de41f48de83fd1a62002c3868a3d0716359c6818f7d17b62d145978b6b16ca35247aa8b3d167e2d0478a8dff1d12203c6f190e917163f7c4668eae968b002c3868c7116de46f41fe8d3119aa3eb45a28b3d168235147bd8c5117363c545c78f869ef735dc8744f879f0e3dec1098635194d35168598cd5237a0ff46988b45167a2d046bb907d1f5a351c6a2870d1e1a31c45b78c5123a23c5464483072009351668b8d7715ce43a25a2cca9001635dc5b791bd07fa34c466a8fad187e2ccc74a90e89b6b32a4870870d1b5941f66548d8f237a0ff46988f992196296c0059135195241f48de83fd1a6234dc2f08d7d1b6a331c5a28fd51a32363c7cc8a5b19aa3eb475d8d251f7a3ebc6a28f1ca0fb42cc65491bd07fa34c469b85e11afa36d46638d8f1f32296c5a28fd51a322d245a38f790022432c005885b0c36349454c8bcd19aa3eb459d8ebb16163ef475b8faf1a3a34bc83e8ca916922d1c6ea86932196002c89a8c40a0fb41f46e08f1d0dc63aa48e58da1223635fc6478d9919f6243c48f8a2b035e3d1a83ecb4518e2311c6d0907c9b6b32a48de83fd1a62363c7cc8a5b2196002c6378db49b1f46f41fe8d3119aa3eb46c7814d1a5d3da66548aad159e46f41fe8d311a6e17846be8d251ed23db4722911f14e22f3288acb9b191a3efa6f6cca9237a0ff46988d370bc235f46928fbd21423c746ba4f0599523c127eacfbb2146335c7cc4aad995246f41fe8d311a6e17846be8d250932109c5e64f5b9952426c8de83fd1a6234dc2f08d7d1a4a37d47b08b6716923d6a6c7cca9159e46f41fe8d3119aa3eb475d8d370bc235f46928d8f155a453c7ea8bcd093237b418e8bb7222a0b9c1ac8d7ea2b30dac8744ded893237b488f4fd5995246f41fe8d311a6e17846be8d251616363c556914f159e29c42138fd522b23cac5038cab1c9d456665490b31aee46f41fe8d311a6e17846c78aad229e109c6be8d2516162b3c7ea8a7119aa3eb47de8eb71a8e35cc7d78d990b3a3a748ac911110523612795cbf7084e29c46b98f2b22ee3b0c7979159162a)) (q (ReplayFast.packedGroup 6 0x34ba798c8dd150a46f41fe8d311a6e17846be8d251f7a3adc7d78eb91b320bec79888211f3e051479c8c27212a2b3c61783db1b2239ec2178af515f6116c0f0903115723cd453e85cd0c763a9a798c9db1a5d3bfe77385191aee35cc6db8d471b0a42547d78d1d1e663bfc5878f309dff35cc6c78d1d14c63cdc31590849eb741846e94eb19e4e3ca46c4851d1fb23ac2798d1bd07fa34c44ed8d2f1d712a8e8de83fd1a6233544ed8d2e9dcf14646b98db7184e42545678d8f1f5e347477391551ffa237479b8f33160630cc5518f3099d746f41fe8d311a6e17846be8d251f7a33aa6ffcdff18ee3c0c38e80071ace456c7ad4c03a37a0ff46b98d8f0a3230646438c831c46332c2318f309e070c446bb8e73190a43a2708d1bd07fa34c469b85e118f231b47085095a37a0ff46988d370bc235f4692909509c23c0c70990b69e0746f41fe8d311a6e17846be8d25212a3c0c46e90b69e073c0c6bb8d4718063bfc6c284e1159e3b9c74490e89e0742548de83fd1a6234dc2f08d7d1e052ab61888aad153646f41fe8d311a6e17846be8d251ae61ebc6fa8f61215a366c1669102955b46f41fe8d311a6e17846be8d25208a1ebc6fa4effa37a0ff46988d370bc235f4692909514a613845678d731b1e3ebc68e91111dda3ff47fd8a97181a043477f4c03a12a13846bb91bd07fa34c469b85e11afa34946a38d73180642545568d77237a0ff46988d370bc235f42d384e1159e32e402588dd1dce2a7c74490e8980736148888eed17993b9e6b985191b6e3154898509589c235dc8de83fd1a6234dc2f08d7d1a8e35cc84a8c552222361477390b51332109c8748c031aba4432773cd771ae6425462a8d472222361456791bd07fa34c469b85e11afa3b9c6b9909518aa35448888cc30bf2138456790611b1e308c5648d771ae6351c8888d85084e377c8a74ac99bae3fcc3b58b030c563fdc55b8d8f14f22a1c5678c2f237a0ff46988d370bc235f46928fbd1d6e3ebc0d189e31b322b245fb8ee89dcf3b9c4cc842716322fe46cd90e9237a0ff46988d370bc235f458c8ac31806458a773cd771ae631546a391111b0a3b9c612907c9dcf35dc6b98c551aa2351c8888d851986363c54c85f90f06138461791bd07fa34c469b85e11afa375c6bc876b160618ac5888cc718ee3b9c5f88ded06220a7c7ff90e89dcf35dc6c78a791586351c7738eeb1dd240cc7d38f671802345c6428b93216646f41fe8d311a6e17846be8d2519660c446de903ea16746946558829194210aa601cc8515861c742a68d0313b620a4601507d9aee46f41fe8d311a6e17846be8d25207e43a4744c311158632148cc871d0a9a276c4148d031805377e8de83fd1a6234dc2f08d7d1a4a3ef475b89db0f5e377c6a48d2ea29f2a648de83fd1a6234dc2f08d7d1a4a1ebc7b0509589c235dc6a38ff91b0a42542138a990f5e453a5fccc83237a0ff46988d370bc235f46928ac317f22d3c5a6910d062239cc61f871ca12b2b3c6b98d8f0a323ff47fd9095021a298c6654ff99b1e34744e38dfb84a637ea6d8cc772191470663990cc980735cc5c98eaf19920a7c5a28d9aa25b2e4c1fe8e231c3232341058e8b0b8a1ce46818cdd1d5e2e347474e4b8a3235cc5878a63199630cc6c78b0307b6285433384410d323cc41a98741225a392a587c3db161e2e5460185b506123ebc6bb91bd07fa34c469b85e11afa34945858fbd1d6e47046cc8db1028a45547be890f1ba6331c63e8d471a2e32246378b65234147065878b9507b6363c8de83fd1a6234dc2f08d7d14ee15148e08ff91d12331a601cd7715ce43a28e0ccd51d7646f41fe84a1238235dc6a386671b0a12848de83fd19aa3aec71188c1003e10bc65983db1a6234dc2f08d7d1a4a407c81090cb213642847ea8c031a32331c6748acd20fa42cc6dc4e899aee298c1ed8e891efa31bc5ca8c7d1b1e351c6838c351a2e32245b291a09b6320ec6d84c35960230d27fccacd18563fe40a58fa31e5a244c6098e989d13330c6b9915518aa364258ec7dd1d5d3df68de83fd1a62415452d8f7c9a0f335475d8d77237a0ff45318d4706a61d041848dcd12ae3614655873f1a0e35fa74cce99163a3982601cc4f172a31d46018ebb19a9300e63e91bd07fa388c70c8c8b11822d146249021204605fc6328b41180601047444f8d96662cbc7c650b39aee351c3338d85094210bc5ca90b3237a0ff470b870d168a388c75d8eb8968b322c460902ea16746f41fe8d311a6e17846be8d2518e240fa654d1bd07fa34c469b85e118e2319c7084c35986a06dc7234d6d986a0e947234e6f9b1e394c73789c70cb235b27a4cfaf1a3a03e40488f489eff32a47bf50899952422252dcca914b5415665490549f4b32a47d2519f9952467a6efcca91bbd438665490e0995b32a45a18caca1b332a486c50cb9952432a7dacfb521653de66548f7899df32a46774d859b0a42ca69bcca91a6d3b2e6548eca9e2f32a478b4f8f99523e3a5c3cca9170d3af66548ebc9a2f345c8594c3f995230fa706cca91c193c3e6548f0ea0ef32a45718add209a33ba6b7cca91add3df668c8d751fa933ae6758dec973b2e748174de3830a3faa896caf91b9940b68168f149a93165c83e4f3d9aee21c48744d9190423e7c0a28d1d184e373474c8c33061236425c7c9871f85) (ReplayFast.packedGroup 6 0x3aec6978e331c4645f44ed8d849c6732246288b9518fa3cf40a689871f8e3f0c7e28e33203e16a40468eaf08ee1bb47e78ec69a3b33a46768d191a3940d67e38fc3001616a481a4f9f9ff23df268ec95714a6363c7d78d1d15fe02542048f9f1e921fb48f38e6f1e66213c73251899aee298c7fc91bd07fa34c469b8d4702961d048c48d8515fe400c65490551b7233b46358c751a223e4c5e950039aee298c3a08d472312361457f8a0702962c3c6e99002995346f41fe8d311a6e17846be8ca918de31c47c98ee0a00746f41fe8d3119aa34bc79e8b951ff246f41fe8d311a6e17846be8d251f7a400c66b8a5b1e3a3eec58e8d3ea007335475d8ff9237a0ff46988d8f20063b9c6755003a0aa34648014ee79e7a335475d8b95237a0ff46988d370bc235f46c78b1d1a7e400e23b80691bea35fc80191d2963b38d46b38d0b00160c2c58e8fec95ff255c57f518999aa298c58791bd07fa34c44ed8d2e955732245b24e539ca62aac7334ff99ff246247738ac31ae63bfc888909520c2294c8de83fd1a6234dc2f08d7d1a4a363c7d78d1d0a323db40518a791eda028c4108f9d23123b9c5618cc31aee35cc77f9111212a3c947918acf20c2351c6c78faf1a3a23741688be71dfe0b4405191891ae6444432c8cab1ca12f9e79b8be72336304c60c8c391a2e2e4c797849105962ac46a78cab1ca632cc6a18ca1234a42bc2a290e71d45350e6aa904c9e5f46246b98eff222232ac7284a799e6629e41298f2f1a86304c5f88bf7233640fc75c90af19963cdc75d8b951906388c09c8e730e3a340c7578cab0c6e46447284ff99ae63bfc888909514a63ebc68e8eed1ff23cca8c4cee7158635cc77f9111212a294c6c78faf1a3a146465a8699109e271c6658f371e662e548f5810d0cb23bb416891890b5215340a28cb31b86330471d8cbd1d5d3b9e6b98eff222242545298d8f1f5e347428c8db71dce3db45fe8f3311ba465c34c8f370cb23c228cbceff1ae6444428c8db714a63b9c46e8f6d212a465c32c8f098b6a0c2478451979ae6363c68e8a63232e3cda5fecd731dfe44445298ee71eda14646db9095237a0ff46988d370bc235f46928d8f1a3a2a6453c89c704a6350c7978c1317fa2fc48cd903f1d72332c79b8ebb18fa2e545878f5b1c4634bc6638c8b11f63cf44f88c4f18ea3f8438f8d6721c23c5442d8b41203a3a1c788884102c62cbc6f74eff94a635cc77f8d771a8e36146c78fd514f22a1484a8acf237a0ff46988d731a3a14645618a9b20fa2fdc7d28c2522ba2664797862b1b7e332c79b854d1906375c739831d18ee46345e98ce91ad235ba7d2cfd520fa2fdc5618d771a8e36146c78a79212a3e9483e90951aee351c6c28fd5153641848de83fd1a6234dc2f08d7d21522c647058e10a1533aec8548bf71586363c53c8a99237a0ff46988d370bc235f46928e73000e15346df8f2f084e1ebc84d8f609f4b35bc7d28ced18f23c0c3d7854d1bea36fc2138f2e9dff315477f4dbf9ae6363c28c8cb50c5647ac665507da12a35dc6a38d851faa2a6c8308eb9215e3aec83e8ac31b1e29e48de83fd1ae614644cc8bf11a863cbc711862b190e332c7398b95168a153254dd1bd07fa34c469b85e11afa34946c783110e5a3ae481f8ebb1332350c7114fd59aee351c6c2909514a635cc7d78d1d1e663f5462a8a9b1f5e294c84a8d1d1e6623746c78a73024e36fc83e4fd59f5e294c84a8d1d1e6623746bb8d471b0a2b3c6c78eff1faa29dc6a484991ff60c745db8cab21d535266a491bd07fa34c43d78df51f4a276c6974a9b953646f41fe8d311a6e17846be8d25210a46f41fe8d311a6e17846be8d251f7a3adc5a48b4714ae1ebc6f550858f5e3d82854cf271e5246f41fe8d731b1e14646438c831c46332c0068bfb215135267ea8faf14a6425468e8f33159e363c6a49085155a363c18e918d1bfd2ab66c78faf14a6425468e8f33210a2b0c8de83fd1a6234dc2f08d7d2186384c7088aad153d37fe8de83fd1a6234dc2f08d7d198e37fc6754fd59f5e294c84a8d1d1e6646f41fe8d311a6e17846be8d251f7a3adc75c8d991d76276c6978fd514c62e546418aa305f62a6c8de83fd1a6234dc2f08d7d1a4a32ac39f87af1afe3d8448f8f6907a646ca7ead061215e3ae475d8a9b1faa2b0c84a8f29237a0ff46988d370bc235f46928d731b1e14646658b031806470c739871d19561ebc6b390cb1ec2457c539917b1b5e43aa842c8dd159e29cc137849921d636bc7fd51c39d723aec8de83fd1a6234dc2f08d7d1a4a363c65983110e5a40fc7118bf5238542be7d78a53237a0ff46988d370bc235f46928fbd1d6e366463c8c77207e42bc6634aa3a1960b3480f4a53a37a0ff46988d370bc235f46928a8714a53bfe28c8d771ae636dc6a38d85212a363c68e8eff16063cdc5878aa29dff3b9c4108f9f063a2edc7b685191aee35cc6db8d471b0a425456791bd07fa34c469b85e11afa34947de8d8f1a3a3bfc54d9085161e35dc6a38d85237a0ff46988eb913b634ba842ca631e6e42145598c33196a3cc479c83db231a425c61a8d911a2e32cc3d78f61158a35cc28c8b0f14c6332c1ed8b151c96007c84e4e4b8a3235dc6b98b0f14c6332c6c784631a8e15147258d85188e35e48de829f225a3aec66a4f3999aa46f41fe8d3113b6)))) (q (q (q (ReplayFast.packedGroup 6 0x219c7a78f8d195a2cf459f8b4118ca319c7f88e831d020f9465150a18016407c6f18cb5092a374c70b8c7118de380c73590a10bc22fd46895065a2322f241058e3721bf2a445458cc31ae6437c25082d91c1a41948394b4396de2d9470b4d13a37a0acc7068e1d19dd33de5b78c5119ee30fc7c68b33165e344a535cf8519a22e646448b9f16de3144574849514c64094811870d0cd6219c7a78f8d195a2cf459f8b4118ca319c7f88e8106b2328a7aacd3107fa33446289039191a3d5481c8d3114d60ff27aad11917322304810901f204a408c6b58d8716de378c6578c5d1d1a2d0c7aa4f8d96de378c7aacf8d1ea932be6c38e1699cb34c41fe9039161a44646728b0d2232082c66891bd02a232bc71b8c3109420b647068f1b0bc23eec6be8b931ba634fc1b58e40986333448de8b0d2232082c6198c3119620e641598c2b21a63bdc5fa8e631f462a0c7ec81bb156e366c1ed8e1d1cc2330414f850f1da23b5486590e1105244ac7354ef7961a44646688cc31ded33966a58a6b8416143c53580f519ca3faa535ccd110520a7c5c98c8d16de31443d78a6b00161c346818c4519ba3abc7898b8d16663a447874a6b8a1e3faa748cb43167a3a42720cc6f1b5538de714800b0e1a337c786890d1c6e390453550d399a22c3488c8cc3185a3bda615ccd1237a2e4c586911918660e6458a846315de305c6168c2b105236ac78d8cef06d6434c7dd50399a620ff46b991bd073232cc1a68857094a09742828d4b21be33448388bb3186e40e46188b0d22322e4c6638ed3162a2bbc60b829f0a1e36ac8668cbb071637346608f589da7215c659834d1dee215c659834d1ae6437c8388bb3186e14142528cb1237a0e641598c2d17ea398c5418fd903763e8c55b8d9b07b63984660829f0a1e3b4c6c38fea998f46f41cc8d7321be41c45d98c371b1e2e4c66391bd073205441018c2b1cc22bec64c4cc794be331c1b58b95162a36b485f8d25185a40fa6d6cdad17ea3d0c6508aaf06d62e4c61b839907b63984660829f1d5e16a410b8fc31eb2317c8d34aaf9c1a36e45d78ce91a322aba6d6d0bf1a4a40fa5cacc37237a0e645778c17184230b48d38f1b053e3eec7578d19042e33ec0538f58998f42fc52f8cc6a073352c69883fd196635cc86f90711766367c6b18bc921ba333c61b8cb3237a0e647b98cbb06d63a646168c2b1c0640fa77bcd7321be41c45d98fa3237a054481f8dd31c052ade1cc8ab704063bdc730845b2071366e70685e11afa331a7d1cb9306d631bc6d54d8f984e008c5774f7397323224414867720463dcc6408fc4958740fc5b28d2517d239a485f4d778d5e37d286fcbe117ea437a531cc89092a40ba68ecb99040240847df84951a3944ae67785e0a23335cc88c9071179244ac6cf4cd199a243a27bec6f319a243a27c9cd7d1ff2054468c8d3f1f2633ea85acff913c242d28a3cc1b03de451a7fccff91efa298c6398e1714c631cc6bb8b6f1586363c005870d147a340c7868d331f46366c5ca8c8323d63abc2f6867721d21bb43ee8c511f8a36b479e4d9b94c631cc51e8d330016340c6bb8ac31ae6366c5d48e75190a43a279ec0751c5d2ea66bb8a6315862ea48748ccb97263aba7d1cd7714c62b0c7398c8521d1445603c911499ab398457c8e5a94c714646bb8d731b6e298c7fc91bd07fa34c469b85e11afa3df466a8d731b3631bc7d18b9306d636aa7d1cd7721d1335666390e9040630ac7fc8f7d16de33548de83fd1a622e4c6e98fa31226332c79e8b8b1a5e3dac6758c7116ca44d2665cb931ff23df466a8ebb0a3235cc5318ccb1866366c8de83fd1a6234dc2f0829f1b563abc62f8c7118ce16a46758bd71f86346467d845b1cc20b642178e23130e34ba7b5cdd31ed60fdc1018a53237a0ff46988d370bc235f46928fbd1d6e363c7d791a9085e366441d9142a19331bc8668cd92191298e7fc91bd07fa34c469b85e11afa31f45318b95161e462465d820319aa34bc75c8c891efa331c6378b651fda1f741da8eaf19ce442a75ccd7721d146267fc8f7d14c62c3c8de83fd1a62462479e8d2f1d7146266bb8d471b1e46245808d1719122e546aa8d391d5e1bb43ee8ced211238cc10090211f7e276c68e4e339aee351c5ca8d391d5e1f746c78d5523122c0468b8c8914c62c3c8de83fd1a62422402390211c5e38cc6978cd49a3b23046404ced9912314463e8dad205e1c347f54dad96b63c4c3868feaa113361c7f54d399aee351c6c791891602345c6448a63161e2e548de83fd1a620c2c2d48d87205e3f0c6508d391c662d140468d2f1b0a42246b78dad19da34743a08afe9a7335dc6a38d8f23122c0468b8c89172a16a48178cb51e1a0c2c6c38d55237a0ff466a8ebb1c4634e465c8f051c5d34e66c282cd1bc630dc6bb91bd07fa34c469b85e11afa34948d08e291a7242846e98bf51d62052a8c4cd7714c62c3c8de83fd1a623ae475d8d2f2312388c71990e8a31346246bb8d471b1e30dc7238d7714c62c3c8de83fd1a6235b475c8d2f1e7a3ebc5298d370bc235f46928fbd1d6e36647cf91891e4e3ca45ca8d471b1e32242da830907a2276c6c28957119e13446e6840912263d2c7d1803f1ba63f646638e2d18de328481a4e479a2e28fc7234d6d9aee46247948a63161e46f41fe8d311a8e363c6b68d1719aa) (ReplayFast.packedGroup 6 0x2b864ab8dcca06b2e4c81a4add9f7a45962f08d7d1a4930162928cd09d2b14945cb8eaf0a4a32146288b970dda0a7c88c8c7d1d2939de548907120d23bb2810c007040232142928b9320423efa590c1392332334283bccef0a8a41da5c7cc8d171d3aee4388cd0a3ab0dac6684e53804e334286ad05d1ae6008c6694a6384fe3f7a779cdb914be41546778e0d19f601e422d8ed91a9541ee85f90c317d13d167a2907aa14342847794c99a14232628a3ca63228d3fe686a8ff899ab33547fc4d159a2a394a554ca63155143ae8ea90eaa263298c8984dbba3aa36ea8b8d1711ff1460e8ea9182a187298c8614c9fa142327a70cce191d7537a68508de8a2ab298c8aa4eed94c63bb289ed13d1ff130f661e8ff896572cac7fc4a7b94c629ea60fcff90a82307c11b86b11642301473b51c7a04a471a887d0a1221d40ee531903a9d9b428476651e5a14247928bdca6322f52bb68ea8aeca12f475484b5121a2423fe28e9d1d523a543ce8798ff8a36740948d951d9a14247628b3d1671ff144ce5319132a35746ac7fc5185a30a3fe2832d06522c9461e5319186a28345047fc4e0ba142382a848d0911ff13b967728ff89c47388c75d4cf799ee2b745708cb30272414a6feca631bf9375e5318dd69f5b3eb483d4e159c2a41ea77ccef91ff1374e8508dd29ae33e146b84d7f9afe3aea697cd2f20f541d668a9074a0ef2d0c83b4f019e023fe26e5d1d51b9533d68ea8cf495e742845794e1d9c3a2bba5e0ca631781367667b8d9c9a1342846844bbf9f0a2efa6b2cd151ac93ff65318ffc9ff7298c7fd4ff594c63fd2826cb43209929ae5a184fe9b9b38746e64e679a2a399a716ccf71c59398670e8e609cbb29ac72e4e5b94d6396a72cca6b1cb1395e5358e569c9f47547274bfb968610aa724ca6b1c9139168ea8e449c5733dc69b8e0d1a9638ac5fd838f17922c546ce512595e2449273ec85b0e3a39f46318b909abf002c6af8aaa99873fe46618d7319a6008c89b4bf394c6309c5678aa9198634dc2f08d7d1a4a29bc8cf8bf294df3fe489b90b697e72f248388b9f1ae536165c98f169d9f0a7c7674d8999ee30346058d889db3387461b84a107b63982686cd0d1ff13aee75d907a9a8f3b646a350ef94c643ba7f9ca631fe63fec61390dd1b0a0d942bc905a992b19848328ff915a232545f98a6f17fe30b47528e6d05b2402c56d507ba0f635bc5d750dd9766351a863cbb520ba129c5838a5f21ba431a578ca8b1522411272ace1d0cce0f6c6e64f079ff238742da83091a6e2ee42c587cd1e0e255472a8af10bb6373470688cf130e352a6c7ce1d1866363a5c6ca6309fa2e327a2cff91e8a3eb272ad0251772240472a4ca396563fe276ccff11b3d29d64148f8297ef2e4c7fc8bf714ea286c6428eaf0b523f0c6508ed89fe3334c6674b3f801606147f650c79ac635f469290c69e1f2d245a38f0e995b1fd45e34f8d990639ca657cb3d189a2d247874f4f990639d270ec3991ff134564bf8ff899ef0acc7fc50258f6a3fe25a1c47f1ff129ae06d8ff894c727847fc4f858d623fe2850c1511ff1419611b8ff8a3ab1d0c7fc4fcb98e6385a779cc2315a62bca64cc7030b2e326274ecd6722152b6e56d8ad10e86393c74e8ee50ff63bcc7e591d4a28f2b5c8a350d597f629bc86a4f9398e2385a598d0d7119a3aba80ccb3b20313aa64ab8cce99ab0f6c1cc80db12f230dc2508cd4987f30fc59e8e7c987f372461f8b2f965e2cc47544e9999f6415421390b49abf2e647c750df9a8e36125cec343173935ce7fc89e11b3e2ecc8aa8cce99a72e7c6694d7b9af635ca82dd05b1ae536de6db8d7297c32f846b95171812245c2747cc671cd12e366138ad71ff944de3158c33226d37ee7fc89e120d237ea5accc4f1d8d38a603c8fc295532aa47fe51bb98f204e47394aa995523fd2851cddb14ad335e2118b9c9f773eec66b8f99214545ae134916aa20f2e245b24dbb94e609bc6dd4e959d2a024c12a91069d2b3b1c74a8fc50cc6407a709cff913c2384a7fbcff902a22b347fb519d9a323fe40a88d7d233946f663681151ce947167fc8151159a4712810d1990d3a04e46404e37969e2d3461f4b3396662cbc7894f838e3a3e0c681854d19a232145c985251d5e3f1c14f89db22322d1464050399a620ff481c8e3720ba31cc6688c8516de385c51e8d331ce62e245b2505da0ba35ca71bc9db19c93fae2878fea9eab31bc88583b51fd9339669883fd19a240e46728f551c6e2e7c6448b99059a40bc81190210e1a16a46b591a11a620ff466891bd073246ec7f58e291c2e2d6460b8c670fba3abc65d8b8d1d1e352c61b90df1abe333c74c84a105b2383478d85e11f263eea71bcf5519ca40e469883fd22322f241058e3701ea3a2c271850f1b0e3faa71bcd4b1c6e437a7aacce5207234c41fe8f551a9641947aa8d4b1a620ff46689039237a05446448b99214233445cc8c89173e330c5b78c5115d23e0c7c28a6319a22e646448a6b18de2d0a535ccc314d632ec6688b990e7e409465a8cf7237a05446e98b9f186e0e641598b4d1a2a39ac6cf85e1199e383467783091c3a12846058e60a04b3e146688b9919122e7c6288ae9205e4094810870d0cd6219c7a78caf1f1a32b46338b3f1fe2328c7404a639a3a3f1c6c38c81092a298c81290230cd6)) (q (ReplayFast.packedGroup 6 0x3adc6428b4d1d7e342c7f08f1d10920c445958f61176a372c5e64b079a4a3e145838e59176a29547de8eb716562f347bb8ad1212d3c767de91171e3a3c6c5428d751a9939667c2854520ba0f6c33384411cb12c1e82e8f8507b634948208d63160e34947c28fbd1d6e2c2c5448d991b761ebc7b04b07976a199c5838d4706122b82544ca89151e42da72dc83b1cbb39742448e5a9eef1ebc7b04f859f0a3dda802d03b17d132b63968bb498b31ba48de8c6d0db231646564f779a3232946748ce519a231447bb8b9306d6401482e83db186631a41398bd50e3e0e5c6858ce11b462d4468c8f7719a20dac6198bd51a160c2c1cb8da319c21c7c1398c69200a41745c98c5119ca445476c8cd11eee0dac6198bd51a1644541cb8da319c21c7c1398c69200a41745c98c51159e309c53a8c372262388c64e8bbb1caa20a45da4ed9a0aa34c46a58ed9234e2eea76cd05d09420f6c76c8dcd18162f844148eaf20e22ed414f8ea91b3d2d467d68cef1a6236e45678c2716a232348d38bbb1df20c2c5c984a71d5e2ed468e8ece9df344c472a80ad03262ed477c85db0e7e2ee25a8cd3118a232946648d4b19122d4476c86d917772eec66080bf178e326c69d8c530b322ccc7878ec094eb129c4148bb498673464672900519d230cc68c900520ba20a45da866719ca29d41ed8f7719a20dac5c98ca519d2363c4148bb5200a2e7c779903b1ae62fa48388d2522493bce68c8cd119123394802905d14ea3ddc1b58b93194a33a482a8a5f1de633ec7e2845b20463b6432f8d4a9b1f446414f8eaf0b52363c52f8ef319f63f0c22d8c191cc130ce67785e11b7235f467d8d252186435489290709b1f40ec6c78be9179234948924e1d88b63b6253acd19184e308452f8cfaa00b3ddc668836b17263294642900518ee29d4739872d1ee6446414f8eaf0b5220a46644c37986e128470e4f779d9a380c8928fbb20e233947bb8ecd1a7e42fc6198b9f1ae635f42f08cef0b5247ac24a900498673eec8388ecd1a7e35f42f08cef19ca42fc5e48829176a4014834905d184e30ca7bbccd119ca3ddc85f8d7d0bc233bc8ec8e0319ce3dd46728f77217e47647018d7d0bc233bc6688b9f1d2a35cc89290709eeb44948388bc910523a545da905d21aa30ce3338c331c39339e6728f77217e33446be85e119de309c74a905c9eef3eec7668d3ea00b34647dd8cd1172633946748c05200a33446428c05172633945da8c771eee301485f8d7d207617845f48cef17aa339c74a4f779a4a3ddc7ba8cd1176a2e2c6988c05172633947bb909f1a3231dc6688c85180a2e4c5ea8fdf192e23347578bf70b5223dc5e691eb1a6639dc88c8e7514be238c6608cfb1a761fc40e68bbe9eeb427c7ef88cd1d5e0c2c2d488f721b23f0c699883b194239cc6598cab1cad40168028fbb190a32945da85a911ee3f0c7ba8d3319423b3469f90bf1afa2b3c81d85e117d234dc6778c6d237a01e47398e751742352c65987e3161a40347558cb519ee36248778d62a00b3a5467785e11b7235f469f91d998464762877d0ef021a351a84fc71f1a1633848f58b9d86162e727bbca1b190a2e0463b8f77190a329438f8d670e3a427c5c98e73199201d47e14f7797aa3f7c4668b931d5e0c2c2d488f71e0a3c347e18f771a6639cc73a80750fc640145cf8d80a13f342c1858e949717346450d8c071a6e41547d685e1207633ec5ea8d0b06163a52883cb8b220d2bbe75b8fbd15de349485f8a99213e43843868de295df2bbc54c909f15163b945638d3107fa41c4661905d1c6e3c045868b4322322dfc6ee4f019532427c71b871d158e34c41fe8ee5151641c4661905d159e358c5778bc91a8e3c046ee8c79062230147c64b4393324502780cc251332375a563ceb7181b34dc2f08d7d1a4a3ef2772caef1d6e3ef46928d7d0bc220a46774aef95162bbc77283fd20e2358c5da825320d22b3c6064ee59d6e3ef46928d7d0bc234c469b4c0d9ffa3fec6068c0b021a351c0618ee5158e3c02577ceb715de2d0c54c909f1d6e2b7469883fd176a3ef46928d7d0bc233bc8b88db51bb92b7675b8d3715b92bbe85f8d251f792d0e75b8b43217e35f42f08aef1afa17845738d371a6233441fe4aef95de33940a68e0c95df0ff46988d36968734947de4ebf980a2e5c73984290a9a3f0c6684d199a323eea640ce2f23d540663e89018973b3b3c7574f0b95a2425a6b8c0231a8d2db66288b9b16d9301e6688ae719c92d966d890c90e3e3ad6685830b1d692c4600e8eae967f44646af91a71fd933966688b93206e2d3c63791d516de469c6d58fed1abe44625a7cfbb169e380c69f8d7d0bc234dc8208d6315ca334481b8c6717d233945728cd1206e319c7dd8b4f1a7e35f42f08c73167d339682e8ce507b62c42633cb9316de319c734870d16ca357c5d08b8b1b552c46610845b006a37347308b11180e35c46a34b3f99a22e4c6289037194a2dbc6028c85167e36ac88c90a31e1640b47e1902f173a24746404b3f99a232146028b9318a22dbc6778dab1d2a44642d48d0319ae2ccc8168b3f167a3afa851c8670a9a39cc73a87e31b012e765ce8fc299cb34c46528ce4969b2e4c2148fbe969f165c6f44ce5803e199c69d8ce517693d867b08b4f169a428a7b0cf6116922d1c8514f8595ce3342829cc8516c9) (ReplayFast.packedGroup 6 0x40846c38f83176a46647c18cb9204234b45c98c8518f23394602871d0a9a34cc6818fc71d5e3c4c7678c4523d6320406a80751f2146668cc8b210d3a34bc7068e151992352c2f08ebf1afa39a46dc8e77230a349485b4f8399723e0c6ae4cb99a323eec6028ce9160e32e470685e11afa334457390351b722bbc6848d3e997332e44ed8bb499733eec6728c05197231347b98cd1172633b480f8cd1053e446463e86ed172631446728ec71f763dcc6688b93190a31346028ce11a663f148d2876f1ce6305c6368ff7200a34fa763c4771d8d407e757830b203e342c80291a51a7e46746848a5e99db34647dd8c4d19a22b9c6028ce9160e38342f08db91afa2bbc6848d3e99033c346404ec79f9a3b1a80fcc850b5223dc6818f0d171e34cc71791bd203e44627b9cb8119a13136668903598e62dbc6728c05170231446428b93206a36ac88c8c4d1702319a626cebf205a47ac48e8c4c99cb33447dd8ce5176a30145c98f731d5e0a7c46686ed0fba446467691e50e3e435c65e8c1718da401469f8acd15e532f668c8fbb180a2e4c7b98eaf119a0a7c88c91e50e3e435c2a687dd0dda33b46558637197a32146728bb5153233a45838e731cea1f8c5dc8c85180a2e4c7b98eaf053e44648f2854d1ce632cc466871f21ae2c346558ce5176a41d48388d6320d2351c6468b14977336e482a90bf1c1a34c45dc8d251a7e1a7469d8333238e47148394f739e0a0c2a7e5c30b1b0e3f2a8f2d1eb16b63c4a672cce5180a33446428b931f064794269872d1ee6332488c85a922dd47967dd8c85180a2c1c7398c771a7e35f42f089db1c1933966688dd320ba339463d8e0b159a32145c98af31a12479460b8ac299cb0c446688f83233132366688f05204134166828e729fef14c47fb518584a64612802d005217d383e644901e9e2733445c98c51053e1bb488c8c7d1e253e065c9836b0e3e359c6858ce11e1a3c3c5c7830b1d5e3b3c4ed8c891c5e407a8d2d1a518ee32145c98bd51fc23afc0bd8fc2a34b31dc6428b931ce6469438e85fd1f012bbe68c8c7719a232145c99037160e383484f85e117aa33ec75f903b19922ed43968f831ce52bc65788df4950f33a468c4a8d951a34dc2f04a8d951a35f46924a8d951a2a1c85b4fb795de3eda7bfcf7f1c1d2fce5f98fac9ddb34646748db91dda2f045e64e29991a38a2583ccab160e33945a790bf1afa178469b8f85192e358c5818ca51a8e34746c48c971ae232945e48c831a3a358c6a38b03180a3e1486d9071160e33945a790bf1c5a42fc2a6902f196a3bb46fe8dfb1846380c5e64e2da3762c526c4cd4b12f215c42688d891c5a35947338d151506094c59380f11fea3f645608abf0a9629ac5368a96962b2b3c7768a7b1bfa04346118ffb1c06094c8394ca5992e35c45838d7d0bc234dc5818f85227a352c6438b0d223230146728b4f194a23dc69991bd20f52c0e64b8d71180a3e1486d9071160e33945a790bf1afa178469b8d3120d22ed468e8b0d16062c5488c90bb190a329418585a911ee306c7e18d330e5a328403c91bd1b862fec5f48cc111c60f2c01a8a771a762efc2ae90d8994b35c460290db053e3aba60dcb071afa178469b8d4b1ae22c3485d8c85223241c46728b4f217e41a45da8c051a620c2c47b8d331aba46f45f48c1b194a32cc0c78dc311c634ea652cf85160e35f42f08d371a9625e458a8b0d19ca32947158d9d21b22fd464c8e03207d34765da8829194a325c6b88c051792320c85d8d1d18a22ba463e907119a6358c6a390db160e33945a790bf1afa178469b8f8323b2380c8d98c830e5a2d144608e731b861ce4433902318ba31b46c08d6b1d1a09e474551b3999216a439f8eaf17721bb43d785db23663d7485b8a991fad35c66b18b0719ca2d3c85f905d1ae23e1482e8b0719ca2d3c85f8c2723aa374c5678e03155229ba8eacd6320ba2c1c6728b4f217e309c6fe8d469ae306546b84c97960e33945a790bf208242847014ce599a232ac5738ce5192e41748ea8b071afa178469b8f85217e309c66a8d4b15be0f6c33384a71cba2be46e64adf976a2e7441481950046351c6b18adf15162a445498a9515c641dc7d98d991cae40947134e578e7e2ee25cecb93173a2f5483d4b9d8e3e342c6708b451739325e50d8c77194a3e145a690d7192e2e4c6428b81160e35f42f08d371a622f545f48ebf1f8632844668eaf061623dc6998e751ce633043f18cb31a76395c5838c07217e15741e58bbe9caf056c86c8e57212211046568d4a9d7f16a48b790a2969b32145c08d0b169a427a583cb0719663afc58c8d251f7a3adc5858a891b323e1441d8e5c960f3eec75f8b071d9a34fc6928fbd1d6e2c645858a891b32410486d8cd1107632ac7244ebf9f762c1c7668d3f18ee3afc692904121b6329465d8cd11702321484f90d7119a3abc2d488f7199234cc8328e729d7f35547c24e49943631dc64291a519423922832ccb3163234947de8eb716162a246cc8b071f0a1cb409c8bb5207e45c485b80f920c92c667dd8b071d9a34fc7c2916716323afc5958cd123aa29546928fbd1d6e329484f90d71fc23c74466884917ee3d847858bcca13f1c7c6b3871d1e2e36146428fc31992427c03a8e7296572e046684ebf99a23eec5838ecd1a7e47547c29167163229dc52a8d251f7a))) (q (q (ReplayFast.packedGroup 6 0x2e8268ccd37150e36e42f08f6119f634648a38bcc9e9f3d3c5d0505b83ca416a6f4cde91766437457390e8a1bb34dc2f08de921ba433468b8ae918ce327a6f4d0cd1bd231cc74c90cd187e38346148acd15e531ce2cb8d2e9d3343346f48e99219a34dc2f08c731e22349c6fa8de91976443c706869d193e3a3c005870d147a34cc6e14e998b2e34ba61fcc731f260cfc34e800b147a2f6c61f4c0d951a3dda698cd3118193d865468f609a3334646988e989d5b34c47564c9f993e346252dcd3114b5415669890551a31388e65c8e229f5b34c47d64ddb951a376a69bcd311a6d34fe69f8fba9aff32e46bf4d2f9a6234ba7bfcf7f151a366267dccfb1a31328e6519097179936ae6988fbb1a6e17846be8d3ea19b3eec6988d370bc243346d590cd1a6231cc69b85e11e22385c7354dab9afa34fc5d98dab15ce43a26d5cc6f1e22313c86e8cbb16de345c5748b931b5635ec6448d5f16663fb438f85a916223f7a70bccbb18e6385c6398c4f1e222dbc5c08c851b6236145994e179c2e2d947c7800a9b631c7c6d891c0a19b3eec6988d370bc243346988d370bc231cc7888ff91cd543365d98d7d1a7e433457390e8a19b433463790dd16de345c88391a0a19b2b946378f11189e43745b78d17219a437468b8c6f0016359c6818fdf119a332a866d0cd1fda35ec6448b9916661c7c1da8fde99fb34c468c8d370bc233f27fccff903ce31227fcc1e71f6e31cc7fc8d87234234c45468f7f1a5e3eb4005870d147a359c6998db122b638347a28d991f1e2c1c6428dc31cea32cc3f18e5d09e238626c3cff918e61b0c7f08d67001646827fccd31151a3dfc639916b1f5a313c7db8d370bc23c4487c8d2716de37d47fc8c7322d62dbc6c380072342313c005870d1ace36c471a8f8f1b8632142d88caf20593fe66978ff91b76366278ecf8f001538366988d370bc2383478e4ff999723fe48b38ca31c46321c5e84c49989231cc5b78d6721ae36c41da8fed20a63e3a624c00b2341414e5cd9052990f321c62491bb205a1532706cd7d1a49320e64391ba9b8739cc6e18c83190a2e842c68f8e951b34c45464f7f9efe34c66988cb987fa2c1e7dd8b07197238342f08d7d176a41747298dd31a7d32e60a68cb8976b34645838bb519d23f2c6dc8e0d19723df4668906f0b523a527e5ccb919a23f2c74a51c18e1a31cc74791c121452ed65da882919712ed65da8e531c06308c5698af2976b2ed47609069224a41c2760cbb519723b0473b8bb49d833b0489984fd04a641146bb51339f76394c65c8b07226617840a68e0c9d833eec7298cb9160e308c69f8d7d0bc205347064eed9c2631e48c3503b8932109c5e64e539ca620a465c51198ad62f32729cb071ca644647064c1f95a2460c5158c1f179944660a68cb89ca734647298bb5223232e467485e11b7240ec67d8bd51a160c2c776905d1d2a3342776cd190bc235f46928bb5223233a46dc84a71dd9394e68c8bb5223233a45838e531d82383482e85e11b722f046be8e771a4a2f32788d0e10e1a385a599cf0f16662dac7884ec19436334288cccd118de2dbc88c91071c2d446665c8cd1173631bc5b78c4f223232e46688b9b18de002c6b38d031fbe233475751199fda43341da818522323f7c644871f19c22dac5998cd71d81361e6c38d0b1ea932e67dd8b07197241746e98f831c2a33bc75d85e11afa349469f8b3f1ae60c2c6858bd5180a2fca6b9cfbb1a323e0c6778ce9197241746688dd30bc235f469f8b3f1b7234945838e151d762e4c757829f08ee276c6b98bb520e2129c5c68af09f073eec5838cb920ba33446e98f83167e34fc6be85e11c1a3aec69b8e0316de2e4c6288b8118ce44945f4907108b6367c844830b0b52361c782909b171e2ccc5ab8b3d1fd63c3401a8d3116de31445cf8c89205e333c8168e2f05c631c481c8bbf1e3a28ec69d4feb9fd64462844cfbb160e32e482e8cd11ba63e0c59f8d3f1afa17847068ebb17263abc14f86370fba276c88c8ccf176a322484489571e0e3efa59fcb6f19a22e4c5c0836b18de36ac59f4f839a323eec65c905d19a2374c6748b071f0642fc65c905d1ba6455486a8bb52356351c6b19041197241748aa90d5176a46ac6a38d63094e3344583836b224a34946be907b0bc22f547c08e0ca083380c82050bf9b7242fc7068d251a7e3aec7c08bf39c6a3c7286accb920ba45546138acf19a2374c86a8bf3160e276c7064bf38bc235f46929124a1ab41c46b190d51a8e2fcc554913d1a9629bc6928e0306d62e727c1cfbb197241746e98b071f0634646688b93197233a4583836b1a021c7c6b38d0b19c20c2c7578f131d9e32ac6448e0f1f8632d45ad8ca11fa6413423b87af15c638345da90711b72435453d4d0199a20dac5738b93160e2f5468088cd180a3abc70685a919a20dac5c98b8f1e1e43847869037234a41745ea89db08ee2ed47178fd323563c4c757830b1a06361c8d08e0f22322f24863912520f63492680ccd106d62f545838fdf1a02316c62f8fc5180a17f47064fc5972631447df8fc51f8e23dc75786ed1d9e3d747078b5b01aa3f327c1cd3f1afa42fc2f08e0d1f06276c5da4f83894e29ea602cd1919d217846dc8d7d19f6384c69290b518f326645e64e458b3a391265cccd11a3232e463c8c0519d22c1c5c08c851726) (ReplayFast.packedGroup 5 0x9c5f98d6700164682576cde915da448464a8bcc989f34dc5438db9189e34bc5b790c91e3a4682864cc6f04fe43245318eb51635298e4a68a6296df31bc5b78de91a6e17847478cfb1842441c8d04c2198423eb45cd8b1b1c5238747114b1b98de1c7c3868b1a9d1f2dbc6378e8f220e45aa627c14d1f593a7674782731d3a002a6f4cde92142313a6f4cde920a933866e288491ace33846ab885b00222cba627cde91a6e2a1c6d58db9189e31e45d981e71a6e178465f8d7d1a4a31dc6f48a871b72449469b85e11afa34946cf8c7722b61c7c1cb8d6721c2368c38e8c591ace1c7469b85e11afa34946428e73159e2ccc706869d16992b3e56790b51ff633ec8de8cce98b33c5c62c8b33225e38344248c831cfa0c44711869d1f6a30f46974c59959e42d47fd8cfb18b2333a8adcd370bc235f4692915b19a62ccc7065125a24a3834424915b1ace33846ab885b00222cba5d9cbb322b234dc2f08d7d1a4a36ac56c8dd71ace33846ab885b002244947068c7510922cba6ebcdab22b644947064c79989e1abc7d64ad99a6e17846be8d2515b2383463a884922b6359c6708d5710b600445974ad995b2309463c8dd720b63ff263cc8c518f12cbe597905f1d7944965999124997f32fc50d90e8997f37a465f8d251fc2355438f8ae91e2d32fe6488d371bd22a1c6dc8cbf18ee2ccc706884922b61c7c6b390e110b61c7489791b121bd32fe65f91869aab35547c08b929fc331dc7f090e90d862e4a8c3cd370bc237a45438db9216a33ec6aa918717aa359c38e83971b46342c38f8fb7204230346418f17190231645d051879c1a44968928acf184a384c8c38dd7179a45048b8876b1e6e17e28d8c3112361334e6cf8acf1a6e178485a8ffb19f6333c1398cd31b8a07948c38e0c9667384c63c4c4f9b56313c5d991591a6e17846278d7d1bd236ac5998fb71a6e17846be8d251b6e37a45438db91bea2b5c7d68d1917aa1c7c68590e106162e9c5cb8eaf10520a7c8d18ff29ff704344358ffa989f313c6d54cf595ae09bc67a826f15ae393a67accf5179937d67db8d370bc237d46938b6714b1393e2138e4e989f37a46278fb71a6e2a1c6dc85e11afa34947b08cab21d5313e7db8d371bd217846be8d251a32079c6274b339f6e34dc5438db91a4a3d8468c8b331a5e2f5438f90e1174e474c0348d7ea1d729cc56790eb179a34342138e451efd2e4e5c98c85170231dc6aa909f17aa3f7c8028ebf119a437c6648eaf0e5a3412599cf6104de36ec53990eb1efe34345e64c4f9f5a31dc6278bd50e3e0e5c6b38da30e3a2ccc78b87f518b23d3a599d0e1190a2e6c8de8b3318fa)) (q (ReplayFast.packedGroup 4 0x34be6978fad1692296c52b8ead14e6376c67a4fad9f5a311c5e68a5b15ae126446e8ff303ce2e5c5984bcd9a6e45945e64ddb9a6e4592756cb471d5a376c2f090f91d6d311e5728c472031296e5728a5b238a432c0058c711ba22a1c7058cfca38b2a645438d370bc243e48e2911694b72b9452d8f98950f34dc5438dab1b722d1c5a48c7b15ca31bc787871f1ef23af478290cb1a6e178487c8eb715d22db459d8fad1bd2442c7ef8d2f1afa3b2c6928b891b762d6459b8f609bd331bc00583b51ba12db65728c6f2196002c28d8dd096772b9463d8b3b16da3b2a54cca9915c92d1e5a38ae498f731ec5724b4996922b965728dd31bd12b965728df51a6e17846be8d3e9beb37d46488de922aa3edc86184a700463fc486f8d370bc235f46928a8d1eed430e69b85e1218633ec6be8c6904e634947768ce11c1937d66f48df5184e34dc2f0917b1afa34928bdd17b179a40ec53890f295cb2b946274ff19fe2367a627cd37150e36ac6dc8c4f1f6e34dc2f08d7d1a4a2c6c6978dbb1bea3e4c8b38e0c9f2731bc7c98849001628f466f8dc917b62cba8b3cde907b63edc8b3842f1cb63dfa6ddcdbb15a2328c7bf4b1b88ee37d458d8ad11f6e34dc2f08d7d1a4a3a7467d8bf315da307c7bf4b1b8afa2c6c8648f16983f307c8c1911897e7) (ReplayFast.packedGroup 2 0x308c5a48af316922b4c52d4c239692308c52d4b49969236ac52d8ae51c1a384c54c8bcc95cb2b94787871f2196216c30d8c751b8a2124139907e969336ac5a48a9914b634dc2f08b4714ae34c47568d7d222e3494612917a968f2d1c5a48ae515323c3c2d4871f1ef23af452b8ead1a5e38d40cb8027170d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10006040000020000040180050000004000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10006040000020000040180050000004000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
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
  exact peel_all [8,34,47,58,66,103,106,114,134,160,162,175,176,186,209,234,241,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b80,b81,b87,b88,b93,b104,b117,b120,b121,b128]) rfl
