import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 55974555)) (leaf 5014110)) (.fork (leaf 67626206978075) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 72018481422339)) (leaf 99513654485013)) (.fork (leaf 120406926319643) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 119311307448473)) (leaf 4587989)) (.fork (leaf 4440475) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4571567)) (leaf 132505178595473)) (.fork (leaf 4342047) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 53332690001999)) (leaf 58384717)) (.fork (leaf 4210971) (leaf 4424073))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 119311441272983)) (leaf 473980461859)) (.fork (leaf 53332287348809) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4292891)) (leaf 454248047345)) (.fork (leaf 68727060930605) (leaf 451160662759))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4506065)) (leaf 4506063)) (.fork (leaf 86322065793051) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 990405230067978467210733617168)) (leaf 29140078370853)) (.fork (leaf 130303739125805) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 62125695688749)) (leaf 4571537)) (.fork (leaf 68727597867061) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4358445)) (leaf 136904835801289)) (.fork (leaf 99516339658901) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 105015105872015)) (leaf 121510062301261)) (.fork (leaf 4424149) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 62127843434573)) (leaf 57088803)) (.fork (leaf 4473239) (leaf 4358465))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 464584073995)) (leaf 4456945)) (.fork (leaf 4424129) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 15971647750865510403)) (leaf 62128917192777)) (.fork (leaf 53332690018337) (leaf 463107498759))) (.fork (.fork (leaf 44964896879) (leaf 827006209390692394298373619726)) (.fork (leaf 615) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4473305)) (leaf 4227353)) (.fork (leaf 120407060602907) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4440501)) (leaf 4456953)) (.fork (leaf 1158785629363652716749034520660) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 127008827564131)) (leaf 114912455172233)) (.fork (leaf 1049843277800734667185862017064) (leaf 4227345))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 132507057823917)) (leaf 56630151028807)) (.fork (leaf 458812007165) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 131403384938543)) (leaf 134702322458677)) (.fork (leaf 44535388905489) (leaf 4440451))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 69827109511223)) (leaf 118209782210711)) (.fork (leaf 4211023) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 445120127705)) (leaf 39035280089091)) (.fork (leaf 58022805) (leaf 4391245))) (.fork (.fork (leaf 4374815) (leaf 4522391)) (.fork (leaf 4227449) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4358523)) (leaf 4587977)) (.fork (leaf 1178595087991454503741959667804) (leaf 475322802985))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 113810124972175)) (leaf 85218258313243)) (.fork (leaf 53331750035473) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 53221707)) (leaf 4391289)) (.fork (leaf 4571549) (leaf 442032743119))) (.fork (.fork (.fork (leaf 48453926946) (leaf 53975463)) (leaf 4243739)) (.fork (leaf 68727329169461) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 55630449)) (leaf 69823350956063)) (.fork (leaf 136905641205941) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 1158785629363652716749034913876)) (leaf 139104127393965)) (.fork (leaf 130) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 577)) (leaf 101717107974313)) (.fork (leaf 4588017) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 66527500754985) (leaf 114912858317003)) (.fork (leaf 141304358772929) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1238016210762704572061983604852)) (leaf 58186665)) (.fork (leaf 703197093815532109814848192524) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 65427854876743)) (leaf 56892171)) (.fork (leaf 4358441) (leaf 141303419363537)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4211019)) (leaf 1084509830362490931464203714614)) (.fork (leaf 48051224604) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 119311441666201)) (leaf 4407803)) (.fork (leaf 4432411) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 911196409186092210183895384112)) (leaf 44535388905541)) (.fork (leaf 461496689413) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4489723) (leaf 140202699514015)) (leaf 4473301)) (.fork (leaf 458543538941) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4424089)) (leaf 436126442177)) (.fork (leaf 69823216672815) (leaf 4456873))) (.fork (.fork (.fork (leaf 4538769) (leaf 58384767)) (leaf 141304358985919)) (.fork (leaf 792339658304644129070137081888) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1049828770395719859609753681960)) (leaf 57645927)) (.fork (leaf 47834058006599) (leaf 4342113))) (.fork (.fork (.fork (leaf 4424193) (leaf 1010224360840251973481320742936)) (leaf 4424093)) (.fork (leaf 18143888236565) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 454113813233)) (leaf 4260161)) (.fork (leaf 139103322218653) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4440523) (leaf 106115288703129)) (leaf 1064700371882249584611865968782)) (.fork (leaf 635) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 69827243663455)) (leaf 128106595147973)) (.fork (leaf 53795217) (leaf 58384695))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 125909316690019)) (leaf 136903762026697)) (.fork (leaf 935920755438411884356153589818) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4374841)) (leaf 85214231765019)) (.fork (leaf 128106594902153) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 139105067245789) (leaf 68725718491165)) (.fork (leaf 35736342732817) (leaf 648721082183211673325238550535))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 140203773255855)) (leaf 457066963705)) (.fork (leaf 792339658304644129070137147440) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 42817151055) (leaf 35736342732825)) (leaf 4596271)) (.fork (leaf 95117218521101) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4325753)) (leaf 53332555767885)) (.fork (leaf 95115071037453) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 43756789853) (leaf 54499815)) (leaf 24740957888517)) (.fork (leaf 35738356211759) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 56154801)) (leaf 35736342749201)) (.fork (leaf 141304358985951) (leaf 4588013))) (.fork (.fork (.fork (leaf 55450203) (leaf 4465183)) (leaf 31339772813337)) (.fork (leaf 4210975) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 58219437)) (leaf 673482905652376172523805573128)) (.fork (leaf 4211071) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 1183547452611514839356069757022)) (.fork (leaf 4210967) (leaf 100617327796375))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 50064736314)) (leaf 46732801122309)) (.fork (leaf 822053845287203943693542834188) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4227393) (leaf 58039191)) (leaf 871577492225609516479488393296)) (.fork (leaf 62127843385361) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 21442020302851)) (leaf 1158785629363639204299945443412)) (.fork (leaf 141304358969569) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 58384741) (leaf 138003542139035)) (leaf 673482905652448238364382052360)) (.fork (leaf 1129071441495703231432567619656) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 1138976170440675999679115264076)) (leaf 136905775440087)) (.fork (leaf 1168683104938148213610415063128) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 110512261243017)) (leaf 46440415236)) (.fork (leaf 4555201) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 46734412161093)) (leaf 53942691)) (.fork (leaf 136904298930329) (leaf 24740957921293))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 990414902064898750246649135120)) (.fork (leaf 4424169) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 95118293082253)) (leaf 53331750395977)) (.fork (leaf 123709622493337) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 48934106112023)) (leaf 52231030431771)) (.fork (leaf 29138736029701) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4243741)) (leaf 693292364427837485998026178568)) (.fork (leaf 99515801968661) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 54352341) (leaf 141303419248833)) (leaf 58384669)) (.fork (leaf 121506572230797) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 52642485)) (leaf 124808194449539)) (.fork (leaf 4473321) (leaf 4424141))) (.fork (.fork (.fork (leaf 58384681) (leaf 643)) (leaf 139105067180253)) (.fork (leaf 16079734143533146123) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 16084304263614980227)) (leaf 4210999)) (.fork (leaf 4325729) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4571585) (leaf 841863304062557166928214392852)) (leaf 476799378221)) (.fork (leaf 4309265) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1148880900271092483464258715728)) (leaf 66528440279095)) (.fork (leaf 4243837) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 470893077275) (leaf 812149115899509319876720754696)) (leaf 18144022437905)) (.fork (leaf 4210951) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 43435608825863)) (leaf 120407194820635)) (.fork (leaf 1079557465668652625655670014100) (leaf 55990941))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 136904835899561)) (leaf 122606218076311)) (.fork (leaf 66527500755017) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4489645)) (leaf 105015105675311)) (.fork (leaf 4522423) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 435992208065) (leaf 47380054034)) (leaf 67626341195803)) (.fork (leaf 46734143692805) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 457335431929)) (leaf 105015105904687)) (.fork (leaf 31339638497305) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 472369652513)) (.fork (leaf 139103053652125) (leaf 141303419314385))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4506059)) (leaf 54494462076)) (.fork (leaf 4374801) (leaf 467805692693))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 121510330736797)) (leaf 250)) (.fork (leaf 52212482138) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4227369)) (leaf 1138976170883411369896697167948)) (.fork (leaf 44) (leaf 133))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 56515293)) (leaf 4522389)) (.fork (leaf 871577492225609516479488393248) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1163730740281207899548793618518)) (leaf 139103322218701)) (.fork (leaf 58203051) (leaf 4473289))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 53332555702301)) (leaf 25839664226311)) (.fork (leaf 583) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 53331750395921)) (leaf 4473241)) (.fork (leaf 53332690018391) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 53332555735073)) (.fork (leaf 134705007239381) (leaf 56629748359175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 124807791796355)) (leaf 1015176725534081272640691126410)) (.fork (leaf 53330676293661) (leaf 4235779))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 66528440164409)) (leaf 56138415)) (.fork (leaf 132505178595533) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 822053844696854088489839919116)) (leaf 58384685)) (.fork (leaf 131403384741935) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 473711993635)) (leaf 4506089)) (.fork (leaf 123709622493385) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 970595771292620742025836265480)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4473267) (leaf 42414448713))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 633)) (leaf 463241732871)) (.fork (leaf 140204713140347) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4522395)) (leaf 653)) (.fork (leaf 4522497) (leaf 4440549))) (.fork (.fork (leaf 42682916941) (leaf 4489627)) (.fork (leaf 68726792233005) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 39058595863)) (leaf 141304358985975)) (.fork (leaf 817101480593356629586108497930) (leaf 5021748))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 134705544192197)) (leaf 42336097181701)) (.fork (leaf 130303739076653) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 87421577420827)) (leaf 639)) (.fork (leaf 990414902064898750246514917392) (leaf 4571545))) (.fork (.fork (.fork (leaf 476933612333) (leaf 1129071441495734758279226654792)) (leaf 1119161876109595754168954421316)) (.fork (leaf 48933703852101) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 57072417)) (leaf 98416693764227)) (.fork (leaf 106115691372719) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 53762445)) (leaf 118211393167559)) (.fork (leaf 112711552868493) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 673482905652448238364382052364)) (leaf 822024830477183337389646970892)) (.fork (leaf 1143928535577249675705230868558) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 40132468775) (leaf 15976151900248694787)) (.fork (leaf 732911281978543928618877485064) (leaf 95118829920301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 26)) (leaf 99509627953173)) (.fork (leaf 42334217707533) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4366867)) (leaf 53332287332425)) (.fork (leaf 4260169) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 625)) (leaf 4276521)) (.fork (leaf 53330676293663) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 657)) (leaf 141304224751809)) (.fork (leaf 970605443289509498214958530568) (leaf 119310501748873))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 53286355050)) (leaf 4260193)) (.fork (leaf 4587981) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 58384705)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424105) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 30239724216359)) (leaf 136905372803301)) (.fork (leaf 123709890896077) (leaf 95119232573485))) (.fork (.fork (leaf 4440533) (leaf 4538755)) (.fork (leaf 822053845287203943693542785036) (leaf 128107668971721))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1109252612881106658073752371264)) (leaf 4505993)) (.fork (leaf 4276601) (leaf 4456919))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53332287234073)) (leaf 802244386511814691661852196868)) (.fork (leaf 110511187435657) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 72019286745091)) (leaf 955748349207967563039883952259)) (.fork (leaf 117111747322053) (leaf 478410187567))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 931005867666333557036501762104)) (leaf 1178595087991454503742496538716)) (.fork (leaf 473846227747) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 35738356146207)) (leaf 51132458639373)) (.fork (leaf 4391295) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 4506057)) (leaf 53582199)) (.fork (leaf 56908557) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 96211495673871)) (leaf 114912858317001)) (.fork (leaf 53823291506) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 136901614280873) (leaf 440690401997)) (.fork (leaf 24740152582149) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 85222151577731)) (leaf 132505178546321)) (.fork (leaf 141304224751841) (leaf 43085619283))) (.fork (.fork (.fork (leaf 54696447) (leaf 693292363247137775041065943048)) (leaf 1143928535577245169356555534414)) (.fork (leaf 58399683) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 62126769446957)) (leaf 121510330736837)) (.fork (leaf 4407767) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4571561) (leaf 4489665)) (leaf 113811198828687)) (.fork (leaf 4391241) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 67626072694811)) (leaf 4555181)) (.fork (leaf 1134023806189555049689116655690) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 56367819) (leaf 66528305913909)) (leaf 54680061)) (.fork (leaf 101716973494325) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 55040553)) (leaf 134705544077493)) (.fork (leaf 4374813) (leaf 69825364353055))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 742796666782183246296282071052)) (.fork (leaf 139100905971885) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 43891023967)) (leaf 4407759)) (.fork (leaf 1267728283084220674326203465856) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 68727732084829)) (leaf 4596271)) (.fork (leaf 464449839883) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 107212249784323)) (leaf 69827243532351)) (.fork (leaf 464852542219) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 4276569)) (leaf 4301323)) (.fork (leaf 1223161534459014884902752075886) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 40266702889)) (leaf 98)) (.fork (leaf 812149115309177476872504115208) (leaf 53746059))) (.fork (.fork (.fork (leaf 4358521) (leaf 43433863536647)) (leaf 4440493)) (.fork (leaf 85214097530891) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4292973)) (leaf 629)) (.fork (leaf 56187573) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 140204577906811)) (leaf 62128917192781)) (.fork (leaf 56531679) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 451026428647)) (leaf 4506061)) (.fork (leaf 1252872095844639916863203786938) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4506097) (leaf 86322064891931)) (leaf 599)) (.fork (leaf 4407711) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 114912724066501)) (leaf 4440557)) (.fork (leaf 14844279480323) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 85218258296859)) (leaf 4391281)) (.fork (leaf 69827243729007) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 76424849481731)) (leaf 4309253)) (.fork (leaf 457201197817) (leaf 4374825))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 29139004465157)) (leaf 470758843163)) (.fork (leaf 48856629288) (leaf 65428391780451)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4538775)) (leaf 58383297)) (.fork (leaf 641) (leaf 4342033))) (.fork (.fork (leaf 44535523156041) (leaf 136905641074869)) (.fork (leaf 767577834835439090877182820374) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 708149458509379421723259224078)) (leaf 62129453998121)) (.fork (leaf 56548065) (leaf 4227441))) (.fork (.fork (.fork (leaf 455724622579) (leaf 5021876)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4424133) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 46574649350)) (leaf 439079592649)) (.fork (leaf 58384725) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4374809) (leaf 87421711769627)) (leaf 4506085)) (.fork (leaf 101716973658265) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 66526963769429)) (leaf 40669405231)) (.fork (leaf 100617059377319) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 51809779796) (leaf 57629541)) (leaf 455590388467)) (.fork (leaf 99517816021045) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4538831)) (leaf 141304224555201)) (.fork (leaf 4235779) (leaf 470624609051))) (.fork (.fork (leaf 4407791) (leaf 55827081)) (.fork (leaf 72019286728707) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 688339999733990172990103502854)) (leaf 132507192058031)) (.fork (leaf 53205321) (leaf 4243715))) (.fork (.fork (.fork (leaf 4243787) (leaf 443777786579)) (leaf 132506789159081)) (.fork (leaf 105015642808479) (leaf 53332555800609)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 53328528744465)) (leaf 4407719)) (.fork (leaf 57105189) (leaf 4440565))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 30239724199943)) (leaf 812149115899509319876720771140)) (.fork (leaf 1267728283084202655529647472768) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 66524279136309)) (leaf 443509318355)) (.fork (leaf 57662313) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4407727) (leaf 62129454243913)) (leaf 87421577486363)) (.fork (leaf 4555177) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4563499)) (leaf 53332287299617)) (.fork (leaf 53332555767837) (leaf 51272843340))) (.fork (.fork (leaf 55614063) (leaf 132507191861423)) (.fork (leaf 35737416605737) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 99517816152117)) (leaf 105015105904807)) (.fork (leaf 1129066605497276867736515969096) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4538837) (leaf 4243781)) (leaf 30238650343447)) (.fork (leaf 123709085556881) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1218209169838954549289179250796)) (leaf 53332690018385)) (.fork (leaf 127008828317795) (leaf 4276553))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 51129505521691)) (leaf 4268551)) (.fork (leaf 85214231748619) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4440477)) (leaf 134705812644067)) (.fork (leaf 673482905652448238364382035976) (leaf 4555265))) (.fork (.fork (.fork (leaf 4374829) (leaf 4456841)) (leaf 69827243728959)) (.fork (leaf 655) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 461630923525)) (leaf 53330676293649)) (.fork (leaf 443643552467) (leaf 58384765))) (.fork (.fork (leaf 134702591025205) (leaf 4325657)) (.fork (leaf 54532587) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 58384753)) (leaf 68725718556749)) (.fork (leaf 4473317) (leaf 681))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 106115557138605)) (leaf 96218475782191)) (.fork (leaf 69826572574823) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 42334217674757)) (leaf 114908697059469)) (.fork (leaf 53008689) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4538779) (leaf 871577492225609516479219892256)) (leaf 851768033450220264447797690392)) (.fork (leaf 35737953558581) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 66528037642341)) (leaf 56171187)) (.fork (leaf 55528894341157) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 137997098901595)) (leaf 4227357)) (.fork (leaf 4497955) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 85221748859011)) (leaf 48933703852103)) (.fork (leaf 439213826761) (leaf 58384657))) (.fork (.fork (leaf 96210421899303) (leaf 38655893521)) (.fork (leaf 4309361) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 47830836387863)) (leaf 645)) (.fork (leaf 732911281978543932467369525284) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4260209)) (leaf 61029942616163)) (.fork (leaf 631) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 58384671)) (leaf 4456961)) (.fork (leaf 4522451) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4407775) (leaf 732911281978543932467369508872)) (leaf 41877512257)) (.fork (leaf 56628003266567) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 45099130993)) (leaf 911196408632676376074215096368)) (.fork (leaf 96214716899367) (leaf 56711925))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 18144022454287)) (leaf 970605442699177659059233914888)) (.fork (leaf 4538827) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53332287348821)) (leaf 445254361817)) (.fork (leaf 66527500738601) (leaf 62129856700463))) (.fork (.fork (leaf 136905372803241) (leaf 85221614641283)) (.fork (leaf 4424165) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4588003)) (leaf 54876693)) (.fork (leaf 105014032031895) (leaf 55777923))) (.fork (.fork (.fork (leaf 4563499) (leaf 4268551)) (leaf 671)) (.fork (leaf 4473335) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 141304224686305)) (leaf 4358525)) (.fork (leaf 35737416622125) (leaf 4456897))) (.fork (.fork (.fork (leaf 122) (leaf 56924943)) (leaf 5218911)) (.fork (leaf 69826572574767) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4489713)) (leaf 58006419)) (.fork (leaf 4530727) (leaf 53401953))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 437468783299)) (leaf 792339655980340863884071403552)) (.fork (leaf 4506001) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 990414902064898750246649167888)) (leaf 56628003282983)) (.fork (leaf 4432411) (leaf 4555189))) (.fork (.fork (leaf 53565813) (leaf 172)) (.fork (leaf 1010224360840251973481320841240) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 441898509007)) (leaf 99517413531813)) (.fork (leaf 107211712913411) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4506029) (leaf 125908377215173)) (leaf 4571547)) (.fork (leaf 4325697) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 61029808201775)) (leaf 127008023060679)) (.fork (leaf 64328477483107) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4587983) (leaf 99517815234611)) (leaf 72018749874179)) (.fork (leaf 105015105871919) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 35736342749209)) (leaf 57731273482279)) (.fork (leaf 1010214688548219814063071363096) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 66524279119897)) (leaf 34637770743823)) (.fork (leaf 132506789388457) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53332287299657)) (leaf 4424157)) (.fork (leaf 45636067449) (leaf 4522489))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4473257)) (leaf 96218744414255)) (.fork (leaf 80814775779332) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 51133264076869)) (leaf 827006209981051255601953816590)) (.fork (leaf 51407077454) (leaf 460288582399))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1208304440598833875863278780520)) (leaf 911196409186092209084383756336)) (.fork (leaf 141303956250817) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4555237)) (leaf 46843117578)) (.fork (leaf 53332689936415) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4571523) (leaf 458677773053)) (leaf 57269049)) (.fork (leaf 52883652708) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4522453)) (leaf 66526426865737)) (.fork (leaf 647) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4374849)) (leaf 1267728283084220674327277207680)) (.fork (leaf 55073325) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 649)) (leaf 96214716899343)) (.fork (leaf 122609976598687) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4424109) (leaf 4522419)) (.fork (leaf 434515632827) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 51132727140421)) (leaf 4407703)) (.fork (leaf 7194383321030331514884) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 53025075)) (leaf 95115071070253)) (.fork (leaf 118208171548823) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 123709085556937)) (leaf 4530727)) (.fork (leaf 140204578660475) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4260113)) (leaf 55433817)) (.fork (leaf 665) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 136904835670185)) (leaf 52822711)) (.fork (leaf 131403384971431) (leaf 4391243))) (.fork (.fork (.fork (leaf 4588005) (leaf 99509896421429)) (leaf 1084509830362490931463398277174)) (.fork (leaf 101716972740661) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 127005338443943)) (leaf 461765157637)) (.fork (leaf 96214716899371) (leaf 51129237069837))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 43488321625)) (.fork (leaf 940910596906454227163330347068) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 65427989127267)) (leaf 464718308107)) (.fork (leaf 4358513) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 53331750412305)) (leaf 136901614280857)) (.fork (leaf 931005867408065628105368862776) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 141303419347177)) (leaf 4522491)) (.fork (leaf 66526426865689) (leaf 39192829977))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 585)) (leaf 56351433)) (.fork (leaf 80823433846787) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 438945358537)) (leaf 53331750412361)) (.fork (leaf 575) (leaf 4325687))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4358455)) (leaf 125909315919971)) (.fork (leaf 4243835) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 56875785)) (leaf 111610833232003)) (.fork (leaf 99509359501333) (leaf 55417431))) (.fork (.fork (leaf 31339772813353) (leaf 48185458718)) (.fork (leaf 812149115899509316028228730888) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 762606125262424593148619816980)) (leaf 4325759)) (.fork (leaf 130307497500845) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 117110136348821)) (leaf 55056939)) (.fork (leaf 4588027) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 14844950634499)) (leaf 35737953542169)) (.fork (leaf 137997233119323) (leaf 56498907))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 62129856897071)) (leaf 4211047)) (.fork (leaf 136905372803273) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4243717)) (leaf 55253571)) (.fork (leaf 444985893593) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4325757) (leaf 4440525)) (leaf 57731273269289)) (.fork (leaf 53959077) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 2163392811492445440261135065858036871672676356)) (leaf 141303419347153)) (.fork (leaf 136905775308983) (leaf 64328208916533))) (.fork (.fork (leaf 138003407790235) (leaf 136904835915977)) (.fork (leaf 114912858284177) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 139105067032699)) (leaf 52229017165851)) (.fork (leaf 623) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4292893) (leaf 69823216607263)) (leaf 4210991)) (.fork (leaf 4538777) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 767577834835439091427274276902)) (leaf 114912724066449)) (.fork (leaf 911196409186092210184164016208) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 33538661785629)) (leaf 35737416605713)) (.fork (leaf 437603017411) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 127008828350631)) (leaf 45501833335)) (.fork (leaf 827006209980988204657079271438) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 57285435) (leaf 141304224768237)) (leaf 69826438291503)) (.fork (leaf 58384761) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 139104664461493)) (leaf 55958169)) (.fork (leaf 69827109511271) (leaf 4243757))) (.fork (.fork (leaf 69827243728991) (leaf 52228882915351)) (.fork (leaf 66526426767385) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 881482221023039860632889884708)) (leaf 53778831)) (.fork (leaf 58384665) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 53598585) (leaf 141304358904033)) (leaf 4555235)) (.fork (leaf 437334549187) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4440571)) (leaf 4325661)) (.fork (leaf 50601672770) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 53926305) (leaf 7129)) (leaf 435857973953)) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 443375084243)) (leaf 4522397)) (.fork (leaf 4276505) (leaf 47245819920))) (.fork (.fork (.fork (leaf 42145980485) (leaf 120406926254107)) (leaf 1138976170883411369896696709196)) (.fork (leaf 30238247673863) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4342041)) (leaf 931005867666333555936184696888)) (.fork (leaf 25840603750407) (leaf 139104127590573))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 69826975162423)) (.fork (leaf 4522421) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(limitC h true)⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 134702859460661)) (leaf 128104447402121)) (.fork (leaf 62125695672361) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4260137) (leaf 66528037642313)) (leaf 53331750412365)) (.fork (leaf 96218744217647) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 136903762043093)) (leaf 51944013910)) (.fork (leaf 128107132035271) (leaf 4424081))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4456849)) (leaf 54335955)) (.fork (leaf 132507057627309) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1267728283084220674327277469824)) (leaf 61026049810447)) (.fork (leaf 140203907735727) (leaf 4243789))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4309255)) (leaf 732911280207620468745741565960)) (.fork (leaf 138003407855771) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 58384737)) (leaf 103915996995637)) (.fork (leaf 4456905) (leaf 41743278143))) (.fork (.fork (leaf 4424177) (leaf 18144022437911)) (.fork (leaf 124801482793059) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x251c59e4bb38c7e2cf25d8c2e516792ebe3d58b3c975b123c59e4bab82362cf25d4c87316792e9e2ac8b3c974b07dc59e4ba387562cf25d0cb3b0d722cf25cfcb3b06ae2cf25cec80f16792e6e59e850116752e6659e81a516752e5e59e874b16752e5659d842d16792e4e59e80b716752e4659e895716752e3e59e864d16752e3659e82f716752e2e59e898716752e2659e826b05292e1e59e873b0529289e5138b3c970b2cf41428b3a970710e459e4b8181822cf25bfc96316792df632e8b3c96f70c1459e4b798f7e2cf25bbc69503ad2dd631d84ef0a6a1c5c124885902a62004440841900c92dce3d1829e96e30f5c20a4b6f96761f7c1c988210c4a2db60068b6386d61352599cb330a820b725adcb3d1496291c59f4b59869e2a6454b8b590e7225942ae89d5169e19ec5ad84a696d721b432d850916ca158c2148b6b16662bc45b08315086e0b741ae854104e604940b78b6296d70b441ce82dc96c718545b14b6595e2169c5b24b6984ce1cd45708ae510a92d9e38580ef16c52d963bd8b6394aa0e9a5b0cb2f133e29f453d8255031a1a7459a4b5f929a2d762ae897a96b722c41f34b59969a0d3c05687390d6215742fb897b15762d0611989d0939b23c42f5828c93a3245c4e889cb139a224c253807508ad2746596884501ce1dcc03a889313a2129a5abcb53169a2d5c27c894d0aba201c0568b3912f608cc03a8b41094e27e455a82889683190c27c894d0aba02b44038b4096af2d345a9880709f202b44fe8a0316ab0a2455885f696a7190c5a6c1fb16a31f841198917169e2d444e689d116992d465a882ab0e061f8418f823312ca01d454a84a696a3039c22b8845165a272c4494b4f939e274c5a6cb2d11262d2e3b9884496930b441ce8428968f08643b24b45883e2af455b89b1004a17742fb89f905112d0e1f384a6968317dc59c8abb12f6129c1198074967f08d40274b3b92262cea59ec60d16771c642004b39967227e450082891566259259cc5f715622ae414489fb12c92cde20a8a790e552cd620a8b110e552cce49c8b3191b22cbe4cf833c965b1a542bc4b2b831e1452594c5c90a292c9e12c8514964b1c8c28a4b23881a1452590c5450a292c7e0f48514963b00ac28a4b1b92de145258cc66b0a292c5e1118514962b145414b81ba9627145441781ba962314541ba81ba961f15c42fd4b0d841e17ea585c6df0bf52c261df85fa960f010c2fd4b05932217ea581c86f0eb52c06017875a95ff19cc3ad4afd921a1d6a57dc7670eb52be6225875a95ef03643ad4af58d7a1d6a579c75b0516110a578c75b12d2110a577c75b0f86110a576c515039e0332575c51506fe0332574c51500260332573c51513720332572c75b0ec20dc2571c75b088a0dc2570c75b01a60dc256fc75b106a0dc256ec92b0bf52b6e1cf85fa95b317ec014829495af17ec186829495ab17ec3e6829495a717ec110829495a317ec3768294959f17ec02d8294959b05b40664acb8b4a0332564c23b01992b1e1c280cc958b00540664ac3886a0332560c0cd12be20b255fc0cd060220b255ec0cd094a20b255dc0cd111a20b255cc0cd0ae620b255bc0cd042220b255ac0cd078220b2559c0cd008a20b2558c0cd132620b2557c0cd0ed20dc2556c0cd089a0dc2555c0cd01b60dc2554c0cd107a0dc2553c6af0bf52a961a685fa954720142fd4aa186e213dc0664a9f86e206740664a9d86e223ac0664a9b86e2176c0664a9986e2220c0004a9786e2081c0004a9586e20edc0004a93890606ea548c10d03752a3e43481ba951b152c0dd4a8b83de06ea544c3a303752a1e02f81ba950b240c0dd4a838376270c28a4a8183761b1428a4a7f86d206ea53ec1bb051e145253dc1bb12d6145253cc1bb0f92145253bc3f5052929d6040829494e7188414a4a7185820a52537c785052929b6031844294d724242214a698c06110a533c76308852996223844294c703542214a61906e110a52fc51b088529760d7844294b70a1c2214a59888622443ad4a57888615dc3ad4a5588860ffc3ad4a538376049c4164a51837621f44164a4f837615944164a4d837608044164a4b935e0a52524c1770529291e45e8294948b16bc14a4a43847e0a52520c70f052928fe1f98294947b248414a4a3b8c360a5251cc2bb052928de3c08294946b0a5402e85fa946717f414a4a31852a0a642fd4a2f852a03442fd4a2d852a145c2fd4a2b852a07042fd4a29852a1b0c2fd4a2788420a52512c5051059288e2f7882c944310bc4164a1f817620b250ec95b1059286e329882c94331b5c4164a17931620b250ac6871059284e194882c942320b438880cc941f20b403f80cc941b20b449180cc9417187c4164a09905a1e0c0664a07905a03d40664a05905a14c40664a03905a0e2c0664a01905a005c06649ff905a268c06649fd905a0d0c06649fb905a1fec06649f9905a13a406649f7905a04d400049f5905a223c00049f3852a0c642fd49f182b60a524f7c8ab052927b62cc829493d708b414a49e98df20a524f3c3dd05292796000806d1059278e00086091059278600082a31059277e268800093bb05c400049db917200024ecc00110c60dc24ebc1e50001275600087cb06e1274e000889d06e12746000858706e1273e00083d306e12736000805906e1272e000890106e1) (q (ReplayFast.packedGroup 6 0x353e1c480a2996f2c5465b4d4d979e22043124cb7996e29e439582dd1892352e1ce825505a1351e2718d469a9311ec2048d478b8a1fe459b4d4598520832687ca551a1d350e23a82269a831c5c07b4d3f85a6001453f4d3d909a142269dcc21103934e656e8c21103934de56f8ae10db134b62f983351a59320e0298c829a6b345c214856310d934ce61889c49a63140c0e24d2f89821d92696cadf15c22b8c68a8d1d08e934a661f8d2899072f542f98533190600da695cb650a1134a63388c929a4f16dc3c3822699bf337c4364d2590721dac2874d23813a105459786309a43301c3518ca09a3f1bec5f74d1d98e2191268dc54906d602ba68cc47b0e561fe42044d1789c60954168839d05b934062308d010b4d33ee62685a708c20d7432d84370a120c544268cfb0e15345624a8ad902412cce59985e496a7093c5a94cd399a60a0a656ccad0c29344e16e87a1073a1d0a641cc83052134464a989b505b9343e57883a710da0b7407789b50e16254c3694d0d853e342e2a986f69a1332a42fb4d0786d61522682c4970005340e61c86a89a030b744368cff873a337a67ec3bb01d533ee589841505ba21b42e286d308f626d44a94cf99002106267bcb750ea533d605e8cf382760dca617cc710f752abe6178aae99e3114c2dd81f499df0dac32a4b3588f610242e287f9166932865eb8ca099db30a436e4c4d989a0b72675c7430f4133a607587a099cf0b2c3584cb7996e0b72672c4d708d533263528cc899c709ec4ae4ce18da61c2a66fc4290ac5321664288fc96872f545a14cdd98c21b2266dc38905793366165813d00a216fa66bc13d00a2234259ecc1d167933564b0899496772a2c5498b3d87c61c0459e812b1675334e4dd82b3195b05bc6568b3304e5331604f8801198a2162668c6a50e5d333e20f834f059632f665e85be999b1a941e18ccb8b6e11aa664c26300c92cc61ce8b310139331e47987b0998b16dc465846b02a61a945f68263053a0192661cbf505213306281868c97db25c45f6866c997f1d543e24cbd80a220e409e876b0a1e10ea65dc43b027a014265cc38902e532de5898415169321b45978b490ac52abe5578ae515d6070a5f3cbe717d62b6a65ac0ef11ed32ce47e8cb18e36031c2be8998995f1dec2844cad824a21b2650c069131a328437a4cab987e116a654cc4708e61c6c4cc857d018e23f406e86f703e6154c2cb844f0ed60d9c287875508761f1409e83cb00a206142df893305960094358841f129a047c2ae8b3911622d3c4b2897b046631fc14f4ca790b22002652c503037929964cd8a650afd328e60d84fb175615fa650c79705fd327e24b8122993b2f540db4c9b8276042a64cc24d192f20e40e3876b1045323664689cb1126115c5ab84730e3626642be80c711fa037441c4c9595020f5a649c849145a0aba648cbd715e20d8435d82fb12b21edc2a18bc515362a7c56d4c8f82fe28741254c8d965a21140738b5708e61c6c4cc857d018e23f406e8838991731544b24c898e3620e44cc80dd0afa23f40634c6f98422b744df837b12b209ec2a1800918dd321e2ae87390511321606e883898bb31744e34c8398f221ea5a1cbfb10512d3e4ea8b43169d32065db82ad07912ce61a7867b075e15744a687390d622ce2639cc2118e531fe54b89d098fb23cc0e44c7b954a0c2c63d8c6b11f531ee5528b0f08aa0c2c3d74c7986d6271a63bcaa515c62b7c47d8c6b10f131d63cb894e98e7060440e4c718712100a637c81d09ca2b6a636c8f306f131ae4a78797137d31a613689cd18cf140c2904c658cca1eba631c2ff18c31e5c0f64c5f8caa31761b5800c98b70dec24b800898b3271c1b589bc96b32a6454b896513aa28045a784a716b20f9c59c88b10d62315c33d4b5f93f227ec2fb89650d622d7a62bc94d0ab931564bd823296a706c442f819f16a5314e20a82dd165e3146168839c989f31243954c4d84aa0b441ce84290ac621b2625c47b0b8a1052624c99f0d392cbe597818c96632cc404a4c47900e2d4a5a6c0ad16992d4643b8b50988b1a544674c438c560b1a620c78b08dd30fe07d885a987b14ec0f04c3b872e008261cc9ad0d5530de1a58802986b13d40cc4c3391ce175a618c41b014d30be4a2863c985b0b8c3d44c2b891a0462614c3a90065309e4ba8674984b0c6c3ed4c238986057a610c8ad0b35307e11786fe983b0f840384c1b81c6210a60cc5230399305e4db86b6982b0d544064c1391e217aa608c2770e91303e27e8b3a981b068c59d4c0b91de2cea604c5e31675301e1388b3a980b1a542c64c0396760ff42fd4c019676022c2fd4add95ba2cea5ffc53716752ff60ee8b3a97f70e4c59d4bf9803a2cea5fbc9a916752fd63538b3a97e713c459d4bf1832e2cea5f7c2a516752fb659d876d16792fae59d845116792fa659d80df16792f9e59d883f16792f9659d81cb16792f8e59d837d16792f8659d800f16792f7e59d86b516792f7659d835316792f6e59d880b16792f6659d84ff16792f5e59d87210bf52f5659d84070bf52f4e34a806a97a3243c59d4bcf8c0a2cea5e6c2a116752f2e34a887497931a542ad4bc78d2a0eb25e2c695093a0dc25e1c6cf16792f061d88b3c977f25f459e4bbd8cfa2cf25ddc32116792ee659e80230529292e5258b3c976f2cf43568294976b) (ReplayFast.packedGroup 6 0x27c0f9859708320d2412488f71a1e18c423d8b170b120bec1d086450f7614a46008ab1141a31fc1198a99152e374c5af86f7006218ec277853501121a3c55b8dc7062a0c0c4368b2f05a233fc2848961132a1c5c42c88010832027c12488f71a1e18c423d8409162e162417d84c70c8a1eec35f8ab115c62b7c54c8a97186a2b1c5108ac5158e30d45af86f7006218ec277853501121a3c55b8dc7062a0c0c4368b2f05a233fc2848961132a1c5c42c8801013e07cc2cb834901ee23dc687863108f62c5c44f89590e3a162417d812907420d840f38ab11b1a2d5c63f823315ca2b8c5708adf15322a5c61889150de62d1c20a85c509c6312447f89c90e5620e43b5850f087604f40d8805108e6333c65485bf0e3617dc1658999125e182c5ac857d12f6031c2498be7186614e41ca840501d233da5f3c7d117ca3024101809d16ba13943be846519322f9c4a884cf0f3604c46a14a2182a6058c5848a21161230d40f985971a1e11ec63f823315c62b7c54c8a9714f2105441c85c50ed6138c28788ff087604f40d88051199e32a42df811f0bee0b2c6c7860b16b225ec2498dc9186a16846848c330a720e5420288d501d2019432f87530f5a27326e4c879185a05046e4853894431cac62487f90b8a23fc365841517722f0441c8b7114ee21e4616814100ca06c42968ca90a721aa451085f69ba7372c6e68dd316be1bdc018863b09de14d4044868f156e371c18a830311ee21b459782d11a1e11ec62485c5082a06c467f850912c2265438b88591002027c0f9859710721dac287843b027a01442df82cb18fe08cc5ac897b0aba333c54b8a99023e363c5dc84090ff21b2c4b688a90c622c5c2c482fb0c8a28345718adf168e2a9c58481fd0f5e29dc3328dbd16e2197c3b28b971b2a29140274dd38e5629e420a88390b8a1dac271850f11fe10ec09e81b100a2333c65485bf023e17dc1658d8f0c162d644bd84931b9e197c5518dd301d237426e9cae515be007c1ca8c2d186634245f681529ba307545e687529b9f1dd446a801e9b9b2d7c37b80310c7613bc29a80890d1e2adc6e38315060621b459782d119fe14244b089950e2e2164400809f03e6165c12488f71a1e11ec58b858905f60e842948c011562283463f8ae515be2a6454b86490fc6126420a81530b8a2fb45e884e3189230cc47f872b107206c46678ca9023e17dc6c7860b13561dd40ea8aa30cbd372e5718adf0de62a9c58481fc9b9314b40324d0995c22b7c684852d10a6019404e80850ad934265708adf0a720e5420288d501d20194105865f063a1d4a5a3cb5f0dee00c431d8ab71b8e0c544368b2f05a233fc2848961132a1c5c42c83490de6200404f81f3115213bc29a80890d1e0c0c47b8d0f0c6211ec2048ab115322a5c53c8bb914ee1cac41c8c490ff217144b686cb1b7a2dc43b28b9714722d1c0d8804f143e34226e3cab114f610545af86f7006218ec277853501121a3c53e88390e56371c62488f70b8a11ec6874dc7956e2ad455987bd0606265418a8717140a06c442c85f71002027c6544dc595c62b846e1cc2b0a7937066188ae515be04b460487d09b7f2a8c55b8bd5182636fc20589a110421afc4df82fb12b216242a18adb16362c5a6dfc4651af3306c5ea8c131af220826decbb9064e02745dd8649192936ee3038366989b29f453d8c4c9b7330744574b4d969a0a226dbca9d153e16a26dacc17048d36ce5db80fd147208626d8cc4309be298434c4b4181fe0d3c20f811f15822ce45a04d5994722edc1dd8777043235641f54daf98862e6c5ca899c9b5b28341044d7392e635ca6d5c71517c624a26d4c71b133215f406388fd01ba165c454876b0eca143c5d58cd69b4f25ec2cf4da592761bbc5194da3809a0f1c6224da180f2367e2c184ac9b3b1ef44ca4d9b8e2e21626ccca2704352cc659882dc9b2f1a540fc4d958eea2d52653c09f0e2e329a6c9c485172a18da6bbcc1b1aed31965848c649b2327f45018b5501fe1c6c4cc857d018e23f406e88389b1f00d42648165169e0ebc4b24b658b4e11841ae80bf042605f4161801b0ba621c43d1872f053e1a945b2846b0a1216dc32d83c29b1b039c22b88451126272c5964c4d989a362e6ae8c4e9b131c1c1e24d878a1e32ee65d85be96ab0d3c4a687390d622d52532cc1b144e29926c2cc1b144e07c45d9821a99ff0b7467f8b649b0729c40754b5d95ba308440e4c5195c62b7c587860f0f5d2d865b08c5105b92d7e64681b096732b0455f8abd156e0d3c59c8b5f11620a245a7873916ba25926c0c055172e1fd259bcb1516262cbe12a8b2f18922cda6bfcc13022a1dd43f84cb381ba32ca6bec49706f535ee4f486110fe135e662e88289aef1f7c5a14b3f9496308451c8baf167d35d660d87df1ad935be6108bb71add35ce38f845a9ae31e742ff810e9adf211c5d6857a9adb2f544148c5d139935ae6b08c5f139931f61bc8c7d139935a66098a3b0aaa05fa6b3c8a90ec9359612a86309ac72b7409b881c9ac32b7c570820a9abf06144994ccd98422b7440e4b73862a334c109817d0586006c2e9887116e61cbc5b58ccc9abb2c445a4c41516920b726adc3c51ab31c1c1834d57830234e2623c473188e17da6aacb631379354e00c8601131932de4368563196e10a266bc43b19ae0d8a6a8c72f0225))) (q (q (ReplayFast.packedGroup 6 0x2d3c2ae8b55059606c259ccc1d0f4d2d163328aa513992cb660e8488996732cc37b883903e6154c2cb8b2d168a1dac119811f0a1e2ce421d8cd90361361e5848878968b20e45a2876b1b0e1e3a6e5c9bd18930dac3984a218722098a6b7c85d147235ba654c4bf10b21b8438b4a1b95662ad44e68d6b0d7e344e5e283890f6d2dc661581009b1b0aac6c64d5f8eaa1f141e58d5e9987006c6e9c2c3166f05f4680c21319a7334c05f835d1a020b4459b84611ba6169a5b3c35d086d32ce41c8cb3168134ee3478ccf81122d6629a8d8f89de2dce31d8d0a96cb05644ecc9d916ca31345b94dd3989a0c524ecccb716c9342e01886f716bd323664686f70aa62a6414f4b5796ae06c2646cc8d03612cb663f829e98ab31546858b2c98ab2a5c14f4b579b1a11cc5ab4b2d991a06c25a5cb4b165936466a38d910ab9351e6a38c5513b227426a3c9d512ca343e6878d47019a23141b84d479a8e20b43fe80cc9a8f000447083709a1f343c6a380010b9a0dc26a3c82d068a0332687c0cd02f60dc26e3cc1d059222ba67fca371836289c4768ba50afd2d3e63f823315322a5c33d897b11622d3c4b24b2f90da2cbc1688cff0a122d7c37b80310c7613bc29a80890d1e31fc1198ab7162e162417d8dc7062a0c0c47b8d0f08f618c44b089950e2e092442c8801013e10640f985971a8e374c6c788390ed6143c21d813d00a216fc0d882cb16b225ec667849306de051410f8839130a3744340852906c207cc2cb876b0a1e10ec09e805111a21c6c4cc857d018e208c69d886d15e22d9c36983f907420db4320809d19860d845fb8b5d049a0e1c0e38b7107f20db45798af117aa306c5a1851312f233f25b8c363144e23b451b857e99871d4c6618ae515be2dc45df82b709be026c6894b7182a603945f68bd1097230cc1da8ba109be1ca40324cc386c62f546618ab115322a5c5b882b716fa1e740878a1b0bee32a40d84b71980228345728adf02a603945f68bd1076a07545518bc89987330c5798af115ca2b7c61d892716e2054c07283b517d9363e6e98b5f0dee00c431d84ef0a6a02243478ab71b8e0c5418188f71a1e11ec6a386cb06de20ac4b6886d165e0b4467f850912c2265438b88591002027c0f988a90b2e10641a480f7049218c45788b670da62c5c2c482fb074219144648ab11b1a2d5c63f823315322a5c3b28bb71b1e2d7c0f988a90eca343c23d886d15e22d9c3698a211a1e11ec62485c5082a2edc6e587711b9a29dc3794dcb9a1e11ec62485c5082a2b9456f8dcb14ee2b1c542842b02a6373c5f6809d18662ebc6d84a219892171420a82dd073a1d0c5db8ae515be1e845388a471b9a28845428ce90856054c6e78bed013a30cc1da8baf09be24fc0324ce98f422b8c56f86f31a2a30b43f98ce90db6089a6c7c72b05ba20e41ce876b0e86143c21d813d036201442398ccf195216fc08f85f70596363c2388b5912f6124c6d98b9f1b522eb45d78753013a2b145d787eb01392b165e682f90f42189452387df0792116432f4dd19b1a2d5c23981b096e32efc15b84de99fb30ec4934d3b98022e7c340809d1752071c1268d3a9b9b30d40728c951782054a6a3cd47081131965718adf18c928866248ac70b8a10545388d129ba72d7c37b80310c7613bc29a80890d1e2adc6e38315060621b459782d119fe14244b089950e2e21641a4824911ee343c23d8af116ce1b4c58b858905f604a41d0864515c62b7c6e9887f144230d46e686f31a2a2a9c61681fd146a373c3d9841519fa1712510cdd316be1bdc018863b09de14d4044868f156e371c18a830310da2cbc1688cff0a1225844ca871710b20d2412488f71a1e11ec2048af116ce1b4c5108b71156e2c5c2c482fb0252374c36a887f17f22d7c37b80310c7613bc29a80890d1e371c18a830310da2cbc1688cff0a1225844ca871710b2200404f81f30b2e23dc687847b15e22d9c3698361156236345ab8a99152e29e420a82dd107217141ce84e30e8627243d081b108e632a438d85f71332182c2be80c7077624bc3cd8b5d0bbe32625b8c72b18921fe42e2882b0d9610545dc82dd073a1d0c3d08a71192a2f040a989150de6170c61f8a3d14e6263c6744cfd89c63124415872b05ba0e743a18cfc9b9f2b9456f815317a2302425c4a219ba62d7c37b80310c762adc6e3831510da2cbc1688cff0a1225844ca871710b20d24277853504920224347830311ee343c23d8af116ce1b4c58b858905f60e843228ae315be28846e98b5f0dee00c431d84ef0a6a02243478ab71b8e0c54181886d165e0b4467f850912c2265438b88591002027c12488f71a1e11ec2048b170b120bec1d0852915ca2b7c6e7872b18921fe42e286cb082a2ee453b8dd116e128863798d15154e30b40fe8a35158e1cac53c841505ba17141ce84e30e8620ac67ec7a1147a33f2563c40915ca2b7c62487f90b8a1b2c20a8bb9192a37465d08bc102a62f4425c4dcf83e6165c687847b10da2bc45b386d318022ac45068c7f04662a6454b8a79082a0b7441c85c5073a1dac27187430a1e23fc3d0843b0b8604f40d88051199e32a42df811f0bee0b2c6c7860b16b2373c29c801f12f6197c04c8493154637426e9cb5f0dee00c431d84ef0a6a02243478ab71b8e0c54181886d165e0b4467f850912c2265438b88591002) (ReplayFast.packedGroup 6 0xa42797cc1b17aa144a796cc3515ce08c2795cc3515ce058a614cae318522bb43a74f2995c630a4576827c9e4f013425388930cf6326a5e9cb850b2a2f4a602cc2315be3012792ca3511861c4a6a1ca570276229c6a14f2394ae125c2c98d429e43295c1b5822b1a853c7e52b87970dea350a78eca5707b6350a78dca5702ae350a5b2c839038e2d9430386c09b7720e45b28dba997f0d8c65f83cb09b52d4e1b18b53018e15f2673c1b119ce17da623cc470361357e6af81b09e3306c4165834e9e2f06c423984f89aa30a243a985dd09252d4614487530e722d42656c2890bba047a6a5cd4b05b92d9e1d38315195a2d9a657ccaf074d32d665a83a6999f0c5425f8ccf12c2011a672c31508c22d9a66accd5062934ee69d83030629363e0a982271b1e232c07b4b5996b209240a94d0182a634046724b37966e189c1134d41844e35046c74dd3853e1bcc6e983911aa1330e14f8065198623940894cd1853e33440894f15804a17da6b2cd650139334e6698575097d3c4e37084be94431bcc0328dd314413c4637980651a16269c20c4d2f8de6269c04f4b7396e60d243794cf980ca33e46854b3390da1e84599856299c3338443649d993b234ba787c70712fe1fa25bbc70708c62dda786c70707d53c2e38387c69e13160c0788b769e0f160c10e4f058b06260a781c5830d153c062c180669dff160c12f4b1782761f3c58b4af58276147c57a4d1f8276347a56dc13b08fa2b6a77ec13b0c953bee24b810715b52f1624b874d17893be624b85b49def125c4e04ef5892e2052779c49708393bc624b842297df0dac0378bee9ddf0dac05c8bc49ddb0dac19d4eeb86d60912774c36b10213b9e1b582609dcb0dac0554e3b818623a471d4a338186052c5194dad81860bf46d64ee38186259a770c0c30cc53b7e06181929dbb030c10a4a7f925a20c453f4edb925a22845194c95925a12ec64a4ed9925a08da76bc92d12ed3b5649681429da724b43304ed1925a0c22767c5190f2a2b6a561c5190a0e2b0a766c519034e2f12765c51913013b261c48589162d38d61c483231c693b1e1c4875115853b161c481d29d870e240cd4ec1871212ca75fc389082d365631a82d91b29383631a858f1c193af631a83591bb5282e31a824114153aee31a83250fd13ae631a83509d6f18d44444eb58c6a0f62759c63509893ac631a852e9d5f162c1bb8a7e973b162c0088b9c9d5b162c2d88a0a93af162c31989d69d57162c1128c949d53162c4428dac9d4f162c4278b769d4b162c3ae4ea38b1619fa750c58b02653a7e2c5890a9d3b1d4c13482ea9d371d4c20f84929d331d4c4a68b509b4f259432f83af02c936364b2865f1b4e363274bc797113e2c5a74ac79700162bd2749c79712222fba748c7970a862b6a747c79705022b0a746c7970ca22f12745c7970fb93a263cb81a89d0f09746ca4e85881e3652741c9c91b293a063e98c949cff053c64a4e7d8d96325273dc4b5146539e61c08dda9cef226c6ed4e75825e36b2739c49f1b5939c63dc8dac9cdf15ac6d64e6d8b0a36b2735c8c1141539a601c87e89ccf015c5bb4e6582922c5a731c30f162d398625b8b169cbf20ec57a4e5d87be2fba72dc86515b539660d58ac29caf17d45614e5591ea2b0a729c5ed17893946400809e9a5b107c08f4b5393322d4a5a5c4c91695326e4588b4b87ce2d2a618cc31193535ae6138d6a9907306c6414c7b982631ea6d4cc1b1b51354e6138d5298ef304c63b4dcd977e37326b8cc171ae135ee6098d7a991f304c6474d83987e360a6a6cc171a9930ae6158d2c9c9f30ac1664e4d985611d2725cc2b0f21392660b893c9c8f30cc13c4e45982623ea721cc130bf1390660988209c7f28d44454e3d9876188a71dcb9f015138e661985aa9c6f307408b4e35941e1f9a719cc130fe138c660e85569c5f305c3ce4e2d9886137a715cc31097138a660081d49c4f310c3ab4e2598621f42711cc310299388661883109c3f305c1fd4e1d982e021a70dcc2707713866613898c9c2f309c1054e15984e0102709cc170c493846613856c9c1f310c4ce4e0d94b21bc2705cc1d02c1382661c89aa9c0f305c0874e059872077a701cc390a71380661c83949bff30c40df4dfd98860cda6fdcc430d3137e661380829bef309c1fb4df5984e24926f9cc27048537c65d088089bdf30ac2134ded987e03aa6f5cc3f0a4d37a661c86a89bcf30e400f4de59826092a6f1cc270b65378661f87769bbf295c40f4ddd982623326edca0f1025376660984d89baf304c2dc4dd5982605fa6caca830f3536f661688249a1330ac1374dc998561d026a1cbd700d133de61386d897cf30fc01b4b47982606d266ccbb719b12ee65748c370e6d36ce6108db29b5b292c6d64d999836366269ccbf71a7134de6138d369ac3309c6b04d639842358a694c32b1a512cee60e8b3a9687306c5a14b5b98422d6a5f6cc3117d936ae60b8daa97a72aa45e94b77970e2dda64acbb9192936066218d809b27305c6c94c93987e324a639cadd18e5361651b84fb1b09355e5fb8d569a1f343c1e34ac59856250c45281e30bc136a65138bb1133533a60a988cb10b1373e24b85c0958f29cc47c871f07d9373661888f908ce271266ccc21009d31ae6358d149b832f3c6e04c9b95ca2b7c5fb8d39179e0de464d84b896ab)) (q (ReplayFast.packedGroup 6 0xd0478950679a2a34ba832c42b20c72f0473e506196f227c4736505f94ee39f25f5cae515be002435d8efb18c22fa45f58e24a0bb2ec40a28a3714c9416e5bd8216a0b32e5473650579e8a28fc6928cd6a07f25b458a8b13207d415658a8b131a96414e8258c529f2b2d3c8278c56a0a3414455e8f9519a941465a78c571a4a32ec827cce713f23f32826cd231aca412e53c8c4ea09326c46a88e9b208f27e478a5045946e36a2821ca431bd541064f889551cd940fe81f8a391e8540fe4b68a3901fa3d146278b97172a312c81ec0b51cda40be5188e7ca07728e442e8f42a073313c6254a25990228946f35037969e3c645aa8e9b1ee62dac1e18ccb18662d7c079891d00f640dc81c8cc903e628e46b35037a01232d45af8dd115ca2b7c81b8b5f19be345c4b6903b19be345c4b6814516d60f0c6658dd115c22b9456f8e51199233a45f6886719c640bc24886791c2230ec6d48cd71ade3f9a817ce5119be345c4158ccb15c22b7c6b08e1b095e10f41e78c3b205e34ba81dc1f31ade359a81bcd2b19aa40547ec8d111b362fb4728886703e6338c2cb8d671a4a2eb48189033187636a466b88571aca138c4b68f44a0732dac1e18b5f15ca2b7c81c8d2b19be2cc481b903305fe31845f68ce91ca207cc51c8d66a0733dcc5af8cd51b3639440f98a391acd40de6e88857071e3fdc599503595c62b7c58487aea0672b8456f8e1b09223842818cd9f0f823d12817cb331a4e29cc36d8caaa05b04546eb502b9a4a165c0f98e511b363354814ca4f149a379a813ccf51e6140968048cb5166a4072811ca45141a2d5408a885d1e860c1c6c48dd6a043337c68b896d0dd629147a188dd1bad407e80e896d147221747a1501d956e345c66f8d251a56329e2cb8cd5194e07ca80dccbb1e31406654c8c7f1697369c4e789d313aa2d2a80bcf191a4a32ea80acb6b07862d7c5ac8ce91f5f3ebc66a5013947604546eb5011947604546ee500f8b5a2cba806ca43082637aa805cb4f1ba232ec66b8f191486104c6d48e9aa0132d7c6ce8d3b1b363eba803cae515be303471550058a1a399a801cddf137e390265acaf11969400652a8cae9fff094c7974ffd961a01847914ffb95762ae47464ff9989a169a7fbca43148e3f9c66b4ff58c9239f27f9c6eb147639ec3cc8dd49fe326cc7054fef956a2acc5e24f6d9d363db45a84fed91ae3cba7d0ca3d1f413fae4ff8a0519ce2d327f4c3991e793f9e4ec8d249ec72fec3ef8ad9139a003463c8f3115ee319c58d88b71ec53b2655e8ec89fcb2e2c1b5827501653f8e5898e549fc3196c52a8b67195e32dc2d34fdf86de20ac7dd867114e236046ae8fdd85de313a7edc5f317cd3f6667c8d9b0cb633541e18cb319963322685cce716992dd65ba8d0a9faf34446704fd58c1638027e9cbad1c0d3f465d58f3e9f9f068479f4fcd9e32321a7e5cf15190d3f1e78c8fc69f93311c78b89f916993f1e5a88fc11d313f1669689b11e2a27e46564fc3939e274c7934fc193f2339a69dcd9d1a76366c7dfce5119653ef64358b889f77263c3388de09f7325b453b8649099639f45cb8f449f6f2f0c5c44b8393de2e0c7334fb59b3635045b981e319f13ece0478e449a93138c6a44fb1990a32c27d7ce511f2d32d66708cb49f5b25b42718ee3189635945dd8e809f5729546574fa9801a2d8c35f8ebf1f4f2f345588fa59b6a3df47c94cb594aa32d259acb351a213e8e6978fa1931e35ca7cdcf19140a27fc7cd4f9f9d3635445588f149ef7294c5268f7b1a5d3e765268a4f1c053e6e74c8b511562339a7ccca05188e27fc5588f1716993e5e0f98d0d0b2e3e5665e8f729f272f347094f9193fe2d347c28a051e2a321c5a78cd119ce165c65e4f8f997633447c14f8d95522aac6da4f8b94fa29ec7c4cd651a462c446274a9593b2349465d8a0513fe315c7b8cf7119cd36366c68a950cbe19ec0b24a95952a27427c3cf1516a13e166dd8d5e9f07165c6924f8197ea3cca7bfcab11e2a3a6c5e68db51c263df64a08f589ef705a451888b49ef321447264f778c2e10946c04f7597ea094c1268f3318b22d727b9ca0513fe2d527b8cf191562321a59aca7d14f6138c59a4f6f9ede281c50289ff1e32339c55d8ab9156227446438c8a9edf281c4ff8c57169a3db655a8ab3191627427b5caa50d2e2732650ca57184e3282622c04d18892dbe60b8b6e9adb306c6b64d21984e295c6904c9b809a129c4498965075e326a5a5c04d094e224c32f8035169535d65fd8d749ed32edc61083990af535ce61f8a731ae538a65068519056238a27b3cb8b0c6a00f43414df18f2e1acc6f84e3f8f2e128c71f4f658f2e1d140594ddf941a1e5c4258e2897132e240dc8dde9ec7196471f4f618bce02ca7afca0d0ef238a27aeca0d01da38a27adca0d08be38a2651ca27147e328a7accaab182a04427abcc4103153d565138c1b07993d4e5138c1b0dcd3d465138c1b133532065238c2119013d3e61180d69e9b308c28e4ced94a633b26a2ca531a893d2e61a8ae70b3927d660a89f510653d2660a89f50ebd3d1e5db8c210dc93d165db8c21009d3d0e5db8c2107913d065138c1b13353cfe5138c1b0afd3cf65db8c2104313cee5db8c210af53ce660c86e89e6f30f41c14f35986e2ba42ec4f3397aa306c4144c9d98363272798cc1b17aa) (ReplayFast.packedGroup 6 0x331461a860f18a629c4888513b947a34ac66f8d171056352c88d80fd0322313c6c18d5ca27328346958cdf1a2e1bac7f38cbb1e3234b48099018a26f2dcc665807b0c2e214c74d8f1119d22fdc18e8d4ca05f1ecc67451239a56165c6928cbb1e32337c68b896d1a9637446588b5f169e359c8988a392236432c8918399173e2e545d58fcd1f2a325c66b8e9b20da18b412987df1cda27cc6bc51359a56337c68b896d0dd6352c89a8d2b19be345c3758b4f18ae2ac48108fe719763c646738d2d203228ec8165135a26a440c80d89d91472446c836912301fa2e5c5ca8c4f1cda40bc6ae51359a56337c68b86eb20fa26c45a78fcd195a32ec80c8fe71476446c46e8dd6a0432ac46958cdf1a2e25b483e903b1e2a34b48109018a26730d46f35131941a34ac66f8d1712da2d7c2cb8d671a4a40ec897ccbb16a943ee51b8f5099f32a8c5588d2b19be345c47f8b4f18ae394467c81f30b2e349465d8f1919ce3f54619807b21f544b61368bd11c5144ae5e889152252445284bd097186601ec30b8e9b19920c7421e8a1aa25338a4240512795462d3c29680f3199243ee87d8e9aa24b34ac66f8d4b1a2e28e488d912301fa2e5c6278d5d0c92417a681cd2b196e2dac1e18ccb19be345c47f8ae515be3704598911718a630347128c331102340c2028cc8a24734ac66f8d1712da28e47a251219a56337c68b882b0b8628f4539898f1bd9447e6368f5ea23b0a9c702511b9a56337c68b896d1e85446678a8d2ca22f192453b9110a22b2b9456f8bd11812389280fcab11a56337c68b896d1a96313483e901f14723c547a18d2d01fa40646278fb91ab9444e6958cdf1a2e1bac78c8d2d20322d544f588d52021441e8838d4aa2232eec73e510f962e042a886ca730bd22eec73e510b99763eba884ca392129441e15c823d20a544068808d4aa20b370459850e7a1ce325a85fc9f1217d440e80c8a3b20e341c480c51019176247c8294b6d96da27327e8ca390fbe32fc5d58fd1012e3cea87fca731a56337c68b882b147a3eea876c71f21d943f66958cdf1a2e05140169044a1f70c7450d4fa39a562ccc51e8cb716d60f0c6658cdf1a2e20ac7d150f990560514655825b1ea543de7f28beea1eb0c746b550f3a0ee023c0c38c671c8943c66a583f109a6414a877cf3b11ba38ca876cd2b19be345c4158ded14be37aa875cef11eb543a61f884d3165d439e67f8cd6a1cb28ec871c1151c6543863238d80a1bf34942cb81f31ca2366c66a8b13162a40e2862cbfd2189437605a8a711cf9362e2578b469f7f35046938fbe952725b48208b9b172a3d147a38a2d15263fd67fa8d8aa1b72eec7164a2389c238245118d92a1b301f40ba83272099426e5018a01215a364c5bd909aa15310f45fa90a8a1af280c500821f213e428410b50a98cf242a286ad05521213ebe78c8e9a9a83196c1e18b5f1a82349c7d750d3961e2cba868c1391da618a47048de90c16433e3248d3ea19b411465f507795c22b8c0479076a19728e45d68f449b0f2a945718adf0cca361a864c2a71c11425e7048de90c16425a765c1751d2d431e6168a3b1b362dcc4ff9009196a37445708ae315be431c68b87f7126e1a6c7ec8d4119d6392c58485f3030e1c744698ecb18ea331c43c8fdb15a230ec29985a919ae30645d590311b31431e3758a3b13d238cc4b68a3b11ba3d0a862c857204d430e4f489fd13f630442aa8c2b042e30d45bf8e6ca1832d3c78c8b5520263a6c0248edd1dfe02346c98a231c1134767278d1d1a2942fe5c087471cd942f62aa8d7aa17737046b250b9893234ca858cab7216142de6ad903aa0a32d3c7b98fcd156e335254acb5f169e27646b38a9503e639446cd8cd5156e414285ad07f211e3492859d07d136234b46568f19156e2ac465d8f152163281484850af9a4e11dc66450ad9762381a855cb792081316662c8ffea15314cc813d0271a6d429e2f983351c99429651d8ccb1a2e05145af8dd11ace3f9c0f98e51199234bc8338d2716121cf42f98cc717ce30ec1c785331662335c851cbb31e81372e6e58e30a1432dec4f79004a13f06b46c95013a0262d5284ec1db1ffd426e0d68216a1333f9c65d50799ca234ac65b8b6b0786332c6dd8cdf1a2e41042028b81199233a44409078a0db02d46ae906d189d425e62786491ab942565d78f44a1272af4848ccd51a4a423e6cd908f0b2d422e32d83c3199630b47288d9b19aa235449b869b2116349a847ce5103e5406e6968d25203542166e88ae115be385c70889791876421282cc96d148a27a482c8f44a11b19146388e4a9a37346c5f6508ba01232d45708ae315ce2ba482a906719d619142f98c711c9d320e4bc8c82a1132b6c39e508795c62b7c68a8b72a10b335c5d58f40a1071bac52289eb022a38ca833cae315be419a83cccdf201232d46888cbb20ea25b48408b5b1e8a2ccc51f8cbf17f625e483c5081973e2ebc5d58b31197e215c4bc8a2aa0ff313465b8cd4a0fb36ec6af507b99aa366a83cc533145541de2f98e4c94572b8456f90271c35376636d8dec9baf375c5158dd8a0eb402465a8d17166a337c6928d2b0b2e07cc7288d9b19aa41ce5898b151a9141a67288d9b17f60f0c6658c3309020e846608cdb1c3a2da44bc9068a0e327a46f2506f94e632aa836ca3920d703f47a150699992)))) (q (q (q (ReplayFast.packedGroup 6 0x2ccc8928c2d0d3618bc87e90191b1e44fc6938e5103e6165c6928cbb1f9a3e54896862d18a62c6c63b4d8f9a56337c89c8ecf1666448c5988cf9224a1a6c89b90fd203218bc6168a3d196e2dac1e18ccb1a2e352c5a78d2f16e607cc69385971a4a32ec78c8fcd1f2a44b40c08c53163a2c6c58c8d8f13e63f7c5a78b8116f233a46188e9a9fbf39b40528fde9b1f023c56e8ae115c6391435f81c918e231b47268c730d3e2f865f08adaa1fb34ac66f912316623b3c5999125185a32dc5b583c3199636ec68b907d13622b8c56f8d2d195a406c78c89f90b2e3c540f981811a5e44b46298b1d1a2a09b46988d5716ba3a745fa90fd197d44b65dd90dc9d9f352c0ba807d20a544de89c8cf91a56337c8918b3115ba32dc5b583c31a2e2b8c56f911116664494616869b0c5e44d46969019154644dc89f8ecf15c62b7c5388bbb1cfa30d43d98d15225a363a767cc53163a2c6c68a8c7704da0cfc7148be91d9d44de695913922222ccc66f9123166233e4892869b185a18bc89a8d2d20322a8c68b88ff196e2dac1e18b4f15c22b8c5b98d27011e391435f89bf001a07246388b6318da393472591370efa30dc7008b5d186a2f8c6ef5135a2222ccc5588cdf22462cc465b8b6b0786332c6a58d1720fa2b8c56f8f191e2a32ec692859703e639446978d27154e44d45708ae315be2a045388bbb165e39f45928b27186a347289acd5d18a6313c58e83bb0c1624bc68a8e8304da25446988e2916ca2f8c89dc24d16b944966958cdf1a2e20ac6a5912514e235746948c4ea24b28f46958cdf1a2e20ac7dd4cf99a56337c89c91231662345c4158d4b201232d46888cf91a2e05d489290d899f32ccc2e191171aba34a462751239a9618642d69052a24b445c629500f8c32403a888c17500fa2cba89ccd2b196e2dac1e18ccb22724444892912303e639446978cdb166633e48928d2b2272444465b8b6b0786332c89181f31a5e336c5998a3d1ca2337c68b882b22763f9c65d8f950c5a340c89f8c771a4e28d46ec4d039ca234ac65b8b6b0786332c66f8d1710561a5c2578d2719921b6c4b98c9299b734ac65b8a99152e361c3328b0904da31dc3168ac2a24b449466d84050fc630b488891391a5632dc5b583c31996337c68b8b5f169e359c7f381f3197639446648f191f9a410485f9061170a33a474d88811a060c744338ce31ac1336e89291391a56337c68b88ff196e2dac1e18b5f169e359c7f381f31976394478c8fcd1f2a366c8208955217e2e145bc8de91bce33a474d8c33186e0b546818f1307420c5c66d8b68a22344e46958cb716d60f0c6658cdf1a2e25b46dd907d136244440f99135210244d48a09139222207cc6958cdf1a2e25b46a590c319763f9c51c910922362cc407e877f189d430e6958cb716d60f0c6658d2f1ca2337c68b86eb169e3c647e68d2d203228ec49b89e91a4e430c719508196661a6c2709019199234b4656901b1e322764865910916b63a74598864f2101450689c911103e634ac66f8d1720fa26c48a088d50fc640646968cad20f2406a8a0d1391a56337c68b896d1a9641f44d8914119763f9c5498cad2032291484a8fb91662314c3868ff4a28344e488881f31ca2366c6958cdf1a2e23fc3758cb716d60f0c5a78dd11e323f347ca8d2d228241044aa90bf20c241c480c8fe7170a37a46f38ce91d36290461b82d51a06335c789831720d13fd67fa8b32a27334ac65b8b6b0786332c89c9097226207cc7288d2f219234ac65b8b6b0786332c84b913103e634bc89c8aa31802337c68b896d028a37446c3914716121994136873d166231dc6639109056a0cfc7f38be71d9e30ec5ea90a319ad432659990c919f330b4317913f1a4d428e51b90a2a12f44e45518d2b196e2dac1e18cdf1a96345c84b8c2d0b861f8c202853f1666451c59891171aba313c67c90f31a4d425e89c8aa3156234ac65b8b6b0786332c66f8d1711fe352c5a78c572262448489281f316663f9c8a38cbb16623c6484b8ce6a2732ac46958cdf1a2e25b483e9139211a44e46168d2b196e2dac1e18ccb222644c40f98d2f154e394466f8d1712da2b845718adf1612451c43c8b310c8a44246388fe719763c6469690190fee24dc8528d2707ca17cc5978b271c9d44e68109138a227444c65d901f1fcd45262388c4ea28f1c343bf8b2ea227283488950799e3241844ec90791d392a463b78c4e9feb29cc6958cdf1a96345c415896d148e446c7a28ded172e2a447fa51458c1e401a8a1c76f1c112a4e47f89551526379a8a0cd2b19be345c5a78d2d190e40644aa9058a27f2a946958cb715c22b8c0478c771c8a2c3c35f8c671cc644f6638906d90323932857cccb215e3942888cd2b19be345c4b68d4b16be2d3c2cb8d671a4a32ec888906d1f9944466958cdf1a2e2d7c5a785971ace349480d8cbb203241647e6508d96661a6c80c8d2d1e323c5465d903b1fcd449e6be8e40a25720646e250c99546283489d8d2b196e2dac1e18ccb19be2d3c8918fe703e632ec7288d2f1e322d548648c3322562cc403d86171d36332418e9126a19334ac66f8d1711fe32dc5b583c315c22b8c56f8de91c12432461a8c371a4e1a5c047908ca24f12bc6b5508da11a3452895ce511546332c619912b19d214b489384af199133167288d1715ca30cc30b885319d2) (ReplayFast.packedGroup 6 0x40744b68fdf157a36ec8149009196a34445a790231f9a32ec83a896d16d244e47ef8dbb20f62a5451c907d136218b455290cb1e8a35445cf8ba317562d946318cbea05340648148c2d0d361fdc49b8ceb158a350458485bd0be639344698cc71fb614cc87a8cbea05344e465d907511fe40a484950f597563d12631c253210b1f7c6bc4c319bda28c46ee507b8cb60f0c6658d2f196641ea81bc7a50db637225b4d02322722a548048cb5169e34445b49139152a40dc53985c318612da62718b3520ea32ec7e68f9512aa2af45b48c2d080a2b144f88cbb1e32402465a8d1122722d3c5728adf147239bc18384a91dc63c2c7548b9b170a2e045bc8fd1202a3a6c6258c0d110242146318e2496d325548048cb51a2241d465d8f19166a138c7378abd12aa27c489c8b4f15ca2b7c2548ed31dc63aa43148b9b170a2e045bc8de71bd2405474d8c3705aa30cc66783171fa22da4625861d181a3184712509d99622e7c5d78ba31756359464b909d19ad29168419019148a4522737c9f114723d147a18b97172a03f46d68e6f1a7e3f4653b8e80a2931b8c4cb8ed322923aa281bc96d22722a5451c903720822e547a25037a27225b48048cb5204641f44d88b4f1f9a32b465d901d19d63f7c55e9037185a2354202853f20322b146a08931169e408c7e68dbb20ee061c6338fd0a06f25b47ef8b4f20463f3465d88ff2272424c5278a4d1bcd281e50390929fbf2d3c8118c8722722a5483e903b1e2939c67698e70a2932e547a250d1a0ba35427e8c96d028a408c89c8a9520fa26c45a78e431fa219e46a8905d197d44de33c8ac496ab2af45aa51298e8e2e047544d8f923e22ec6a44b559ee6424263dc30b154a2b8c56f862d18f6391435f891f1d9144be48f88bb2071294e32d83c31996294c7284e0195c22b7c700501d96c2435262ecc5d1e652fa65039090994f41f44d88cad203627fc653502b969e3c647e68d2d2205420e80c8a4520e1408e89c8a952046420c55b907b154e28348598ae115c640ac616869b0c5e406489e8d40a057420c89c8ab720f62a9c51c8ab1141a402465a8b4f18ae2b84571902b17d22cd480e8cbb19ce280c81d8139060e3adc75c8f0d1a8a451c6a08697011e31dc7228a350d7e37b46388c3d1c9944f60478c771c8a2c3c35f913d165d451e15386db01423722841d139156e41ec5538a39141a42cc8048cb515c62b7c6889083185a451c68b896d22722d84897514799d62c2443c91470e7a331c5aa896d060e1f042718b35203a3c2c7838d65175e363c6168dd10fee24dc5628d411fb630ec2998f4119ad363e80c8d8f18ee405415a8853177e2f9c61d8e2c96ab28e489c903b1e8a2d545d78cbb1f164242841d009196a344489c8ab720f62a9c5588a0d169e315c81584e31a2e2cd480e8ceb1976451c6738d6520763b4c3148be90cca363c87990151a82214c1538e0897d32ac45a78c57201232d455b8a0d20562cd480e8cbb19ce40ec1838d89227242cc8099018a05744e44b688ff20762d548158cbaa25f40ec86a912ea0f7196c1e18ccb16be34bc5b98f9720f5408e89c8a952046170c5238a731562402465a8b4f17d2315a811d139152a408c89c8a0d2166235480c8ab70a7e420c6a0502395622adc89c8a95201232d45a78c571a22408c894913721a244dc89c8a95204644a45519009196a2ac455b88ff229233ac7ef86651b1e40dc6f49015186614b487a50d189c6345c59a901d1aca33ac65d8baf1fbe363c673901510a62efc6f490d10c523d147a38a2d08e2325453f5083954630b48048cb5210643cc67550f5a1ea2b128a4c96d22722d3c62b8b611a962cc486a9117175e32ec6298f4719ce2c448a45137a2722a548048cb5228e44dc67550c399be2ccc8a38b30a2532a8c8048cb51a222ac489c8b4f18ae44a451c8aa31b762ac45068c0120fa2d3c578814512da3d1481d90cb173e2e8c5d58b551e2a3a6c65d8fd1197e2d945ea82531ada35e4799833f0d923a442678b1b1c7d44a62718d17166a40746758cbb228e3c646738d6520763b4c8688629186601ec30b8e9b158a44a487a5141895e409a840ca471e89347633c8d6a964f2b8456f88971c031ed470b4be998622cd480e8cbb19ce40ec1838f0d131e37b2618ca4712da20ac7a181911bd93dee8588ce6a06f2adc89c8d8f202a3f7c5588a9520fa2d3c10f9037197642c478a8e9b175a2df40798e069b1f2f4448a8d8ea06f23fc3328aa715622adc89c8b4f18ae339c81b8f7b1c093f7e55b9139186a12646c78bd1202940de5a78f191d36283455b9139206e03cc48a90149b1f2a9c8758c64a04744e450690b3152a406446a89eb201232d48118a450dd63792811cb35203a32ec8114ac58cb60f0c6658b5f19923e5c7ec4f7b854e43cc6a05129979a2a8c55b91390b0210f46a08fd9054e185c2968de71aca405461a91291b813eb653b8fac94a7366c66a8a4f140e28245298f7b158a143410b5083985a2adc89c8b6119aa366c72881f30b2e2ac45a78c5721aa32ec6738f191a2e25b450690b31ba232c46b78a3910ba3a6c79d8ba31756325c66b8253210640645518d74a26f345c4b68ab1169e315c5b0913921aa32ec81d8ce699f337443ef8cd7147e2eac5325139969e34ac65b8cdf16d6345c1e1913922462cc467c91371d9e)) (q (ReplayFast.packedGroup 6 0x2af455885bd1d9633ac5b090d519763c647e690471a2d40a689c90c72166406434d9009196a344481486eb218e44e485990190cb60f0c6658ca7218e44e4859901911aa41ec34d8c2d201232d45a78c5715c62b7c55b8aa7221233ac5b08d4b21aa422c66a8cbb03e6366c67385971afe0024778908710f230d41f28915146a418c80a4d7f947635fc08a8a03140205145b48dd11962279c10b8b3b17ea2fc48734b3b8cd22d746b18c1f1932313c00389b3167639da653cf911f2a422c65d81f30b2e3492814d009196a345c83a8ceb197644247ca504793d22af489c869b201232d461688d520f624dc7df85bd1d9633ac5b08cd51b36411c00483611de2373c843906d186a3b248148e6ca08f087c4f48b6903022d3c6ab8b5d1d362e7c5bc8e07014a39b2765cb6915c22b8c2f98e4d0e3a01f476550b39a5a42cc8238f1913fe424c65d50c7a01232d46889139169e2b8457190c7157a2ac46539019152641ec51d902b0dd61a44371899700923b742718d17166a41d475b8ed91dfe023466a8cbb1b363c647e689fd1a8a29fc75b8b4f1562402465a8d1120ea32ec7e689fd1a8a27a455e9139166a33546cd907b16d241c45a78ab1201232d4688907519763f3478c8b6922722b84571911b0012373c8538eb90f4a221c2c88d08a14f3efc2de90a6a0e32b140a0907100123bc4843807d186a35248148ea8a0e32d3c558907519763f3478c8b691aae325474d8b9f21b22de48384a7f99d629fc562909500123bc46e790371f7e16f426e8e4b210e30dc899509596d206045a78d5716ba3a6c5cf8bf916f24254703502ba272431c55e8ab1194e406451d902b1bca44e465d8a072046279c10b85551bad40de75c8a3b0db640dc6c1876f1a7d425603d8d64a053183c814507180f6381a88dcd57192a3a6c5cf8b79123a381a549d139218e2af45588ca72032402465a8d1116d22d3c4f58a930dd6265c76e84e320ea023465d8f191f9a25548948ea9202a2e6c5c28b791d363cb488d84811a62355a549d0c71562402465a8d11152644e48638abd1562329c80c89eb201232d4838901d16aa425489c8abd1562329c80c89eb1b762da40c09119148232fc0ba807d17ea3b24809509599d629246f25071a272431c55e8ab1194e2d3c65d90711f992a4e83a8cbb205541e67558d3ea23745147e88c4a992b358c64a4f2d956230e45b48ae515be355c35d8c611d1637a46198bed1c4a2c7c7964c9582ea3522860cb7f0a1a2ddc739501386c22d7288ccde52031431e8048cb51a2244e483e8b4f208e40648638a3b223244e483d9009196a34445a78c5715c62b7c55b8a0d154e404c5a78c570dd643043758a3b205943066738a3b1bca44e465d8be913c2279c10b85551bad404e2718d17166a41d465d8f1919ce280c80986910dc63adc75c8d45218228ec5b49009196a29fc8888ceaa1832b148848ceb228e3efc26e90c1156e30d41f28915189640545388c94a18334541368e2917a22f3480a90c101e63a6a88ccf95223232ec4f49075190e1bac8168f14a21344445b44a7f8dc63b643488a7f14e234fc1dd8973192529fe3718ed9131e37b2809ccbb141a404a7bfcf751efd32565e08c94945b3c341624f47a136335a522d0d90c2e37a27dfc65b07863efa841c6171c11431e89c9047203227ac8048cb51a222da45a78c5714764464888900f218e28ec4f59139201232d45a78c570dd620ac8088ddd19ce139c65d901d2105431e2718d1720ea35946758cbb14e6339c80886e31db23eea88cd139208e406483e8b4f1f2a32ec83a86eb223240447e54d07877637b2615c52d2029350630b8e0898c7192453b823897d32adc5f44fdf95c22bcc56f8af119c63be47088d6105d238f2841cceb14e637b2836cae115c616f4836503d93fe424a811ca09212541c63759019147641c2823d07d1a5a411c859510397262e4473d5119a0fa27e488c910296d344e45b4907b2046402465a8ae115c640f465d8f95157a420c3168aa51fbe25b468b8c63185a31dc7228b0f16121afc4df8e9719d631c4317906d1a81318e7ef83071e1a25b468b84e322722da483d9083154a408c81e8cbb1f2a18b455e9009196a344454a8a3915c22b8c6319009196a199434b84af19d6350456286db12e6324a631cc771c8a2c3c58486bf189633ac6388d83187a1b6c7268d409fbf44e45b4907b21062a94811903d19763e543168fdf13fe2af466a8d9b1ca207cc2cb8f19152a28e46e88cb1169e432c7a28e9b173e2e8c5d58c9718c6335a841cfdf13fe44e4811903d19763e5455e8cd51e3234b48048cb516d241ec54a8ae115c640648418c2d0d3624dc6a085bd1856420c616903d19763c64696901920463e5455e8fdf201232d4688913916d241ec54a8a39169e2b8c56f896d20b2432c7a18b3f186a02d41798e9b01fa3e2468a90151a0e02ba615cd1719d617cc6158e4d0e3a2c7474b804b1292431a683cd071b81420e7ef903d19763c64696901913d227fc89c8a951472420c52286910dc602d4769906ba0d634fa81ecfdf13fe402465a8d1122722a5451c907512da3d147a18b97172a03f481e90dea0c7345c8318c52a1eb2e4c07e81091b4a2a1c69f5029970240527efd009196a344489c8b6920f62a5451c902320fa26c45a78ae115c63f346568cbb20ea) (ReplayFast.packedGroup 6 0x31247768e411a9a3e4c6da852b067e3cac32789891efa2c445908f571df62f6c5964a239a2e402465a8a2316d22fdc5e68c39218e2a8c55b9009196a344483a8b3509c644e46e886650b0210f464a8fbf158a002435d89bd054e02846be8d0518c23a2c6ef8b63208e30d466b8a37194e30cc70280f90c523ae476890291aca370401f8f2b199e2c4411491091a31329e51b8c3516d22fdc5e68ab709c62b9456f8e1f182a329c88a80731c4a35946258ba1205229dc69b4ca7986a30e489c90151e5614b45888e051a32291407c4a2399d629cc5b490c71546344483a84e3227237445628b83001235f4682904719ae403c87d50519d3641445018a01201232d448e8a2322222da2828cac5087a0f3c6758fbf14e60a9c8539009196a34446b2905100f63b643148e08a12b425474d8ca7143633ac539901300121aec6be8c61139a19e466b8a431fbe426c2088edf1f7202347048de9151e433a653cb4f201232d4688907519763c6484a8e9b1406280468b9139158a2474511911116d13f7e6198ca71fbd3ee646f8ed91bd9404e8639009196a34448538d6500f6374480990d719ad404e04d909b208a3c2c2e54a1ba2222da284acc39218e2a8c68b8b692272402465a8bcd17ee42546758a731436345c8048cb5212a33ac5e690c71546344483a8dd1170625cc00486bb1afa373c6ef89cd1c8a30d43ef8cd71486431c89c8c3d011e32ac7df8ed9054e18a46f34a1b958a0c7450d89cd0c9e26fc0e48ddf18da3bf488ccd63163a21fa61bcf0d1cfd42568888b68994f2adc61980f3194d429e8078b68944733ac4b9911b077a3c0c76f87891445446e6fa8df90a1a41c63ea82169dab138c5b49009196a34446b1900f1a3235943058d41127e3b5253fcbf7154611941268fa91c8143ee51e8d6520a236848144b8396d22fdc2719009196a34446b1900f1a3235943058d41127e185c76ac6291daa3b646c08a89192534de7858e7e948b24bc75e500b969e32ec78c8e9b16d237446588bf517f22fc48058d65192e3b441f788df20b5418e8048cb52272418c7ca8cbb203a2914675908394e620ac51e898f1bd940ae56290a9197d291652291390cb60f0c66590631f2236ec7ca8b4f20fa23fc0a290c7201232d46888b692056291489c90631f2a196c1e18ccb1f2236ec5a7907d11fe431c5b489b113f2420c0048ce31b9e41dc7df82a71a6e44e48638a4520c6196c1e18ccb1f223e5484180091b9e41dc7df86bb1d962e0a69bcac5215232fc69b905d063a354269bcd6118663822815cf15190e27ec4fe8955208241845c68b9516fe412410b8bf72056002435d8ce31a6e44e47658de89a6f2b14854831d197e34dc61d90faa05732ec3348b5d21b2307c126911716ca437c4a889b31b71420e4fc8cbb227223fc5b490c7201232d4688907d13622d3c86c911721be182c7048d41186601ec5628d5117ee0c745ae8d6108ca10c46338e42948b44e48318f95197640744159009196a29145399050948b33ac89c90c7087a2b1483188ff16d2402465a8d1120fa2d3c52288ff16d2431c8048cb51a2244e42c0843d1f7e2b14153908321b1291678a8c8712aa291259dca370a9e36625c1d139197623fc3ac9009196a34441538e050c92437c2c891089d97318432d83c315ca2b7c619852d1d962b9c6598bed21cd3b2e54c8a971d1d439e6748e50a0c7418c89c9009196a439c80e8ceb14e628f4415898f1bd9439e8318b4f18ae32ec67390e719763c648638aa3156e05145a78dd11d96280c5008cbb1e32431c5a78dd100121aec6be8d0518c227345c19139169e411c59d4b8399ae2e0c82e8e9a9d97435c7658cd695272b8c56f83e5161e1eba73bcbb11486104c7a0513b97e244ea828ca3d131e37b2615d13918562d3a875cb6915c62b7c5e68bf71ac62cbc58d8b1d21d61eba819cb6915ba44e45a78bf516ba358c6df8c2b8fbe2cea86bcaa316d22f545fa8b5d1ac611945978e45163631ba5c1ca37218e44e48048cb5063a2e0c5624b3b8cf22cea873ccbb1e32431c5518ab711fe2da489c8b4f21ce168434b84af1f7e2b1415390d71d362f345fb8ddf1c521aec2408d631855439e65d8f19028a431c5a78dd121ce335c7658dd1218e32ec78c90e719ae051410f9139169e00246719033137a2d8c35d8dd1218e32ec78c90e719ae280c5008aa3156e30e447f8b6922722f345fb8ddf186a414418e83cf1f263efc619911ca0a31aec63080091dee34146be8a37218e44e48048cb5158a36f40478b831c8140ce74d90d7213641148198ac498572cbc704914518553b2e7659139141a41446cd8e5103e6165c5b48dd119622fdc5ae8cff19313b2e82e8e9a97072e0c6758a73211643e2873caa316d22b7489c8b4f17ea439c5b49139169e35f468290471d36435c56284911d963e02873c00916ba358c6df87df09222cee74d90d71589418e8888b68a0b7364c5d3835f20b6381a86bc91d21ad421e521809b1e8130f65708ae3187a1b6c7df808f1c9935fe51e898f1bd9422e89c8dd1208e0c7466b8413158940ce6198c3b20652e0e51b814520522cc46e0901511f22e0c10b81a10a9e3d4a884c0a10dfa04c46f74ca7a22a4052823c7df1aee3b2e2958e40a0532ecc3948f40a18f44e48599009196a2d3c8638c2d20321a6c49b8fbf2052))) (q (q (ReplayFast.packedGroup 6 0x31645b24f2d985a418c55e90c7201232d4688913916be3cb4552912b20ea4074220875919d616047df8a531f2e424a895d0c71e5a03142558ad5185a418c5589009196a2d3c6e88cbb1f9a25548208d1719d644ac5b490631aae00246828bf70fca3cc2895ccd7146e44ac30b90291da218a46f4512b96d2402465a90d91a2141065a78ab11f9a25547b98b691aae26f45b180091b9e34c435d8bf7157a2b7489c8a9911fe42fc8209015170a36d47098acb0fae0c5c6198fe5199e38147498841181a3efc8958e629e5b30b48318abd218e402465a8d1122722d7c7969075203a11043ac8ceb0cca16047df8a531f2e424a796cc2d19e243065a79063156232ec7e689f112aa27f44fd8abd16d2431c89c8dd11aae00246be8d05208e335c51b90c1042e06842a78f53027e3b4475491290c522e147969014a20b418c55e91391a2e051485f9029220a4052831d0c7201232d4688913920fa2d3c8318b8314363e546dd8cbb20ea40740a2882b17c233ac51e90e7158a30ac65f9095227241ec5528b6915322a5c6605095a12a4122660cbf7063a33025f0d13920f62a945b48add1b0e2c2439e8ef102ea31dc635833f17c1286e5c190c72272418c83d8aa520fa402465a8b4f18ae286c6dd8f4719d628f48289063218e44e483d8aa51706286c8048cb51e8e33ac5a78dd1216232ec78c90e9156e44e45028cd51b3639440f98597216232ec78c8a031402418c863907b1706286c8048cb51e8e33ac6888b4f15c62b7c2708973201644e48588a05043e23fc819500b89c6402c89c90b120f6422c516911ca0173a6c805891d1daa002477890a91a2a3b6461a90a6a1d32b148748e9b18fa335c88c81451da2138c46f90132136002435d8c611fbd414678a8ce7197640940a29051197640944158145227236ec83d8aa5169e25cc854800921d6435c8668e9aa0a32b148748c7d1d3632fc84acbb114c931f633c8c7d21ad429e3148de89e8f418c863913920f62a945c18a1b169e315c6e88d1716c2435410f88ff19763c646739033158a43a474d8f47169e2d8489c90d519763c648638b8320c641ec50d8d17043e23fc62b8ce720662b148748e9b1ba2429c86b90949e8f002435d8d7d18c227347ef86791e8d40ce55b913919aa366c72881f30b2e280c5008cbb1e322a945b48dd119622d3c88e8e9b123a426c82d8d9319ae325c64c8c1510362fd486b8253199e00244de8ef118922a4c8198e30a23b2adc5529139179a43ac00486bb1afa377c7228c35122a023c80a8fbf0a5a11dc88e4b83a272418c83d90c7201232d46888c2d0cca1a5c2578fbf158a2e0c89c90c720c641ec2578ac50d2e3efc3328c2d20fa402465a8b4f18ae414467589731e5630dc89c90c720c641ec2578ac50cca402465a905119d625cc34b8fbf0db630b45018c930c263adc75c8d45228d30de78a8ce71d3632ec48e9025019616446fc4b839f2a32ec83a901d105633ac36d897319253cae89c90c720c641ec2578ac50cca402465a905119d625cc34b8fbf0db630b45a78c571e562f348319139218e41ec34b8fbf0cca402465a905119d61b6c51e8ab7095e2b146168aa51a22288c2718b830d76377c61a83e5122a312c80a8a71186e360a795cce7197640944158c92986f2f0461b4a2381420a9c36d87590b2237ba828d139218e418c83d86971f7e2d3c62b8b6121aa32ec67382a7095e2b146168d1711fe429c6a08b30985744e483d8aa516d22a6454b8bf50cf233064e68d7d1fc631aa873cdbb1f2a2da483e8b4f15322a5c4b990a91fc631ac5fa8bf7197e39dc8244c6b801244e483d8aa516d22b8c56f8d6316ba11947308e4515ce31aa854ca3d227241ec5528ae315be35f47788dcf1c8a21e461e90a8a067024c597508b947a44e483d8aa515c62b7c87580091afa3bc46828dcf139a391443c8c3d211642a60478a351f7e1e4c6554a1ba2222da2831d0c7201232d46888b69227241f45a7906314363e546dd8cbb20ea40742e1840519d62b148548cbf206644e48318a1b1f2a32ec29f8fbf080a2b1480e9009196a170c67587e31a2241d432d83c319963e445a7907d185a2da48638a99152e2fdc18e90e71b9e41da873c7ef1a9a439c863831d16d22fdc8048cb51a2241d447f91390cb60f0c86c91171a4a437c2cb8fd503e630cc4298e511ac233a46608430a1cf3c5472a8c87196642fc8735033a0ba4122660ccc11a9944665d88a4314c9286e8319009196a170c50d913920c6101456285c3218e2a8c6169009196a2d3c62b8dd1043e44648748ceb16c2435465d8f1919ce3a6c81980090d7635f463089cd1fbe30ac7a35033969e431c8318c2d22721014562911921d2170c8048cb519d62d8486a8cbb1e323a6c62b8ce7043e374485390332129286e68b8a1b19d542565988cd700f6426a88cd13920c614fc7df90c7154630b48795091956e282484850e995462da45e68bf7063a2734874900f137e07246ef8c6d1dfa4462831d0c7201232d46889139169e315c6e8906309c6345c59a907519763c647ca8ce7154642548639009196a3444831907519763e545a78c5719ce3c6468b84e32272414461c90c7201232d4688906320ea32ec7ca8aa3169e315c6738b6915ba2bcc5e68bf7144612bc2488a7f16ba002435d89bd1afa3a2c6ef8ee716c6) (ReplayFast.packedGroup 6 0x41f480c8d2d1e2a34ac8638d2b203234b478c8cbb2272337c1568ecf1fcd431e8908b32a0c72ecc59850418a6625e4813506189ce3752815c8f90a5a37d282dca7517113ea647c8a7708560fb253fcbf715461f7c53f8f7516ba3ea40048d05208d44e689c905b158a40ac830904120c636ec55890c7201232d46888b6920fa26c45a78ad320ea2d5481e81451aa2316c88c8cbe95a7418c863862d2272416c562906115a641046e88cbb215a390c33c8cd71cee00b42e189f29cef3744863913920b62b145b4904120c618b48568e430cf2335c5139061147a2af465d8f7319aa366c72881f30b2e2b4c5a78ab11f9a27c4525902b1e323a6c5399009196a34446588c7317f22fc482e8c9709c633fc6b2813f1dc2026c6d285a31ced316e3168bf50cf231cc62d8e429cef0b5c6f050ada0c62af489c8cbb1ee633546cd8e5103e6165c5a78ab11f9a40ac78c8e9b16f2416c5629061187e41045b48dd119622b845798adf15e200340e48cef1dd631b46398bf517f22fc466b8e3d192e384461990ad11be3b4467f505b96d2418c6dd913920b62d548308b4f20562ac483e89b1207a35448048cb51a2241d40a28e77197e2fd4415897315a61c7c5399041218e31cc0048dcf147a30f4655505ba0c22d3c65d8ad312e6418c5b48ab11f9a27c4525871f14e6374451e89f318e62fd466b905b1bd6289c16b8da5123527ce8308a3d169e418c5588fcd20563c6474d8b7915a627c45399041218e44e40048dcf187a32ac48d89551d5140ae8308ad314e641048318dbb15622da48639009196a344489c8a3d0c5a355c815800913e635f46e78e43187a1f7c18e8ac50e3e416c83a8b5512e643e465f505b947a2d3c6e88cbb19ae3f345138413149632ac48d80791b4a367c0f58f52a05718b46ab8c5b1c89418689c906315a6418481e9009196a40746758b551a2241d46dd8ab1218e2da483e89b1169e40ac8319009196a44e45699061203a33ac5b48d5706c201f40ba8ec8a057354482e902b15a610148048cb51a22418483a80cb043e44e48319023140e2d546dd8b6920ba24748608cbf20b630ec5fa8c5895a741048318abd16d2431c89c8af320f606043168aa518ee39145698b0f0d7e26fc6be8e971d8232e46358bf517e22c9479c85a8a0c3402465a90611a2e33ac5b49009196a344403e81751a9141865a79063156232ec7e689551e32410455e90c716d244e46e890bf20c2405474d8b5f21f6441456250fb863a2b1a5afc62d1aae00246be8e430fbe28dc66b5105a0c62d3c5588cbb1f9a05148208b69218e402465a8d111ba218b46ab80090d7635f46308e430fbe335c882902921b233aa820d0c7201232d46889139185a41045af907b0d2e12bc7df8ac50db643ec83a89731056324a87dcc2d20822d7c863913920f61a5c7df84af158a1b6c8318a0f15622d3c65d8f191f9a27ec4fe89731926184c03c8eb51dfe3c0c87d8c2d20822d7c51e9139218e41ec34b8fbf0db612bc5628973192601e46cf9063154a2da46e88d57001235f4682904719ae13ec7a950fb9d3624746c9905b1bf208a445289f496bf410461690c7201232d4688913914e62d7c56283cf1f7e28f436d90fb197641d44158deca1f7431c89c8b5f158a41041e78fbf0db628f42488a73185a418c5588abd16d22d3c78c8fcd13e2255487d9015158e3a6c5bc8ea91db12b1e5fb8d571aaa353287dc9f114e644a476cc91b1bd92d7e5af9041201232d46889075105625cc5398c2d147a263c65550c1923a446a5afcc2d20c62ac45a78cbb1e323f344f88b5f1d362de44aa891d1d5211b46f44b5f969e418c5588cbb1f9a25544f88f73208229cc61690c722722d7c34b8fbf0db64304309891b1db23c3475486291bce2e6c3b78e7f1a7d430651e8d7296bf2d3c8318ab119763f344aa8c3913e2309c8208a73187e30b455e90c7201232d46888b69227237446ab8b5f00121aec2718ef718c236f486080c521f62da48318d57137a2d8c0048ef91b9e3414863862d17ee2bcc5788d771e62214467e8dc51596199c6d550fb99ae43ec6e09015158e2e046d686d09e5b3c1c7164b5f96d2418c6ab86bb18c2002477c8d05208228f45fb8b4f156232ec7e689f11496309c5398c3f185a2af486391391ba22bcc578882b217e40546e08cfd21aa335c51384131cf60b5c65550d58fbe3cc2820cc2d20c62ac455e8b69218e2b7489c9009196a2d3c820906315622af48638b692272402465a8dd119622d3c86a8c2d20c62af48639009196a344489c8b5f1e5a41d480e84410eb233ac33285811f7e294c7cb90929e5b418c65d8b4f15623f347968f191d362de44f88c2d12aa2474754846d1bd1435683d81810c5a2a9418586650d2e33ac68b8b6121aa087c66a8cbb1b363c647e68e5113f627f40f985972256418c55e913916c233546cd8e5103e6165c68b814521aa431c3168b69030237446588bf71aae00244de83611afa34146248ec3208e335c51b854f19fe40a47a98c97166230643eb8f34a2573a6c5bc891d1c0e42b46c9905b173e2ed466b8c15192e31cc59882532255410656284af087a124483d8ceb0c5a345c5b090d519aa32ec78c8fcd217e255480a90611d36355c8208b75159e2b5c56a8beaa25726f41b08c491d863cd67188e35059e041479a4c5998e6)) (q (ReplayFast.packedGroup 6 0x38540a28ed11a6a408446f85a713f235c46928c3319763f345538a55195e18040798ce917a224546078fde9c2b2ec451b8a649c37386c4518e14a043339c6928cba9f07339c65d8cd11f0539266659113196242347288bb11836351c6c68fc3214a39246a38d8d214a3f0c8108ff49c933c9c5ba8fcf03423ec466888951da2359c2cb8eb31416237c37185550a4a06b46eb8e491b2639a46168b8d16fa30cc6128ce9053a382c64c8c9717e2294c7728cef1796385a705c78d1c15408644a8ed10dc62e0450550a593962d7c79351139e2e311c62b89f914062dd473b508d98aa3234686900920fa2742851cbcf1d253e6651c8f9919622fcc64b83991e7943264f88b7f2009329e098876f194d44c636d90d69f970ab411a8fcaa0cb29dc8324a918a7e23fc54890d89af32a8c6bc49f5954a3c025b8c08f16e12a4688b8e091522312a66ccbad12da28e46b78f15190e246466c4d7997ea19e462c8d7918f211944fa50978c5a390a834c60b1a7d3fa65d18fe89feb290484d50cf8efe3522547cbaf1e8929163058a4499072fec6414fb984fe2f9c3ff872d1d29439e5d190e696a732145a94dcba2762fc46e54d218c9e34826aac17519d534e60c08d3917ee355279dcc0b1e3d39c67388f3a9dbf2dec7334d37845237ba712ca391ed144565458c4e994f25447414dd994e628f46ec4bdb8ad230247104b21a0fa274261bca3d223140365398a43082640346d08f4099832bb45748cc09e573b842d18deca19b41f44e850d794e6170c6f650eb97ea316463c8a529fbf38a42408e22a1372ec45324b699476040c5b4501388b2438a63eca3b10ba116479d4e6598f23992853cd0d2011323e4f58251191d42a65fb8d629dab34d44b68db3189d422e6a4882b09c2422a830ca3b1bd6324c5189060945b1dd43828fcaa23b3524415869b2117263c64950e9974a43a2819ca37028a4462805c1a10a9e3d4a897ca7d14f644ba874c8ed1b31414611a82ad1a153d1e32d83c3185a1a5c2578d271fb21b6c2098c92998317cc5b84ad3947630b426e8ad29e6b13ec2a78f529b2336447288f351b3530c651d8c2d028213746758d270f4a1b6c6185089a112157a84ac0e900ee3f2a615ce07120a3922873c3991e792f861c68e669e6b196c1e18ccb1706335455f8ac113a241f479a8cd10b2d286e6688596a0fb41f44ea8c8a97073dbc65d8d2519a2165a79acc571e6a27fc4fc8d2519aa32ec55e8ce697d728dc8144ad7961a01843664f359e6a33545028d25159f32ec7b84f35956e32f47e64feb96ea3fac55d8ab91e692dd655a8ab31e6b41f44e8512b8b96362489a50ef8dd625b487750939472237c2e58ed31b1243ba7b8cf7118ad294e4de8b5c970328ec4f381150a4a38ca871ca3b13ce438a62ecaa5095e19e462e8b469db32e9c1af8e48a20b1b6c6494b5f9f9e3b443718a37217927d64de8b5c9e7f2f247c04c5997ea3162635c1091b4937263b78dc89e73329478d4dc9826237224e5ca3b0c2227b45c38b7914962ec44e58cff027e3b4474f8ea91d4e1b8c46f8e33226a381c3cc88271e7236924e5cbb1147618444f689cb16f227e46358e330e4a3cfc44a8ed11d6a237c4fa4f3994ba3d3a635cb7913f21a440248eb51dfe27d27e7ca3717623f3a7f8cba706be3fc262ccc591f013b067998c5985d23cba4face071c9224144fa49f3974e142c72450f9954e2f4448a8ddea0e32ec467f850b1da2237c7244be9828a3d026c8cd0d1b22323462a900920fa2742773cee71c813dfe5528f011dcf35f45fb800916b93c0625789cca24f449c0044d43961a18046a14f2594ba2a1c179869b1e9e3c04792513593d228ec3fb8de4991327e46868c88a23313ec0168f52a1a71fdc8164d559aaa36d27b2cb8b1ec93ec67d88e76a013315c7d88f16991332246234e13979e08147094f6997463da25accb85179e399c1b28b589cef3c5c5a6508597f6421283ecfc3191536367e18d8c9f3f32247cc4f859f0a26c450289ff1f3d431e863913920fa39dc07491389cef3c5469688b32031431e863913920fa2d3c73b913920fa2d3c8048d2b19be44e483e8b4f18ae434c69590c722721dd415690191a5a3c6465d8fe722222ccc88c8c2d0c5e44d2869cf1519ce34b465d90190662132c7f390d3197644e426591111fcd434e599912522462cc2804d009227241f44d889f9195a1dd480c50099e2a34b46438705203139de85990191cee41ec89c907d201232d45a78c57156e36ec86987752271434e78a8ce71d3632ec5e69025203a0cc42658a9517ee434c1f28915165e40546b189bd1dce2d8c7bf91390996444454a4f7f99d63dfc89c8331204a032c5f4909112e614b46fa8df906ca41c27bfcac51efe32fc01690f89cef39dc3ba91389cef3c543828c86a1f305143758a3b21f23d4c51887251ba9434e5538ae315be377c7ad86bb1de2358c86981fca23334ac66f912522462cc2856c61120313dfe5fb907d169e25e47bf50c7a18e42cc80c9009196a42b486390b3203244e483e8b4f22323c542658705152a444464350ada15a40746758189201232d4688907514e620ac6bf50ada2722d3c62b8cbb0eea339a88cc7752271431e8638d2b223234ac66f9139169e315c265877519ce32ec7678fe6a23344845994ad39a4e2da63d28dd4a18f) (ReplayFast.packedGroup 6 0x36746c88d1120aa27544158cb3162a2c4c69e8c2d095e0f3c21e8ceb147a3ec45378deb1a0e37b452d8c4f0db6312c59b8e7d0c9234ba7d8cb13196e275441585a715d62b9c657898f181e241c7d88c9317da28d461d8d7a9a7b36ec6af8d91196e169c69e89d5043e2c545898aeb15ce2b0455f8abd156e3a344e88bc51ca61b242b08511093641f44338bed1846241c6578af51fae3c9c7878cbb1a4a2e242cb904d19a230245ed8ccb17c62e145e78fed1c4e412465f8479212a2ec46158cd29af73c8c4334b899b3a36ec82a89d5162a2c4c6218bbd1f7a33ac2198be7040628d45c482db197e2fd47f64f0f98ae2af455b904e93ab367458a8b131a9234427deca6f177a3ef2793cd9d20aa2c545898c3b0b9e1cb48268ceb177a29bc5c449cf8c5e1a246494dd990c237627cfca3d1f7536366a38d8c99c3315c7c18cb11e2d406e80d90189f63367451e8b15131e34446a4882b1bd9368e6728cdf0b4d3fc65018a010f1a27cc5c68b7b1fe2368a644caa5154634bc6448d0d1f61385e62a8c8d13a241f4686900899c731346718fd920fe42cc5fa8c2d03022d740048d7d1b9e385c66f83391d9e2cca70bd0190c5a3914552907b1f6a1c7c83b8b3299c741fc6cd8e5103e6165c85a8cbb1e3234d41b78cb7189a42cc89c8dd11962337c5a78ae115be2fd46168dbf1f9a3e540c08c5b16ba406400486111a0a338c74d8c5912f22b1c12990271c2e405464b8c3b10ae30cc4c48b31199e2efc5d4873f1bf936fe5fa8add1562431c33c8aa3139a07246368d631b7e2d7265acbf51bbe1aec6b14d9d9b3a32d46c88ce11a793e5e55e8d5f156e3f1269dc9b11abf36ec6af4d9d9b3a366c7288d3b1f2e3e7a4e9c9d3139e27547934ed7a0e2332c6a38d8d1dae3c3c6bd8f0f1dae41c46658c4719623e0c6658d471b1a44ac6238d471f86447c60e8a0d154e2acc55b8add199633442cb8cb113ce2dec7358c851a4a3c246868cd71ca233245ea8bf506ca33a45e8891521f238a47ae86bb1fca358c5f78b191cc5447e6a38fc3188e32c45068aa7199633442cb89e716f639ac6428c971e1234347288cc906ca33a45e88915223d44ae8958ccb19a2165c6238cb11a4a3cfc66b4d7b9e4e2dd46bd8c4719a232c42cb8f83188e32c46928f3f19ad434e62a8c8d164144ae5d38cd10b2e311c6588b7b190a34946868cbb1992339c5a6861122562474703511fa23e44ea787ced71a8e363451d9071199627e429281151e1e27e476b8d4720e2332c66890d31a8e36345bd85251702012477f89f3199633442cb8d2513f2294c6a38b7494a739dc6588cd7192e32645fa825314a63b9463c8bc91f01434e6b38b751f613c3e7938b75035a3ec473b8cd11ace343465885971992349466b8f3f0f1a26cc78785cb1b12434a787c9f31b262e347f886771b123c3c275902c9e7f2fd464b8c9904a6294c7728c791e7d3b5e6a38d8d20e2332c76b8ed91dae41c46658c4719623e0c6658cd10b2e311c6a38d8d13ce2dec51d8d9121d6351c5ba50eba1d62e9c7248c890c2234947288cd71d4e2fd42188cef194a39e2753cea70c222e9c4f38b7b147641cc375821f1cda37940528e06a0e7308c6cd861114962e9c4f38b7b170e309c51d8d3d1a6a169c8398ba716f6309c4cb80491d3e3aa477f8e07019e29547a7507395a638cc6f287a50f32349c52a8caf00323384688907319ca444c46f87271db63c947544ea79d4e2ddc4cb87271ce637940528e069c93286c5a64ed99e4e2dd46238cd11962165c6bd90eb1f0535ee2aa8a3b14362d343088b791af63b6477f8048a22730ac7038f13211b30cc708c54d1c2139e6529838718b143ae6238cb11a4a43ac66b4d3196ca09b4698913a9daf351c6c68a3b20e2332c4fc8525022a3b5c6a389f920e2332c6688e791a8e36345bd85251702012477f89f3199633442cb8d2513f242346a38b74a11b39dc65890eb19ad39e66b38b751f613b5e7938b75035a3ec473b8cd11ace32c42cb8d2519ae43ac5d3878d13663b5c2088eb31d7629ac59e4ed79b2627cc5c68e0b0cee3b5c6c48e79091640b2875cc971932094c87550219e4202ba838cccb20e2332c8108ccb211a39448898cb11c923e0c7c78e14a0433a646688597202e408474d8d471f86332c6688597188941c68388ccb214a332c62b8e6918ae332c8538cd11992165c7e790209cd3286c80489f91f1e39a444a813f1da21b8c46f8cd10b2e349465d8fcd156a2acc4e88d0d1992280451b89d7202e0b7c0d081ad1d7634b46d38525205a13ac84f4e69946e426a838ce9919a2165c80b8a1b1d36351c7e189f91ed93f3e5bd8bb11f9e3b4446f891d1ae13f3e5d88a3714c942966a38d8d214a3f3c5ba8b4d19a2165c8104fcf9a8e42945d88fcf20e22e027e7c1150a4a351c51b8f2716ea3f3c0d081ad1f6222547688d0d1d761b8c46f8cc9205a13ac6c94efb97ae2c3477d4c4593f2349465d8f191ed941c63718ed1146e29927c7c9fd14063e3c7b84f83990a33446b34e159c2a315c6658f831762332c50089f919fe22547688eb319a2165c6928cbb1f9a2acc7f780092276325c285878d11da2cf47058b8d20e2311450e8a6b1cd1286e50d902099ff3f3c67f804d1a1e326c5e28d2d00123c6489d8b651975385662b8bb1199636445bd8cd10b2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f0c8328d9d196e34942cb8fb1198636442d38a55195e2c347de8aa520aa29d46758aed15ce2b0455f871f0abe3b341365065931e324a7c3c2ef1b013ec66c88cb70b4e29546578b0d1f7a2b0455f86011f623b341364bc39b3a364465b85a714aa32bc5868fbd20aa29d46758d250b2e344458a8b13187619c44b9904d1986301c3008bc29f7b367482a8a7519d634942cb8cd113aa20ac34b84af166e330c611c973139d29d66ce8abf15823bbc0578a750cca2c247d88c23154a2bb4573855f13a241f474685611ca634942cb8cd1207e30cc68889d506de0a4c58a8b131f7a36746af8b091a4a165c6688ccb078630cc6888abd156e310c7c38be721b23f9c7e590651a0201842198af49f7b41347de8d01177e42e45ca8db09f7b308c81f8cb71b2241542d3806102a232bc7de8cc2a0cb357c4ea88ff162a2c4c55e8ab70932419485f8c4b190e313c7ea8f1494eb36746af8abf1582274483e8e8d0e3a34942cb8cd1199640fc6198d1113aa23fc58a8b13157a2adc6e98a7519822cdc602853f1f6e41342b4864f0d0a34048248cd3093242544208e04980b36746af8d250b2e330c6688ac1157e3a3438e8a7519822cdc6e989d120fa344c81f8d1113aa2c545898abd156e30142028ccb1866275447f8b151626445c6258c4f0ede3c7469d8d5f080a30cc4ea88ff0eb22af455b81310ede380c6a08955212a34da78ecf1d1c0530168268c05025a412484a8cd915223f9a7dbcd5f0a7e30cc4ea88ff162a2c4c55e8ab7222e312c627876f1c12380c84a8499209222046804f1d89323402660c08f198129d66ce8d3b1abe34942cb8dd3157e2b044e8907d19a2332c81f8c331a22275447f8759162a2c4c55e8ab7185a10f42c08cc3166e29d46af8d250b2e33442c08b37087a330c6168dd3157e2b044e8907d1a26332c81f8c3313aa23fc55e8ab7180a04b445f904919a642544208e0894eb413488b8c4b189e04c43b78e031a8212644aa90951a0234de6438d511e2a05e40508d3719a530166c88ccb07863e1c1898cb70b4e34046028a75195e2c146038f1c978740847d84f87942213b47f0503fa07e2b0455f8f871ba6165c6928cbb1e1e274c64589d09f0f3e1c6c88cb70b4e29546578b05207e2bb45738ac1157e2a94332855f1d9a09b253acd9d1abe36ec0d98a751a2227541498b1516262b0455f8abd156e2f0c24c852d1f6e34cc3cf863916fa41344e88e8d20fa1b247879049197e2ffc86a503f9b3a357c7c3903f1a2227544b68ac1157e2af455b8aeb1886274483e8f0f21b232ec6928fe70b2e3f2c6688d01217e321c81d8f1495d7367468889d5162a2c4c82691171896313c1778aea9e4f2fec7984aeb9b7640fc4ea836f15822afc74689d10d9241f47878cbb1a4a165c6688d0110a62efc6d88d81173e2ecc61d83a5197e296c66150b9977e214c85c4f879b3a40fc65b8d9120aa169c6758f87154a29546578aeb1e4e340457d8d9d161a34444ea882b162a2c4c5768ae715822afc4e88eef20fa02bc78787af20ca32ec3008c4b1a4a313c2cb832b198625cc38f8c9295f7367465b8d9120aa33ac7c38a550b4e32bc5758b0d154a2bb45738ac1157e157c766826c9e4f2b0455f8cd10b2e349465d8f0f13a6322c4e84aeb9b3a34446598b15162612bc34b8aeb199225cc8454aeb93aa20ac5608abf166e273c4b98cc30b2e349465d8f0f13a6322c4e84a5b8cf23cc268dcd9d16262c546888a3d13aa20ac6688dd31a02170c8328d0720713e1e6ce905519d628f44ea882b131e435c6e985971a4a2b0465d8f0f13a62afc64589d09a7b0eec6f0505b94863d027decd9d154a27545768ae7177a3ef43cf8ceb20b61994584855ea07f295481f8d9d1b2232dc2d38caf20aa344469e8f871a36296c6758b05181e27540a28cb315d62b9c79390d910ce36145f68afb17b633746ce8d5f1a7a364465b85a7195e3e1c68d8d1120aa296c67590d915d6303c5738f2710ce38845e78b0517da2bec5ed8bdd17c609945608abf157a2adc884853f13aa05146c2836f168232c46598dd31442165c46383a51eee34946c08c971932335c6208b88a213442482489d31916274266ecb3719a234bc6648597080a34948848cdc9523367468890d913aa2c545898cc31ba6185c5484bdb9fb6023c0ff8c7119812e261298b2c94b732cc52d85c309c22882793cabf15822f1268dcaeb15ce01845868d1b1f613e1e6c88cb70b4e32bc5758ae715822afc7c3806117da2f144334f879b3a30b46c88cb70b4e32bc6078d3d1a2241544ea836f028a2c545898a5b19d616043f2903f21b236148848cdd1a4a165c6618dd30c2e0e9488b8d811af73f746254cdd96822bac5738abd156e32ec66b8fc717ea2f3c86a8cdd1c4144266ce8d1120aa296c67590d913aa0dbc3ac8cb3162a2c4c55e8ab7176a01ec6d88bbb1896313c1778d81074a298c6618cc91442165c59b8d251522442465d80771a1540fe6ce8d1113aa25b45608abf207e35ec7eb8fe713a232ec787907ca07f364465b85a7195e303c5758ae715822afc5e78e21178a219a6bdcd5f13aa25b455e8ab71f8e32ec7f38d7b207e40ec7c34d7b9abe2af455b82351af53f5e0b390ca9af70ab47c34a5b947a263c4ea882b1966324c6f6897314e628827d8caed15ce2a943d74d3d9872) (ReplayFast.packedGroup 6 0x2ecc30b8f5514da3602868cd9d1abe34ec5a790d1209a41545aa8d871976344485a9075028a40fc65b900f17622af26c3cb4f1e323e4474d50559b7641345a78d2b1a6a337c0a29123207e32fc7d7504d9b7637445a7904d1b3a2d3c52190551d363c6465d8d1120ea05147f38bab14c9413666b8cbf1e323a6c7bd8fe6a13736746889075028a2a5485a8bab196d41565219055028a426a82acd9d1a6a34ac6888a9520ea32ec7bd4faf9f223eba843cb4f202e3a6a885cab716d60f0c66591211a5d40fe6ce8d11169e418c66f8cb7207e2ec48855063a0c6421a81fcab71a5632dc5d98f8b19aa366c72881f30b2e3492843cd17028a421c5984cb79a562d54016905aa1ff2adc5b583c3199643fc6974f91a2722d3c03b80e91ee143466dd90d11a56337c5998dd11f22335c5a78cbf1e323a6c7bd8ecf1fcd3e468688d2b1666337c7678b4f1a5634d40a28f91146e34ac69a814521353e4674d8f191976328c7f34f7ba2722d3c48c88471ee12b3e5a7913902ce01dc0748fe7159d43468688b559b762d3c62b8dd119ae32fc5aa8f7b1f2943465a790d11e323a6c89c8f91156201dc7e64f91969e434478c8e9b2272315c0748ce6a1a332ec868905d156e32ec5b583c319963e4466a8d9b1ca207cc2cb8d24a0bb36746af90d11a2241d45a790b11e2a417474d50d19b3a34ec6889075169e2ac481e90d0957b412481e8d50956f36746dd8ab7157a32dc81f90c71a563e5482a904d20f6361c6ce8d5f1b7640fc65b8d2b209a41ec6888abd156e3e548639139169e284458a8b13212a41246348d5f196e40fc6958b4f22722adc55e8fcb152a3e5465d8a11209a28f4863907b0cb60f0c66589d5105605146598e5115ce00b47a390e91a62419a634ccbf0fbe31a42578fd912e6422a634cabd207e431c65b8d2b209a41ec552865b0786332c6598ae718d2419a6c3cceb1b0e1994584873d18ee331c29582b518ca2f9c65f8c3b146e35fa826cdbb207e2af455b8f95196e34ac8638ae115be284458a8b13209a30b46538c3b1b8630fc38f802d1fb232fc33c8cf7204e02f45fe8bf51dfa159a6e1cd9d1b76357c65b903f20aa33ac55e8ab71f2a34ac89c8b4f1b8641346168ecb15d9370e65f8dc31f962a52653cdbb1b3a4134616903f20aa2af455b8f95194e32fc57485c320992ba66758ecb15d9329e6af8cb7207e34ac55e9139169e2adc51b8ca71f962ba454a4ca79b3a413482a85c319d535fe65b903f1a5627540a28f4117562ba454a504d9b76357c6ce8cb7207e34ac82a9139157a2adc7ca8b4f209a32fc7e58a951afe33ac6e1cd9d1a2227540a28d8521b12ba66ce8d1113aa051486c8bb31e8135fe6dd903f157a2adc7ca904d197e27544158a4314e600b46f5504d9b3a41548268aed19d629cc4ea882b1afd2bb66ce8d5f157a40fc8638ab71f2a32ec65b8d11227234ac5a78ae113aa28445768ae9212a3f2c8248a951aee2fec3ef836d1a0a3dd4638800916ca2d7460f877d08ca43646e191171f7e329c86f4c659abe40fc89c8abd218e2d3c5738ab7154a31941368ca51aee4254824504da09a420c765cd5f157a40fc55b9139196e34ac5a783871d9621442958abd207e431c6be8c9f1c8a390c56c843f17cd3b2e00490951f96412454a8bfb16b9420e6ce905519d6420c4ea504d9b3a357c55e903f218e2adc7ca8cbb196e415489c8d2b169e094c1c38b65209a420c4ea504d99d642542c090491f7e2fec3ef8fcb152a2d7400486bb1a0a3cc46ce8c3b157a2adc81f8f95197632dc68890551a56431c4ea836f1056284458a8b131bb233ac21e81db1fb2413476591171b02254486f503fa07e165c6928cbb1e1e2b044e98abf1916274281fd03f20ca3e5a7fecc0f1ff941966af8ac1157e2af455b8a3b20ca1a6c7d890b913aa20ac5188a5f1bd942e685c8a2d13a6322c4e850b993aa1bac6f250659abe2b0455f8abd156e419451689d319162742832cd9d20aa33ac8328cbb217202bc6688ccb0786344453a8fe721b242fc51d89d50dd627ac46a8de4a17f374c85f9065197629d47f390b9137a44ea85fcb65175242fc6bd8cc2a17f28445768ae7028234543008fe094eb367465b8d9120aa33ac53a9065197628ec85f8fab13aa25b47b48d1b16c942fe4ea896d173e2fd47f384cb1e8942e65608abf1ddd346e53a8ac1157e3ffc74686c8a0cb2b0455f8f0f13a6322c4e84a759b762b0453a8cbf1e1e274c55f8c8b13a135ee1d286171af529d66ce8d11162a2c4c53a8abf1582274483e903f1f2e419468d4a75a09a28dc53a4fbd946e43a268dcd9d1abe3c3c65d8a4120aa27544b68abd156e346c0168fb09a3733ac1938fe71f963d127d8cd9d1a222c54589911ca0cb367455f8ac113a241f47878cbb207e3e5c6889055162a2c4c5d58fe720ca367482a802d064e33aa832c327223a33aa7cbcf9715822afc5e1cb4b13a129d65d989d5028a29926bdc9d506de2c545898db11b022eec6bd503f958240fc65d8f0f13a62afc64589d0a147303c8514fab8b4e0d1c7d5503f9b3a40fc6889055162a2c4c692859714ea33ac5e18dd314e641944b98cc31f6241342b48d1aa0cb29d46928597178641927d8cd9d20aa19c467550659b3a41546758dd314e628f44ea882b131e37825e1cd9d20aa29d467589d51056)) (q (ReplayFast.packedGroup 6 0x2d3c332843d20f62b1451b8be9146e401465d8d1120ea051479a500597622e945d98b95173e2e5c6e88cb1169e3c647b98e9b19aa366c72881f30b2e32645ae86bb18c2153c688900509c635946e0901511f214b461884991a652fa65f48cbb1e3229e483f8f911d362fdc2a78d111e82051477084e3192a0ef435d902b2236318480a8617217534ce6998ea50659401651b8145200a402c55b5131a05243445b583c3199632ec6dd8bab147e344483a814512da44c46958eeb1a4a2ccc2cb843d03e633242a7903ea263344483a882b147e2eac80e8be9087a0f3c2578ceb1f7e44c483d503f9e7a025c6cc50d1969e434481f8da116aa41746b5903f1b422d5451f8bab21a240947a88f85147e2eac5708adf1a2241d40a28d61168a00346778cf718763d026b0d07b0c5a390c35f800d18e233bc83b8d611f7e30cc44089891f3a40527c2ccbb20513d465f48cbb2051409681f9139169e40945518d5ea04b40fc6d08b5521a240944e6800d19de2b8456f8cf7187628fc5d590291976344483a81451ea140965628a3f175644e45a790291abe32ec81281450a9e3d0282ecf7b197641747c28d1120ea05145d58a3f17d244e45708adf108e3c546d48c3b19ee10c463390969f0b3e1466a8d9b1ca207cc2cb9086a0bb3dec65d9139169e3a6c48c905d190d3dee5a78f191ef63a6a5f4cac51a22153c5f490749f3b344483a84990a7e23fc7ce8e031082333a6b5cda1207e35ac81f909b205135ae675901d197640a284dd03f1b422d54610909b1975411678a8c869b4340fc6108d2b1b422ccc69d8eeb9a56337c6a58a471a6a20ac0a28bab005a366476a8d5d14e229a46f04da19a56337c6d09053166234ac69a81451b09368681f8c211b4140fe8688dd1207e3bac81f904521a24152822d04515293bae66b90551fcd41166958cdf20a63f6459850539a961dfc38690529fb334ac69a81451b09415658b8f5b95322a5c0e489cd1c862a8c3168e58962f05d403e8b169b0f1afc764ca99152e44440ba807d1d923b1a81fd03f21a237446c38cd71b762d547f39063039235f47ad9054a07f33ac5998d1716c234ac54a901d19763c645aa814521a22d3c83181c91afa40fc7ad8fd91d36153c8224f5b98da2fdc63990a91f2a2c5c5518bcd163a3d6a831c9cd1c862a8c831503fa1a22b845798adf15e200346778eeb207d361e6c390d115c22bcc56f8af11a2240cc83a8cbb1ad62a8c7ca862d1c8600346778eeb207f33dc81f8d609ad743445708af315be2bc44e68d6b001a33bc7758cf7094238f281fc6671c79288e51a8c769b0f32fc6c38d35028a3f2a6c3cd2b158a2a548198b351b0d418e3168f94997f2dac1e18ccb1ba225cc66481f30b2e34940168cd69a77374466b8dbb20523f9a618c405205540a689c9029169d3f2e51b84fb1ea537d66fc8df50faa143455bca7920fe085a60ccc191ea5368e55b8da29abf357c7e550959abe4252732cab71cc936766188d9c9f8b357c7e25015956e4052824cd5f20912d9e55b8b6699d733ac6ce4b35966a367274ecd3b1d392b0e55b8ac29cab2adc72a4ec7956e3b1a78acd5f1e2936ee6dd8cbe9caf2adc72b4b17956e2c5a730cab71cc1398e55b8e629d2f2adc74b4e59956e3962656cd3b1959333e55b8cce9d1f2adc7474ce5956e33926a8cd3b1aa134466888d9c99ab2adc66a4b6b956e2daa83fcb4f13f628047b84a79969e27f45018f70a09b28d443c500593de4012868d0d1063a413453c8d35028a41fc55b8dbb169e29e469a904d21a20c745b583c3199644e46e88ff720c62adc5a790091a6a25b40a28b6b0786332c89c8a23082613ec7a94a23999207cc2cb8d671a4a2eac79e8cbb143e2d6c7b8506399ae32fc5aa8fe71a4a165c0f98e51199243b4697913f1a4e1e4c5119062a0ff368483f8ab716662d3c8048d35028a337c5b583c3199640fc7f38d67197607cc7288cc91eaa34d40a28beb21853d567e68cdb0a9e2adc4fe89fb019605145b583c321921014815821719d23d54598870d0efe443c6e0507f952a41fc6cd8e5103e6165c6928cf899b72adc5b583c31996336c6974f559766185c7aa89df1bf140fe5d58a3f14c936866dd8b4f2272374466b8cbf1fce40a611a82ad1ee1418e11a8f70a1db29cc8764a799b3a4134868831d22722d3c6958d1116aa2a545628bab147e153c7a081451b3e41d43e08cbb1e7a287c11a8f70a09b3674868831d209a3dcc53c8ab721a20c745b583c31996374469a8cdf10560dbc7678b3320c6335c69291230b2e2cc40f98cc909c224fc30b8c9314ce360253ccd2b1a222d54562854f1b0e436453c8a831aaa0dbc17786171b0129e66ce8f731b0e43646888a79028a2faa53ccd171a3201f46754d559b3a345c6aa8d48a1b3367468890d919d6448c5984d878a9e290c6c38a7914e240a40a2882b1ea6096c6f050299b3a290c2a78d1109c6346430c8d6509c240a46d08dea9b0f3674521854f1a22361c541903f1b3a153c68885ad211540fe270903f105601e42718d9f2052359281fc3bb1925361e6ce8ab71a2234fc44a90291f1218642d68182a0c7337c8919062a09b36ec65f904d19be3b3c8919063166541366dd8d9d1976344483a836f028a32fc6958ac5203a153c8268dbb1b3a32ec6889075206632fa826cceb21b2) (ReplayFast.packedGroup 6 0x408a6dfcdc9218e29e465d8b4f212234ac25786650d2e308c5994dc9969e29e465d90911a5634942cb81f31b9229e465d8b4f212234ac692859703e62dac1e18ccb1a5e431c7288cdf1a96344483a8759088227944f189e11b7e30b42c08c629b7f29e465d8b4f1a4a165c0f98b6b0786332c6978de3218e27f45018f15190e2a8c68e8dbf199137268858b3298c7349c6318d5d1b92313a68ecd1d18312c6e62f8cf69fbb349c59986db204536fe86389fd169e280c78a8c87154629e465d90911a4a165c0f98e511a2241d43ac89e513c62dac1e18fa321e6349c0f18d09910e16446844cc594f232ec688907506de30cc5a79091074a36046958cdf1a960bbc62791171ab9378e53c8cbb169e42446958cdf1bc62cc461989fd14063c5464390c71a4a165c0f98c1916d60f0c6658cc51d9e2ccc8858a67199212bc6df4cc594f232ec5a790911a56337c6f18b311866280c78a90c71a4a165c0f98d4b1a2241d41b78b6b0786332c4ec8acf175e3a6c662904119920e946c08e2d17763f72662cc19218e2d3c5018f1514f232ec8488d2b159e3a6c3ef8bfb19be2cc469289d9175e30e44fe8c871546165c0f98b6b0786332c599910b198a13848924cc5999212bc8138c3b1a56337c5998d3506de30845718adf205232ec692859703e633145888b1d16360ecc3d78ef105e933165988b6b078600ec629849b177631846628e2c94cf29e465d8d1120ea0dbc41583a509c236045338c929fbb35747ee504198322fec21e90409bc727f45a78a031e2a321c6f18e9b201e2b3a611cb6b078629e465d8d250b2e07cc7288d271996332468890751056308a821cc1917fa29e465d8b4f212234ac692859703e619e442b9027087a12bc8858b32a04729e465d8d1120ea1d644f289e30f2616446844de3986627f45a78a031e2a321c8638a79197642446958d250b2e07cc7288d9b1a2241d441580cb18322dac1e18ccb0fbe193c5e6812d007e33246748f131bc630645fe90c713fa2d3c5018f15190e2a8c53c8cbb1a4a165c0f98d1120ea11044f289e116d60f0c66581db1e621b2463c8ddf001a30d45a289cd1a5e30b447c88b49bc72ccc270910b12e605546118de31a4e23e489fc697227d424650189fd2122408c8224c19983234ac8218b5521a243648748a94a11f3e2c6928cd5211d2d5660c8d2b16aa43448599019148231245398189005a2e944158cab144e29a47a94ba5a1a2344483a8cbb197d289e62490d1183234ac8599019031229cc5aa802d1482289c6888ba5218e2ac45a78145027e367c83a8079009232ec6558fcd1496369423f8dd4a087410c8688d11028a41d465d8cbea08730646958b5503e22ecc86890b3203229047a04c19a1a243a465f8cbb1fce312460c90431b753bb68638ab122722a647768c7ea08734d44158cdf1d9e2ccc53985c3208530668688c191a4a32fc8748dbb13b207c401690d89833434465d8cbe9ddb01dc4598eeca1d3431c5589139153231fc26582351dd92e9662490d1218e2ac489c8a9918fe27ac50a8eed995a2d2a856d0c7156244e45a78f191f9a34b48568e9aa00b431c5589139169e3c647e68d2d07d24062624d0d1189243448028d2b19be3bb40f8802d1662414c5994eeda1a240146958d35028a3f2a624cdbb197d40168028ac51892344451b9075028a3cd2624ccbb197d40168028d2b216640646888a37218e44e45798cbf099622cc65d8fe71d3a41d40c08d5717ee05144de836118922d8c7768ba521d22d943eb8c190c9e1eb44c48d3917ba2ce471b852b1eae2cac71a4ba5805a361486c5005989a40142cb81f31ca2366c66a8cdf174a431c558913916e6431c5589139153231fc3828235169643f44ec4b73995a4064265912313b12e965d28b30997f431c5589139169e3c647e68d2d197d30663eb8c189d3b431c5589139169e354474e8cbf8e0a40625d2cd35028a3612802d0c7156244e45a7901b1a4a32ec3828fcc9833387c5ee8c19167143465b583c31ba2434461690051a5634d44158ba5197e10f41e78b332242442c5b981f31a4e165c36d8d25192600b466b4cbfa00a34ac65f8b3319be44c451b8ecf1a7544c68028d2b197e2ccc5a7900919be44c45b583c3199637447ec90051a56337c6188d2b1a6a051479a4c319d9e34ea7ecccc903e6165c6b38d2519ae3f641938b30997f40146958d35105643446168a3d197e30c45d28a3d200a34ac69a814516d60f0c6658dd114e63c4469781f317d130c64c78caa97d3165c6928f3519ad2e968028d2b1a6a20ac8688c2d0cca12bc5998cbf131e324a802d13121a22d548028b97173e2e545d98ba517622fa454a8c31152a436454a90331a2230b46e88cb1169e138c59a90751aca335465d8d9b1e32394474d81f30b2e325c82d8697095e3efc5628a430db6324c03c8d9f1e69416e616907b22761aec4de8c6116c6370480a849920b62b1481588f90a5a34ca82dc4910c9e36ac7c987d71f294016868913116aa2fa454a8c2d200a2d54868913117d2153c82d8c2d196e051451b8f40996f345c6758cb71b3e01e48828c2d2019441683d8697220a3efa802cac5079e3efc802802d19d6345c0a28d8521b130c60168ceb1a2e05146c290d8a00b28dc7a081451b3e345c03c910519d5416e69a8b33028a416a5f4ca95185a))) (q (q (ReplayFast.packedGroup 6 0x2d3c8048c1916d60f0c6658ae115c6359c7f389d903e632ec80d8e51215a441c5989125185a024419c8d27199216f408e89791c9630bc5934c61997e43a47768cbb1d3a34947f38bfb1aae165c00486bb03e63bc46828dcf18c23a2c7288c4d1f2237045e78b31228a449474b8c2d0c5e41b46934f919f2230b45114f919ca230645b583c319962b845718adf1a2a3d2c5888c4f0776324c31784e11a4e33242de8e4d10a23b02671cd2f03e6165c6928cbb197d313660c8b6b0786332c61d89731e4e40164bc8cc89bc7448460c8b4f16d60f0c665913915322a5c6f1912116d60f0c66590051a5e07cc6264de39f2a395c7478cbb18f226fc692859703e634bc5529047212a4122626c5971a4a32ec60c8b4f201234d44158faf20522fec3ef8d6718e600246368d051eb643546168c3b1447263c64950058c5a42d460c8aa5200a18b460c8bfb154a1f7c720800d18f2435461d9121147a34d4415898f192637846168a22a00b42647d78bf518e632ec0048d251afa165c72281f3185a340a7d7cfaf169d42665a79139159e3a6c6a88f19046a426285ad0b5197640148148a94a00b42d465d912120f6401485a8cbb224241ec6268cd5216634d43758cdf183244e45a78de318322fd485a8cbb1e32448483d8b4f154a338c60c90b519763c645a78a7f1f223a6a671cf9518e600246be8d05208e3e4474d4de3a18e378c80c90ad1562338c35d8fcd18c2292c5098a151ad22adc5c38b591cce3fcc1b28a71202a45146295005958a401460c8bf5216a32ec0c08b5d001235f456390ad0cf227d2802d0c71af23e52563cdd11962313466a8d9b1ca207cc2cb8c1917ea06045ae80091a0a3b041298c9719be34d41b78979158e3c9c80a8c3b10ae2cc45d48bbf084a383a890ca3d19be352c69a80cb183244e45a79121216a32ec78c90051a122cc42e1910d1f9a3dc450f8dd5152a29fc74d8d79158a24fc1f78df49af330645fa8aa30cf235e41c3852b224e2d726eacd3512da278e5d78f3c9a13401489090b51976337c7bd8ac50e3e448466f90b5197640147bd8ac514e628f469a882b12e637aa7bdcc1917fa215c33c8a2b0c9e3dec8918a94a00b448485a8cbb2166337c6a58b4f218e40648028ab103122a547e6910d22462cc2886ca73147a34d4415910d1aba313c1dd8dec9bc742d465d90c7200a42b46ab8a94a12325e47934a7995622a8c8634b6993d62da47df49e593ca43a453c8cbb169e424469589fd1bc62ac465689e520323f9c6848b330d3627f46f18ab1195a279480c8b4f14f232ec8488d2b1fce34245998a491a2241d437589e313c23752684ca7919762d3c8488d2b1d9e337a4f2ca7919762d3c8488d2b1a4a165c0f98e5119be352c68890750eb211044f289e313c22dac1e18ccb1a1230b48858cc91fba3e8c332858118c53e8e5a78a79197642446848b6b0786332c6958d250b2e07cc8858cc916663e8c34b8c22a217342453c8cbb169e42446958d250b2e07cc21e84af22162cca684cc191bc62ac453c8cbb169e42446958d250b2e07cc7288cdf1a96344483a882b16d60f0c6658d09199219e48218b311c86349c6df8c4f1aba33dc88b902719b630ec59986db1e2536fe5b583c314f232ec5a790911a5634942cb81f31ca2390c6938cdf1b7e332c6848cc920862cc460c8679186629e465d8b4f212234ac688907506de20ac60c8cf7204e30ec2998d8116662a24789c62f192533de6f18ab1169e27f460c8bf517f62b3c6a84e4394f232ec5a790911a56337c6df8b6b0786332c692859703e6342466490431662306433c8c331bc639446cd8d4b1a2241d41b78ae115c62b7c4988e430d7e00346388cef1c9633dc4a482e71876313c8708f129a1336fc60c8de317aa2b845718c271a1224c48798aa51c8a1afc4df800d039231c463a8ee91c96393408e894905ce3a5c6018b0f18a22b6c7238257210943ce6848fdd1b7e306453c8cbb169e42446958d250b2e07cc66f8fa321e641dc2f98ad911a6331c5f381db198a2cc2684cfdd14f232ec692859703e6394468890750eb227944f18b6b0786349c0f18d089fbb378c5588a7919762d3c8488d2b1a4a165c0f98e5116d60f0c6658cdb1a5e44fc7ee4dbf983227f45a78de3156236fc6a887df17f629e465d8d251a2241d44b68f5b19e631b47998d5704a627645b28a3917460e6479e4dbf983229e465d8b4f212234ac692859703e6337c5b583c3199636fc59990ff169e29e465d90911a5636fc5998d250b2e07cc66f8b6b0786332c5528d1d19922b3c8918b3107de299a87fcfa321fe33245988679218936fe5678b4f14f232ec8488d2b1d9e337a6f1cb4f140627f48638f15190e378c6df8b6d169e29e465d90911a5637245998ecf19bd2db67c98acf1d353e4e5518c1917f61f7c5b68f929b932dac1e18ccb14f232ec5a790911a4a165c0f990c713fa280c78a8c871546378c6df8d1d1992372460c900f204643b45238fe717ea023c72289bf039231d46368a931ac62cba811cb6b078629e465d8d250b2e07cc7288d270d1227f45a78a031e2a321c53c8cbb218e2a8c6f18dbf1a3a2dac1e18d250b2e07cc7288d271996408c664500f96d60f0c6658a7919762d3c8488d250b2e07cc86389fd14063c546438aa31bc636fc68e8cc91b92394489f8d270db6) (ReplayFast.packedGroup 6 0x171c4df8e9102d63d8a54cca99197640a489c8a9919762d3c7e68a171f2a3c448208b4f2012338c5b583c319963b2454a8d671a5607cc69a8cdf199223fc1b78d4b20a62cc42028617222e0e946c08e031aba445254ccd1115322a5c83a896d14fe396460c8f110fbe44e45a78a391abe3fa43168b650666094c6bb908506da33cc5688cb91eb61c242d44e59a0aa3f9c58b8e5894ff30647888bd5180229e453f8fe714723fa45b282531aea35dc8428c79067e133c72d4f119e22354482a904922223f9a788ccbb1f5d41567f38ec99d920d8463b4d51a2722d3c156823502ce354474d507b9d3627ec5008d519aa22ac478a4fff97e63ffa671d09516d60f0c6658d2f03e6165c6928cbb19c642545b583c3199634bc0f985971a4a32ec65f909520f634ac5b583c3199634bc0f985971a4a32ec66f8b4f201234d41b79121166630646e88cb120aa10f478890291f5e359c3ef8c771eea002464b8d0515863c9a82ad09516d60f0c6658d2f03e6165c6928cbb20aa3eba671cce31f292b0e61d81db1eee2cc282ad09520f634ac5b583c3199634bc0f985971a4a32ec5a7900922422ccc60c87df20aa40a46b35095a12a2b0c62f8b091dce30046788ade9dcf3b9c5728ab121322b945588c5f158642545528c1918262f5454c8bfb0fbe2d146b689bf039231d474582530c5a31ec81a8f65163a3d2c5e78b6f07aa347a572cc5f158642545528c1915322a5c5728bfb0fbe2d146b686bf001a3afc7638b6304a62f347c98f7d1b692b967739139169e2b9456782ad1e2a3a6a572cee71fce32ec7d74ee7a12a3064773911118bd3b9e77387df20922b0c84a8aa515ca361c62f4ae58c5a3912773cc5f1586415484a4c5fa24233ac5b08b331a5633546cd8e5103e62d3c804901d1976317c80e8cbb22422ccc69590951f5e42c47738f9498bf40a46b34ac3a12a448460c8665166640746958cbb20523ebc54a8ee714fe3e5284ad095197e32ec80e8ac31a56337c69290e91d9e2762561ccbf197640748639139216640642658fe71aae3b241b0501da2422ccc6758d2b203931de60c8bf503022d7256fcaa515322a5c5718adf10f231dc136862d158538060648e0118be418a890cc19224234ac57290e9152a3bb474e8c39145644846958ae51a2232fc65d9075105644e485990190662263c6494a2b92e628ac4bc8ac495cb306461c8ae5224234ac89c8b4f147a3dcc57291211a56344460c8b4f20ea032c6ec903d1bb2344483a91211a56409c56284e11f7e44846959027158a13846ec91411a2241d441586db19253efe7df86971a562b148a08c190fbe2a944158a3d15c62b7c4e689bf18ea263c6558d73209940f6824903d2132354462d9139013230645fa8aa51a5625cc3168c73001235f47228697216a3efa62dcac5095e316a7b9ccbb1ee63e547e68faf2052285c5fd87df152a3b9c83d8a2b0c5a31cc53985c3001226f46368d051b9e3bdc77c8b631eb643546bb88511a3a2b947ca8c3f15e62bc46138dbd19fa371456586671b55347656283cf21f61fb47df90151b560c5c6f58ccf1e1a236c42082c51c053b9e7738c18a04f44846ec914118321f7c5fd8aa51a2241d41b78d2b095e409c68e8d6d10ae30cc440908f202a2efc7168baf152a0e1c7bf514198321f7c5fd8d2b187625cc8a08ac49bb3344483a882b147a306457291211a5644e45a7907b14e6170c6ec91211a5641ec2e18a731a2241d44158a3d183230e450387df14563f8a503cc1917ea344483a8ae5224234ac5a79049207a281c6398d51001234146e789e5187625cc89b8f3093cb34ac83d85c314e620ac0658a3d13ca32ac86086db187a2b141e78fbe9bb32a5411a81671aa237ac6ec8bfb0fbe30ec4b98fbf158a0f3c8134fe3931e32aa515cc1917ea2b948908d2b187e2a6454b8c3b12e63c9c5628d051456002417a864f1aae42a47f1887e95cb44846958d1115ca41ec51e8a731af2170c8588cbb20ea20ac6f550b19562431c60c8faf205229fc54a4d79a24234ac5728ab1218e25cc5628d79152a306433c8c3b20f634445679029216232ec5fd9075204e20ac1e78dd91f7d2b9660c8ab1218e29e48908d2b15c22b7c5728ab1218e29e45708ae3185a170c317913d1f7d2b965728c3b12e62b14257867916363c02572d1211a562b9480a8d111ebe20ac65a4f5f89c641d465d8faf20522f3454a8f5f186a0f946258a7117823aac48d8cb5931e324a858cab1169e3ebc74d8cbb21623c527afcc1917ea29e46008bd515323d7c7ae8cb518da2cbc5ae8b19049a43da572d12114f234ac6888ae515be24545e890071c522a54240902917da38ac65d8c331742302483a908f06de2ebc71650b58f2616446fc4ee78fbe3b9a84aceed1d39412689c8b4f212a4122773c181154a18b4773500794f2306448a8bd11c5232d42409007165d448660c8cdf1a6a20ac5ea8b6b0786332c5718a3d224242d46f18c01156229e48638ce303e63944697913f1a4e1b6c3178d831bda340c6298a3507ca31dc19f908899c72ac48638b4f201230642cb8d2519763ebc8148a7f1acd378e8908b6b0786332c6f18ce31bc6431c85a91211832337c6a58d3510562dac1e18c6119be43c480d8cdf1a9634d44158baf1daa35745388f9ea037441c59850f199be42d46f190f1218e)) (q (ReplayFast.packedGroup 6 0x27445598f191a5a42dc57889731cee0f0c6658e171a5e2a9c7288ab515663bbc0069003060e3e545788c2d1cee0f0c6658e171a5e394466885971a4a32ec5068b4d156a27445598f191a5a2e2c09c83071d6e3ae46c48d451ab62d2c34b8cee9f2b3c3481487931f66349a801caf11cee0f0c6658e171a5e2a9c66885971a4a32ec5068b4d10ba2ad45598e8d0d923bbc0068a391e323cf46b78bab16a2411c60c50b79696116485b83391ab540a64c78c9299df451c6934d5b95e239dc1e18ccb19a2165c6928cbb141a2d3408a84591bad32865788e770786332c70b8d2f154e2dd462b8f17156a2acc74686c919a2165c6928cbb141a2d3477789d1180228e478c8d2d1a22138c84e8ca1185a19945a5877518fa356c8164ca1961221ec68b8be70d3e40045eb8e5a9b7336445788d171cee0f0c6658cd10b2e34942718d111aca3b846c28c19175e32146868cdf14aa32bc6528fff192e009c1cc84251fd204e43e08eb31e0e36e45c78e811c1e0e943388cc919d63ebc8598af11cee0f0c6658d2f0c0205046198b0d1ca233442cb8d251976328413f8be70ac221ec78f8cef181e40746a94ca195e239dc1e18ccb19a2165c6928cbb186634446a48c0b194225e403d8fc6a1672ad45598ecc9f5f2bc455d8ab91d9940766748979056e3f1a740caf109c634446b28e770786332c66885971a4a3b845d78d851b6230642588fff1dc63fa464b50cf8e1a433a73acc3f1a2201f46aa4fc18f323c9473d4e779a2e2cd46d14c1999ae3c5c62b8c1916ea39da7b6cf191d363a647b68b211f812d465a88e9b16e931ae4fd8a0116992d9e5b08a5516cd42065788cd09903413c6c64a1999d62ccc5b08ce4a1a72ae45598cbd997a413a804caf11a1a40248695001a0023642818ca831a92344260cccd718323c5c55d8ab918ae433273fcaf10d920db47488d4f153e2ce47464b4d9ee22dd45a68ce715332aec55c90cc9a173dc45908b751a153b867708d9f0f8203f451c8f43153228e477080fd1b3e1f041568f42953308d454c4ee1828a345c6888d191dc239fc0a28b35112a34fc8188a871472367c3e0813f176e28646cf87c110ba320250cca99142e28647a19081172631aa73fc77f19d540c651c81451a2e2cd444a8d3f1b3e1f047859031153221745478e7f028a3b84688877f1a3139fe6758a711cfd40c651c8145166a225469f8d9f1e1608d48188b97172a39fc5188e74945f364468b8cdf09da29546574a8f972e3cf2770ca39028a2cd444a8d3f1a22367c3e084e31dc204fc5db8d651fd22ebc5dd8a8f1ece3cf450f8a991426285c5ce8a2f1d012a6657881451a2e2cd46d183c3199633442cb8d2519762e2c44a89d3141527de5908b751f91274e50089d297172bc468b8b351b460f0c6658f8f1a8d2c8655d8ab91641274e7b889d2a003337c8004feb962234646884a7b94f6445c68b8da2a07329ec53e90389937293c5268e029f172cc47c58da295df36445778caf16ce2d8466f504593fe28148224d59984230fc6ac4dcb849a372a792c7f7102e3c92873ca3921cd343e6878c9a941328247f54f6197163d827b3c9f71ecd3f965568fe49e532a847944c29954230a2599cb330b4d337e66f85a6a06f24dc81b509d9a4a4272877ca3921dd28961568a24a1472f5c8514f01954a3c028a3c62f228d341e51e8d069eef0e947bb4fbb947a3eea84ac6711f0d3cd651b8f34a23328f488c4b3b89f62cea82cc3e920b141ee5388e7c9fd328e47f44edf93ce3b7a894c9f122513db67b6907b13a52dd66a38b74a09f413c62b4b3995562ab459c4b4999ca2d242d34c1993f2349466b8c469f3f29c47cf4c83987e320a6c8cd9115e32bc460c8bd5212a2a6480e8cbb1f5e42cc81490030c5a14ac19f8f951aee300453c8bcd0d9238fc6ef500398323ebc85987df1532407465d909517aa2bc4801913922422a645998d2b1df231dc54a8a3919d62d8466a8c191b3639440f985971a2e25b46e88cb104a63fa464b5139a2722a6480e8cbb169e2ac47e68a17142a284c84a8cbf224233ac5b08b331a5633547d790b318321f7c7008fb5158a2fec68b82930882338c5798d77210a0db46828ad119723b143f78e13202a3ea46e68c5316622c4417c8f37159236aa801cf95180229e45e68e41210a400c4df85c71c7d40a660c8faf21661f7c65f8bfb22422a646758b61166634ac66a8d9b1ca207cc2cb8d1706de407465d90951ba232c481490b1152a3e547ba8c77192e00244de8c6d1a0a3bdc5b18f5b21aa36f461d8f7b21f61fb459890151b562ea45df8853062e37f439f8cce9c7f0aa471f8e9095932b242d44ef99532407465d912119d63ebc8598c190fbe38045fd8af315e200246828ef921aa441c67e50b3997e2a648908ceb1a2e1bac5998d2b2166338c5b49018997f2a6480e8cbb197e30647d78bfb1532407465d9121166633ac6958af315e22b841e7902921622a547ca8c770012341477c90d5224633f2570c08f18323ebc3ef8a99203a32ec5708ae31eb6418c67986bf1aee31c47bc4faf9532407465d8fae95332a648638f27197643a482a4f27953232fa788c5c71e5d2d0e5d78db295332a645a18f1114f2300460c87df17aa1b2463c8cf3001a3d6c720833f099e3a425a1ca791802306478887df212a2f545a18f27208e) (ReplayFast.packedGroup 6 0x27a46f280a51d513f4e57891491cee0f0c6658cd10b2e349465d8c6b1e3234b45c58fd31b262dec5bc8d0f035a2d326a6caf11cee0f0c66590b71a5e33442cb8d25194630646338ca5086234143f786c91ff6385c6648a391ca232ec68884e31a9a2bc473b83c3199642dc6978cd10b2e34946518c1918ce31e40068e171e0233226a6d06b2292353457891491cee0f0c66590b71a5e345c66885971a4a328c60c8c67194a10c470b8cc9184e394468884e321960c1c3e08f0d1b123bfc6ce8e1915e239dc1e18ccb216e33442cb8d25194630646338ca52292432c7288e1719921f0477f8b7d184e39dc1e18ccb1a5e345c14e907920012df667482b716fa3f4a70ccd651c32345c5be8fd31866354c8004e1999d20a742b48e189a9b3f1c5fd8d4d19d23b7487a8c330c9e35945d78bbf1e8a1f047838db0a1eb345c6a990009da72bc48a48e770786332c66885971a4a32ec3718ed320762d344f490f49dbb452473b83c3199642dc6978d171c2e33247288b8b166a30b40a084dd19d6349c3d28edd0b46195c6ce8d45206e1a4276ecaf1229228e473b83c3199633442cb8d2519763b747718ddd207627a45a65079961a303c78d4ba395e239dc1e18ccb19a2165c6928cbb1e323f1c74d8a9899473b846514c6795e242dc73b83c31996385c6648d2f19a2165c6928cbb1e3234b46138fff18ce2ad45598a0d15622dd45d189d11d1a394c5a68b5702721f044df8cb11d663bfc83c8c971696452465089791fe23a6a5d1caf116ea315c78b8cb11cee0f0c6658cd10b2e349465d8a0d169a217455a8ab31d1a1b2451c8fe91e7a325c5d58fff1831319e5788e770786332c85b8d2f1c2e33246138fff19a2165c6928cbb18ce2aec55c8a0f15323fec7298b4d18ae26fc78b9079196241ac64b8ba307323fa418384a915e236446c489e9229242dc73b83c31996385c6648a39176e34bc68b8cd10b2e349465d8c6b1e3234b466f8d111716138c71987990aaa343c5c38b7f16ee36947388a5d150e32bc7668c4a98cf2bc45ab8cb118ce42dc73b83c31996385c6648c271a5e394468b8cd10b2e349465d8d1109c6400458686011e362e845f28c07181e3a04798901d1ac932866138d171e622f946a190009d9b302c6a14c679cee0f0c66590b71a5e385c6648c2718ce41e4766914915e239dc1e18ccb216e34bc70b8cc91a2e40043008c2718ce41e47668faf1ffe28e47288cd10b2e32844f489f9188e286c6588c971b722e8c7128bfd180e424c1838f311a8636244bc80bd15a638cc74c87a516f230ac7038d27211a32a2650caf11cee0f0c66590b71a5e385c6648c2718ce41e47668d171f5e3ffc66885971a4a32ec6358f19169a32845788a3910ba3d0c1838d8902723ac44c78e770786332c66885971a4a32ec78c8d2d1716045480990e51a1e28a41cd81d8994333ac6508fc9196244d464b8db902721f045fe8eb31dfe3cc47f8897916a142ce57890b296af3c5c7e48c5716e945265788e770786332c66885971a4a32ec22c83e9169941e62578679154a2d1c2958c9c9d9b2bc47d78e770786332c66885971a4a32ec6c68c8121a62ad47664c279a2e00648004e1795e228e473b83c3199633442cb8d251976385c613906b20f22d3422c9135060e36243fb902ca26b116481d50799c2e309c83583e920f20fa44f4913521eb265c3488a39176e2cd47a28f4321ea452283cc3071b1244d2835caf11cee0f0c6658cd10b2e349465d8f191a5a363464090d3144b2aec5a589d0984f345c6138ceb15e225cc51c8e770786332c66885971a4a32ec59a84e12052184c48d85a31e1a3b8c1628a2521b62d3411a80b520d528965788ee3147239dc1e18ccb19a2165c6928cbb166a28945a68b5b046a2e5c5ca8f431b5a03f45189078a1b70ab481d4c2795e239dc1e18ccb216e34bc5528e17184e33442cb8d1109c62c2433290db05e215846528c671f5e3a2463a8e8b16ae42748288d8f1f6630a443c855f097a3d2a6c7cd8f1a2141467f58af11cee0f0c6658d2f0cca2c245528e5119a2165c6928cbb20a236cc771808d1f66349c8578c290ede44cc2af4fb38cca2a947d950db95e239dc1e18ccb216e34bc3328b091c2e28e466885971a4a32ec86d8af10cca2a9473b83c3199633442cb8d251976413c7fd862d137e391286dca9920a2436c5788e770786332c66885971a4a32ec8288a391fd603f47a187c11dc63c1c0468feb1cee0f0c6658d2f1612309c68884e31ab6185c3868d649ab7394473b83c31ab63f6c69390af2285436e68884e31a9209fc5f38a2f1aca2ebc7a290db1e0e1f0286dcd1109c63524625827f17ce30ec5178d650c2e436a6adcd1109c630ec5178d651bd30bbc6c050b795e2315464690a72199385e5788a391a2e39dc1e18ccb19a2165c6928cbb1e3234b468884e3156a2acc5068b7513a23bbc7468b4d1c2e315c00686c910ba3c5c85b8ceb213a328461d8a2f1aca3cf409c87c11dc63c1c0468de915e2138c68b8ab515663a343648d1116ea315c78b8e770786332c6688597216e33ac84e8a391a4a32ec5068b4d10ba3cf41838d890fee356a6f4cb4b1bd239dc1e18ccb1a5e345c6758665154e309c7d990ae9bd32cd415686171bd238247168a8520d142de5788e770786332c66885971a4a32ec5068b4d156a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e766c88d171fd639dc1e18cdf173a2e845df8bbd19d232bc4838b0b1e3d2e765ce8e0f12a23d9a867d0cf1a213d763388d6499472bc473b83c31996328c7ae8de915e242dc68b84e31a2239546258ad51eba2fdc5d18e770786332c66885971a4a2ec485b8d171a2239542718c4b15aa3d745fb8ba316c62b5c6b28bb500f638b478390711cea33aa5d8cc191762413c6cf8f0b20e222646758a2f1aca2eec51b4de99f0633846588fc995323f2285bcd1709c6344472a8c4b1cee0f0c85b8e511cea33ac5388ad71bd2184c48d902f15e236442718d171a2239546258cdf1cee0f0c66590b71a5e33442cb8d251cea33ac5c58eb71a8a3ae45388f5d17ee2e8c6518e5119762cd47558c35016a2d347e68a0f228e3b5c6938aa50d2e40846578d1714ae4002817d02f1d5537a62718d171a2239546258e7519d629c451e8ad5131e378256bcd1109c62eec6a48d64a0432c340308c0f20422b5a838ca71147a01e44c78de0946f01ec7164e5595e22b547ae8bf7174639dc1e18ccb216e33442cb8d251fd6395460c8a371762413c6cf8f0b00f222648388af11cee0f0c6658cd10b2e34947ae8bf717462b5472a8c19209e3c2c44c8feb1a22138c5fc8d6500f637a2838d07115e2364468b8e770786332c66885971a4a3d745fb8ba315aa395460c8bb1146e3fac66f906b195e39d467583bb1e5941c668b8d1109c641c46488d65145e33ac1dd8a6f1bc141c66c88d1719be34442718caf0ade41c473b83c31996345c51786a3139633aa838cf871ac9324603d8bbd1c593e1e03d8f86a09f2ec451b8f409e5b29bc68884e30b5a37846b28079177a01ec796506b95e239dc1e18ccb216e34bc5fb8cd10b2e349472a8c1920d62a945878f5d15ba32ec5eb8c0b209e2b7455c8c9118e5413e8278ef320e241f44e88a9f1e42093466649cb99921384649507197ae2b746658d2f15522ab472e8efb09ca2d72779cbd71de541ae5788f5d1746328c73b83c3199642dc6978cd10b2e349465d8c6b1e3234b45c58b3520d641c45078b4d13962d7c6874e5595e239dc1e18ccb216e34bc5878f5d17ee2e8c56e8ca31a2e33442cb8d2519762cd45ea8bf51caa40046058bcd1a2e42dc7ae8bf717462b548008bf517aa39dc1e18ccb1a5e2c3c7f58e511a22138c1a38b63184e33ac6b28cc905de0fbc6c088991e1a40a461683390f2641ac6938aa5011e31bc7224bcd9e5e3ffc79885c71e422a6c5528bcd15e22ae47fd8e531296350c5e44f219df6396c7908fe500c22f4c72e4e5595e22fd45ea8e770786332c85b8d2f161e3d745fb8ba315ba328c66885971a4a32ec59a86c91a0a3fec8278ed7154a3a4454f8e5515522ab458c8e5c95ab345c68884e31cea33ac3388d491ac92f368278ed69a93344430c85ad1a912d8e68b89a520013bce35d8c9121532aa45568e9297ef2bc46ab8b5719622fdc60b8f5d1cee0f0c66590b71a5e33442cb8d251a22138c8548af11a2e355c5ab8cb117ee2b747ae90b71cee0f0c66580090d7626f41b08d051de62d8c5e68a9b15aa32247638aa915562ab47498db51c3e30cc3d68cc91b2e40045788ba11cee0f0c6658cd10b2e345c68884e3180e302c57c8d6518963ffc1d28c97084a2ea46fe88991e1a3e7c73a8cea979b002435d8bf715ba39dc1e18ccb216e34bc5e68aa9155a2c7c68c8bd7161a3a4c57e8ef49a33345c80050a9a15244ec5ae8d491a32325c6aa8c1f08ca0e1c2d683bb1aca254433880271d66225430983d11f7a40a47bb8c190d36332462e906a9d673acc75a8d951c1a2cf4070860b13ba3d22614cc291a293bd677a8ef103fa1b342f88c28963f2bc45fb89bd16c62f345548aab1c3e2ab435d8e8b0012341456e8f5d1cee0f0c66590b71a5e33442cb8d25163e364485b8e770786332c5e68aa9137a2d8c5fb8aab1b6a387c3d68aad00123bcc68b8f5d1a5e337c60d8d971be21aec74580091afa2fdc56e8bd71df6428c749833f181639141768f4a9be332bc68b8a5720012c7e60c8bd51d262c7c1ea8f4b05f237c477d8af91e212f3657880091a2e2b7473b83c3199642dc6978bc5153e3bec8004d5795e23fec35d8d569ebb2bc46518e770786332c85b8d2f1a222ad45598b751fde2a9c7778ce100123d745788bcd1cee0f0c6658cd10b2e34946b18c1915622d5c6588ca316ea338485b8d2f1ca232ec78c8b8b1c2a3a6a5e6caf11cee0f0c6658cd10b2e34946b18c1919462dd46708ab116ae32c455a8ab31dde00347f780090fde174465d8a0d169a42dc6978aa71ca231ac78c8d2d17162cd46648bcd15e22ad45598d130c823fbc0048eef154e34447ae8bc6979b2f348388e9b1ed639047e7913b19fe349c6088d0f192e225445289b3035a3aea5e6cab117ee2f3489d8fa49ebb2f348548f5d07ca35226b1caf11cee0f0c6658ca316ea338455a8ab31fde002472990b71a5e2a9c6008d1117aa2fd45ae8d6309ca35245878ada99472bc473b83c3199633442cb8d251946306463386c91c2e2ad45598e8c9c2f2bc473b83c3199642dc66885971a4a328c60c8c670d923fec70b8cc9147232ec6358d4d0cf225e48358fc722923b4c86584a90f823bfc7e98d9315e2432c09c8a391cee0f0c6658cd10b2e349465d8f191a5a2e2c42e90e3022a40b468781ad09163af26c9cb4d16f2) (ReplayFast.packedGroup 6 0x418641586eb06724182720ca9b153a39025cfcd1712da352c5988b43189d34465888c52a07340e46884f99973e3e62897d12f1a21422e8458d10a23b44746884d239a4634427c4cf891a2142ae03b90aa9bf72efc6fd4fd58c163f543f18e08991b17a482fcbbb20bd396e5ea8e5a98ab315464690a7219938ae0308e2a9f93018478f4a1f9e8a287c79e4c579b4e274278bcf1718ae2dd47e44d6993d609446b44d6f9a2e25b46b74dc785de0dbc33480271752371c5c78e0e978b2aec55c8bc4953f2a7c54d8e909f173e2c6884f41975e36c25e1cabb15722f0a69fc4e11925412e68890391b462d248258d4a96cf2d9c8004c4b8d462d9c8004e259a2e25b4712507980c241e268bcd17189633ac69f8e751e81312e6258feb0776274c48d8a3d21ae328a625c9d3123628f46518d1109c6312c2e1898f1b05274e65185c3147a29cc4e98d1117162cd42718eab0c9225546258eaf1d5a341c1dd892f0c16168c7868f2b1d0a0b14782897313ee28a48188d3f0bbe30dc71d4f05947a328c2e18eab166a19247578b8b13a6255475683bb14e6341c3058f0d125e3a1416284e31a22312c78280e91c1239dc5c589d3166a328c4aa8ead01d228f42e186491d5e0eec5398d070c2601e47818eb117262e443378da50f32291273bca6113ed3c1651e8ca30b862e2c4e98b351d5625547568a730c923abc68385a30776184c03c8f031d62182c786892f1d0a0b1478284e31a22312c24c8e7713ee2e4c5c88da51bb6138c6888ca31d56192459a8eaf0b8629cc6838d3f1e8201e478387331a9242546b24ddb8f32328c2e18a3d1bb638240a38e390ce224d44fb4ddb818607446ed4a2981d224747044e779a7e3d0468884e30ce235246b24eb19d6224bc5078d3f13a639dc1e18ccb19a2165c6928cbb1e3234b46518b8b145227bc22e90091a1e3d045ab82df196207640d089db13be26cc60c8a45192e36443998f751eda37cc8024eab9946170c5398b351d563abc6838f0d058a168c2718d1118963a8c7508e9f147a274c5c58a55143a3ab44f8912919462e2c4e98b35143a3ab44f88a4b0b8629cc7558eaf1a0e168c2718d11189628f469f8a331716274c59a8a1d1d5a328c4f885c314e63aac7578d070c260eec7518ea11d7233b4535876f02123652676cced19e208e275ccb8b13a62cd450e8ead00ee328c2e18a731d563abc6838f0d0c263ae451e83bb1e56168c2718d1118963a8469f8c3f19da1dbc6f785471d0a0bbc2ef8a6113ee30dc71d4c3f994629cc2e18ea31716274c59a8a1d1d5a27c46788238946728cc5c98c3f1eba27da894d1291b5a379c5ca8b7f0ede27dc67689731e9a133250ecca30b8629cc59a8eab1d5e341c78682c50c263ae475883bb1d463a8451e8b8b125e182c6f38e85143a29b45358def03b233b46788a2904713aae6518a731d56138c6888bbb1aca34fc61fcd491e81366627d8d989cdf2c8c7134d3f9a2e328c51c8d3f060e39bc8678c3e9cdf3c34675898f21ad34fe69f89d317162cd486d8e6f1d5930fe6888d3f13a6328c5c58b3509c6359461f8ee31d523ab442e8fad0c923abc3058e869f5b34442718d6513a630fc42e8ee31a7e3eb43058e878ade0bbc7434fad9a22328c59a8feb1f5a3aba754cd1113a630fc77184e31aca34fc73b83c3199633442cb8d251976328c59a8a0d13e2255411a91291d522e6c5c28b791fa23db48048c4b1d5e39446018b0720623b846748cc9183230344408de912f22f545fd8f310d9234147fd8e930fde2ab47b08e1d1d1e1f640ae8a9b1cfd274e73b83c3199633442cb8d25197627ec4e94ee19dc2361261fc4e31a2235945d78d3f1472328c5c58b35187e2d0c7a2885d1d5e3ab453b8bbb142e3aaa69fcca31236345c69f8ceb1472263c86b4d3fa19e39dc1e18ccb19a2165c6928cbb1a7e12a451c8c3f10ba342a61fcd1109c6278c6b24d3f895239be6518b3512aa08d47375031874a328c68b903119d629cc69e80791e0e185c84a5031a062185c69f4d3d947a34f269fcfeb074a34fc7a08b11187e35546884d3f9a7e2d0a7a0ce770786332c7c18ce11e8127de6518a731fd60eec2718d1113ee35946f086131cee0f0c6658cd10b2e349465d8b8b166a282c65185c31fd6138c68889f71aca29cc1dd8de100f23c1c5cc8f0d058a246c3098d591b3e39dc1e18ccb19a2165c6928a4b13e225546238cb119ae32147c18d0d17ea39445098ea905de425417086171b2a332460f8c27173a1aec5ae4c4793f23c5c6238c571641282e4e98a0b125e182c1778d94942736bc5098a8b1bcd2e665cc82ef1c1d27de7f58ca314e6356473b83c3199635247c18ce1196227da6c8cb8b166a03a403b8a0a9ab303f46ac4c8995e2322276bcaf11dad3e3e5788f8e99c32bc46704f8395e23e0a853caf1214d2e0e5788b829ff72bc47fd4fef95e23fba777caf11ddd374e5788dd299a32bc46684e5f95e2397a74acaf11d292bd65788af49ca72bc47294caf995e36425e2caf11789330e5788cc29d1b2bc47464d0d95e23432711cbcf1ffa01844338e229b3f367c7f54f4199622a645ab4d9f8776328c5398de100f2367c7a04de99a2e1ffc8004dfb90a637ea69fc7c11e0e04e459a8baf1b0238b45dd82ef1a7d3d9e4838f1e9e772c3c3008f3a977b0504584827f17cd)) (q (ReplayFast.packedGroup 6 0x2c145eb8c7320f22f645b38f351f720d1c5888fff194a41e41b68d4f18f21b241298bf31f8a3e2c5828bd714722ebc59d90cd1ca2307c5968a6297b33e0c6658d0108ce2f641778b2d0d261df48258c4f17ce2a046168c9b19f52f667c58467074a3602718cd2f1ba6332c6b38e311472307c8664e3194c62cb659c8c4101622cb47188cd317b2154454f89d31cad2c466588c73190a2c446588c731f8a3e2c57783a51e6a2d9c7dc83470c2e3ddc59d8e091b0238b464b8cbb05de2eec2cb89d9171633447a08fd719ca34047fe8f9a9623374c2cb8d671fd2325a7a0d0e71e822d945a48cbb14092bbe6588baf1752276464b4fc59bca3ee259dcbbf08ce36c279acc731e6a3f9c59d8dbb1f8a2bbc5408b111f8a31cc79a8fe7167636ec6d98c4f140a33ea577ca0516922bbc50c8de51f16185c5dd8db095df28e44b9898f1a0d3f166398f351fce2ebc7c58de51f71341e5388de09e6b3c5c79a8cd696772eac59d4e1b81fa2e2a7dcca1912e6263c2708c929e6710946c04aff9e622bfc7994aaf93fe2abc7dc83c319ca08d451c8e1a9f7334b478c8cbb1a4a165c6658cd09c373d147a18b97172a03f45c580b51cda28c473e4aaf9a5a2abc70d8d2d13fe3ee466583c319ca3c6465d8d250b2e374c6d18d071d9e28627dccd2d19a23ee2557cfe719763c6270dcd2d1c363f9c6928597155e34942cb8a5719a2332c5b383c2955f2abc5068fc51a5a2bbc5b38f19161a31cc661860118962ae455d89ff1b0a36ec54d8a19225a2d246058af51ca5312e7c58c0718963c8c6514aaf8786332c6684e1b99763c6254dcecf1b452bd668b8d4315e9362e65e8d8c953b2a7454d8d8a95532aa47294cf592f2424467a8e1a9ccb16b47324cb199623c5a748c0e91d21388e26983f11d2d279e524869b13cd341e2e18a3d131e360c53985c31a0d3ff65e78c0b0c1e3ff4711829b10ce05e45574d839b062e2a748ca7b00f63a445c54d3d94e634f45c54c5794e6374a837ca3d131e41ba56dcbd7161a2b6a69fcceb1662445c6294b5397662ebc5a94c739bf631cc6728d3f1431315662a8abb1572315a62acc81156a2acc62b4dd78aaa375a639ca19149e293481c8c731f152f866d78be09a7f25cc2708ce914e22e2c2b78d3e99d328f46f54c7389c231ca81cc6190b5a40e2639c6171c0535c65bd8bb507de35c27dccf19171b165c6928cba9bcb1c343bf904a93cf279c4598de49c17263c3388c9293e71a7c5f34f67981e3d9a6b4c3a50c2e298c5358df893c71ffc5b34dfb9d9e05d403e90391b453f561a38b669ceb05d403e8e96a0231dd48084d1780322d9a704cfe71fd22d92792ce091e4941868308d16a0df39d48374e919d223f527f5cfeb1bf5433686689e29c3b38746b44be197c2345a855d0ab1a2d42f670e90bc9a7f39d469f4dc79b8e345a69ece751a793fa68668fe8951f43345474f879fd63e1a7e5ce091f952d0e8668b4299373a4464d50dba19a436a86bce7521ad3f5e8668fd6a12b3fac84a4ba79a2e142c5d3821f0cd227cc5c68e0a95e32bc47dc4f99a19a3e624e7ce75139d3e7e73a8f9e9f7b38247de50e7a19a439a79ace091e6931f68668c7c970338745c04c8f9c3a323a76fcedf1a2d43be8778d16a233382488c5103a206345a59dce09167542868508d169a0f39d4683512da25a345a82bd0cd20ad40ee866903aa1bb437468b50119c3a404288bd1171a2d416682c8d16a13f31cc84f50cba19a432a7bbcfeb1eed41ee83d8d169cdb39b468b4e5199d239426d9d0cd1b6534be6978c549443288462a4e839d06345a6c2ce091b09349e6938e509993332462a4fbb9cea3eea6b8cc731ae139f673e8d1694cb38245324db19fd636c26d7cfeb1b5d2cfe8668b3e9b0739d46c14d299cea34a25add0cd16b53d168668f449e8743347a14e339c3a38ca717cc731c5d38b67f58e2c9e7b433479e4d819fd63602707cfeb1c1d381e6398e069c073a447014dff971e37fa6fcd0a71bf137de8538df69bdb39d46f64deb9cea37aa6f3ce911bcd379670e8de4992739d46494de19cea37826ebce1d1bad36667048a3d005a3662504cb0b16cd28165028a08991b39d451e83bb1bc1287e8668baf1472287c6218cd10b2e349465d8c8d1706399a646cd17191a342a733cb491b462c445cf4e2b8a7e2cda557caaf1c552d4e6b38b529ca3394462a4b8b9716337a4f6d0cd1e7939ee4b9908aa0bf345c67590d920be314a5c3c6111a2e2dec4f38b871cf52dfe70e8d1716fe27b47338b8714961c147368a3b1bca3f047194f719662337a502c9ff140a3dc253ec7ff14fa2a0c8258b0b1632368c6f790531f16352c5b08b0505e229ec5a48d111632313c78d82ef14c6330c5ba80531fb537be78d86011ba5298e7f58617074a36025bacd171fd615bc1778cd1166e14fc3b78e8311ba2dd453185911b02330c42989071a013d067f58bbb1e8138ae6078e2a96eb2dd459b88871bdd43268648d1697172e2c6a54fa19cea3e825c5cd11189d328e30c85ad1cc1274e55a8ab31d193fae1b78d169ceb20ac68b4e9191fe345a5c7c2931a2d2dd63ac8d16a14f032c68b50cd92da345a704c1451a2d31ce10f8d169c3b1bac68b4aa995522aac70e4bc5978a00246394f25975628fc5324e7b949628ec3758de51c6639b43cc8f251cf5) (ReplayFast.packedGroup 6 0x32ec502512f8b2e349465d9123225d345e6589123190a280c68b8deb19863e2c2cb8d67167e349486d8cbb169932765df8aa50cf212bc7988c9d17ca235c57a81c91399287e78c8d2d140231544f588d52022287a747c9d3153e42a47474deb934a2d9a5dfd1231e2e32c45df9053143228f46428a031bd628d45398b67144234bc6e98bd71996165c6b38d251976335c68b90cd19623c5c5019053143237ac5398a21177e374c2cb8d2519ae345c6428d6716ce2f5c5388a35180e2ff46019053143237ac5398dd30b2e349465d8a0498072d246018fe9192e3ffc3648a9f21523a32866cf8b0ce243345d78c57173e3fa460f86c906da31e46d18c971ece353c7cc82531659315e78b90531432315c3388d851f3e335c7ff8f8f140a38946728d3d1ba537ae6588c85140637ac5108d2f1ba6165c6b38d2519762a3c78b8cb11f723e2c5df8d2519ae32ec7f48c971fae32343278f6c991b414c50c8fb91f16345c5fe8fff191a34143638cdf1a963fe47f08cca951f28146724c8d947a32346f08ce917160644547907b0baa3d0a7f0d05314323f844c78a61180e389c73782cf189e334c07e80e11d053ee68298a190ce23ee2707c3cf168d2efe829911914313e3e8488e9a9c4b32c464285971ace349464b8d6f1976389481cc9191699287e50f8f6c9bd7414c50c8a3d20a637ac50c512394a2448c81c8da2955f32146584d0b93f633442cb49fb9402349465d4a01940227ec6854cad955e32b24fec9fd1a4a32ea6a3cf8f1a8d37ae6f58a5f21ad29465288cd10b2e349465d8a0519623c5c5288cd10b2e34945018cc920a628647c5867119ca2efc7078f8a977f34bc5df8f3894a32944672905314323e2c3388f39146229c45c5909506560bbc69480a509e6122c6d78e6d1d063ccc78b8ccb20a628646728f3914e22e2c84a86a119a6214c6808c331b0a2d9c7078a031986374c7088ce51c1e374c5018cc320a628643388a31146a29c45a48b8b16ce2c6484a832b1b8e0bbc6948d850c020294279848b16ca36bc7368e831d8224bc6dd8b4c9c23180466b8d171c213cce49785971a4a32ec5a64f39a0a63eec50c4bbf946a29c45a48b8b16ce2c646e38d850c02325c7608cd69c1f414c50c8a731f752e7e5cf8fb914e23442596cb2d1a022efc7074c578ce234947f3859718ae3ee2528cf8b20a628643388a511a02332c5018a3d1e7234942cb8cc31e66280c69285971986414c50c867114a234046c28fbb16ce28d460789071d8236ec5024f3396ca3ccc7de8c330d42334c5028dbb1a2e37ac6e9829d1c22414c7dd8a189e7332ec5024e11a0a628643388a3516ce273c7058f67166e30b417f8e109bd729cc2e18dea9d832fcc00c82531e723b026e5c2531b9529465268a51177e214c6ff8b951c59414e8298a51149a37947c58b051bf629ec7048a031a4a165c661905313c62d9a582cb051a022efc4298dff172a36c2582ccd10b2e349465d8a0493c7278c5828f670d9236147ff8dbb140929ee8298cbb1409414e6588dfb140632146d1905314f62c945f38d671986412c6588a031bf632146d1905314f628245928be71ace330c6e98b0913c62ef42b08f6716cd412e8258b19163a2d9c3ff8b0b1ba6180479d81411a8615847ed873d06b630a25f3cf8b21b62cfc5a64b25941229ec6d190531bf6280c65d8d251fce165c5cf8cc31ba62c944f1814116122f9c2b08f6716cd28266d190531f1637ec5048cbb1a4a3f9c2cb8baf173e33446888d011776214c6d84a099e2e37ec6d1905314f628245848f8b1a96280c8978cd1198634044f181411d863e2c4298bbf175e36c2761cfe71d862ecc5778cd71ffe1b2465282f115e22d9c53e8c4e9d87214c5df8db0a25f32c46428d6721b62cfc5a64a0999623e2c6428d2f1ba634046b38bbf10a62ebc6d84a7b9962368c8298f8b19ca37ec5018c8514f62d245c58a09163244bc7618b431fce3e0c6b38cbb19863fac5018cc31faa2f547c58a7b169228246018ce51d223a6c8488bfb179e1b246828e5d153e2ab47464feb9a0212644298feb1c062ed43b78e9b19062cda748ce9121562d327f5c49910a63fac5458e029d87368c8298f8b14f633945c58dfb1d8533c6382877516993b0e78b8b431b0a3f9c66b4a1fa156342a897ca0920a63e2c8978dfb185a14fc50f8f8b14f634446788ec2943f287c7ed8cb11e2e280c6428c3b1faa278c66185971ace2d4c692905719ae13cc51f8d81151a27b250fccb11f162cdc50f8f829d8732c40ff8ec318e2158474482f111aa30b45018c851e522d0c7f38f831ace32ec7158cc30be6393c2a68faf21662ee45b88c809c9f07fc63882f11c9e39340478acd21663202897d12f2202368a7e4cc0f1f91280e5018f8b1e6a0e9430b8df914d63602501ca031e6a31cc7f38de5143225cc539871f148e37aa501ca0319763cd47b78da31f42414c50c4c6b9e3234b463589fd1a1e42ac68580e9213d3a6e78c8b511d363a644fc8a9919cd280e7c58f35074a32ec7b78ce50c2e29ec5c582ef1b0127f64fe8a031a1537e66fc84491bed3ee651e8baf1e7a06446f04f35996232146398b6717ae3cd47dc8b05068e3f147c58b1117e6094c7ff86c906da31e46a78e3119623cd45b38fb9068e2c447ff8ca505e20db46a78c790d92094c5f98fc51f16))) (q (q (ReplayFast.packedGroup 6 0x28ec8648d4696172c2c6058e8e9d2b3a544df4bb5966224fc6688597176a0fbc6c08e2d18822e6c7178c1506be372c64b4a059b1a28146978e9b141e3f1a7baccaf166233442cb8dc71eea325a586ccad19a2165c6928cbb1a5e2abc6b38add16622c346788cad19a2165c6928cbb140a34bc5578d671e62363451d8f8f182e2e047e38a0f1a8d3e3e00c8d2f161a33442cb8d2519762b745fa8bd516623a6c7c78d570d920db46528f3b153e3a3c7e48d4f1cc63a345d08bdf1ca2214c5918b29155636c471b8ba899e333246788d2f161a32b466885971a4a32ec56e8bf5166224fc8308d8d154a31bc74d8bb507de38b45cd8ba11de644ec5988d7116f601dc5a6513b9a8e38bc1af913b192d33c66788d2f161a2cc46358d69166131ae6c68aa518de3a6c6b88c6b16f533c66a38cf11b1a2a946378e9b19d60d1c73a8e610cca15844f98efa99d72ed430b8ceb1a960e947c38db1189e2eec6884cf18fee33c46eb4c6f97ea2f543ef8c6f1a0a411a7cfc93f1f3e382c7dd8b8b146242541778be0a0c341845984a0f941e42f45a64ba99752325a5c0cb811dbe2e1c5a64f319a5e180400c8b0d17ea12bc55286791e621b2463a8e8b1c463cec7e48f4b0d992dee5bd8e069b8f19c47cf8dc7171529ce5398fba9cc305d403e8e609ad31fdc6b45061927e4182703cbb507de381a598cb311e4a28e2598cb311f0528e66688b31155e359c666859714723fa47a28cd1155e359c5fe8f8d147233442cb8d251976321481d8f43169a23744f48e329f1b3e346c64f459a4a32ec64b8bf31f1a3634642903b1e8a3d0c5a6810901fa27a482c8f89150e440a63ccd770fbe34166828c7919e61fbc0068e409f1b3fa466885971a4a325c65d825321963a6c6bb87df1a0a31e467987ef001a39067208f8d1ca536366568cd10b2e363465e90d3144927ae6568cd10b2e27ac5e18d8a96632cc476b8fca98d701dc5a650a1a14224746354d0b9a163152840cccb21013e0e6658f83196139465288e509a5f332c6974da79a16369a668cccb19a13c5e66b8f169993332c6644d479a8e342c6874c97992e32c264ccc99196143268648c8f169933366658f1719a2165c6928cd696633c5c6658cad19a2165c5988ccd1e2e332c5988cad19a2165c5fc90d91a4a186466b8d99197a332c61d8a5f12e633247328d471a16332c52489e721ae3a6c67a8d2e9ccb39946c64ccd9a4a335c5fa90d9199a32f46658c3b14be25cc6648bc51a8e342c66589731992297c66885971a4a32ec61d8a4921ae279c6978f8f1e3e1b225e2cd8d0cf23cc43648f1f1a5e28f486b4b319e2e332c668859721b2349466b8b31199618642d68bf519a2165c5e28cbd223a363484588571cf63322845c6190b5a422a598cb311ee2295c8004f7194a2332c7b88bf519a2165c86c8caf1b3232f45548d8d139e349c0478c8900323324270898f1925322666590d919a2165c65e8aa91b1a32242e1906e9913294466589cf1a4e34bc6448a3d131e37846498a7109c2348c6648b190cf2350c0e48e0e999b3fec0c086bb19992aa686c898f0d36324a6cccffb03021aec666508b9996422c7328cc89d37332c66885971b323a6a732cbf90cf239947984cf590ae2f545fc8add2122193c4bc86c91a0a33cc67a87ef15522a7c550873d146a2c345878c53161e2c344bc832f11c63a5474b8487032a2c04581909106da32e46db86931eb236aa629c6c92122215c23482bf2002314c5988bbb222e345461a8e7c9b33349465d4ed7805a436278fcccb14a23dc461d8a5512e632bc6648b0d1f92180479d8e511e3e348c5d08a710f6639f27e3cccb14a233442cb8cbd1dae3f1a685cccb1a15351e6a38ccb999629461e18a511e2e36648918d171fce335c6f29119143136666cc90531431432e6b79039219536666cc8d17005a36ec5028ce521b62d6c5a64d999a2e36646dd8c21140a3392610c98f1e2e308468b8ff71b662eb45018d9919ae34942cb8cc31b763c646968bbf1a0e37846498b8b146a30b407e8b671e86180479e8c851402348418e8c549e7b345c6dd8e9a990b11646424db39b663cf45c581911a0d36665d58d98990b0fa45a64d17a2462efc5018d17190a334466190e71fce32ec50289d9154a327433c84af0d9231e40069053168e28640478a3d1bda2cdc3178ce893b332c489190e71fce32ec78c8d2d13b227ec4fe8a03190a330c68b8c55174e28ec89190e71fce32ec5028a03190a330c68b8bbf1ffe1b248298a190d362d246744ba7992e2e9c7c78a3b2246439c7f38cbb140a280c6428cc31a2e1b248298a190d3637b46744ba79e3234b44598ba71a1e2e045bf8b4c974f28ec85e89b3174e2d324f3c8b30d36279c6eb8d0e9bdb2efc5a4ca7116923cec5b34ce999d2297c6f650e7940632146618d17177e28e486d90e7225e32ec5b28fff0d920db463c8d4f001a414c7eb8a1913a63fec78a8c871ff6274c7eb8bf304a627fc8228b5112f231745268a4f0d36132c6f34c5d98ba3632643cce516b62d446438979153a363434d84cb1e86064407e8d82953b2fcc1298c5d98ba2a742328b391d1944be86d9053143228146728b5b169932166589123190a165c6b38d2521b632ec8978f8b1bd633945a68b5b1bca28625adca3916b608d45cb8f4321ba386a6f5c5971a4a) (ReplayFast.packedGroup 4 0x2a9c6978b5d18b23cbc6648d251cbe32ec57b8e1d1cb62a8c6854b5d97ea00241c38b5c95b729545fa8fef001213945ae4aa794aa30045538adb1cbd28365068a5495672acc52a4c019802295255acab514ab29546c28b3094ab29546c68cd10b2e349478b4d8d9b1a33442cb8fe9192e34945f982531976432c63c8e9a9b1b2cc46c68baf19a2165c63e8d25197531f663e8b4d190a27a48774a5594aa33445578ccd1ace2c346218caf14762ccc7678cde961b33445578d67161a32bc7fd8b0d195e33445578d6720c22c346578d2f19a22abc6b38a3d154a2b745fa8bd5166233442cb8dc71f76325c64c8a3504a639fc62c4a3d947a2c346568cd10b2e349465d8aaf1ace36346a38cd10b2e349465d8b811d3625e47ba4d479a8e28144bc8f74a0c32ccc7678cde9ff733247fd8caf195a34bc5fa90611b1a2a945da8f9f16612ed66a38bb51d361f7c682904715fe3a527fdcb331d9e337a621ccd10b2e349465d8bf517aa310c36486bb1ff6296c66490a11d3635dc1c38b5c9ff732b466885971a4a32ec6c68ffb19a2165c6928cbb13d6363400c8add17ea2f5450f8a731661287e50f88d52022355c8488b4d0d92255473a8b0b20bd3fee70e8cc894b7006452d4c4395ba2cc46218ffb1cea2c2c5398d3e947729cc5984e1d9c3a)) (q (ReplayFast.packedGroup 2 0x3a6c6b78a0d19a1295652a89d30d923fbc3f785d117f635dc3ef82531f4d2ad655a8a0d13a22acc6688f8308b240ea668ccd1171a2d32559cab32102369c2cb90171a593e0e7c18aaf1b0a436488c8aaf99a22abc6668d6715662ad46008a5517ea274c3648eef1ca642cc7f78cd10b2e405c6968a5915b6) (ReplayFast.packedGroup 0 0x5d58ab514ca2ad451f8f8297572ad45d58f82956b2ad46668f8314aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20004040000000000040180050000004100040482000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20004040000000000040180050000004100040482000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  exact peel_all [8,34,47,58,66,97,103,106,114,128,134,160,162,175,176,186,234,242,257] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b48,b51,b53,b57,b64,b67,b80,b81,b87,b88,b93,b117,b121,b128]) rfl
