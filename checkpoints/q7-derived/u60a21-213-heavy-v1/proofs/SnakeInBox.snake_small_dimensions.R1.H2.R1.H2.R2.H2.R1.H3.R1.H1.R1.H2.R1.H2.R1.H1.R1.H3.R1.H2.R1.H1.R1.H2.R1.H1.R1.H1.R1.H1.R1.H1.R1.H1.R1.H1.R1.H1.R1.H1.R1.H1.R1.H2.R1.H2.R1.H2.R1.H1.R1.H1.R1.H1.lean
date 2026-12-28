import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 46173003905)) (leaf 70926621139049)) (.fork (leaf 4210971) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 5218911)) (.fork (leaf 4424105) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53975463)) (leaf 4596271)) (.fork (leaf 96214716899371) (leaf 452637237995))) (.fork (.fork (leaf 48453926946) (leaf 18144022454295)) (.fork (leaf 68726792233005) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1158785629363652716749034913876)) (leaf 110512261111943)) (.fork (leaf 99515801968661) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 742796666782183246296282071052)) (.fork (leaf 68727329169461) (leaf 4588003)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 125909315919971)) (.fork (leaf 69826572574823) (leaf 42951385169))) (.fork (.fork (leaf 118208171532423) (leaf 4407751)) (.fork (leaf 4587977) (leaf 131405666967751))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 57629541)) (leaf 120407194820635)) (.fork (leaf 4391295) (leaf 53188935))) (.fork (.fork (leaf 4227393) (leaf 827006209390692394298373619726)) (.fork (leaf 48934106505241) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4555257)) (leaf 473980461859)) (.fork (leaf 4358441) (leaf 96216999387271))) (.fork (.fork (leaf 138003407790235) (leaf 42414448713)) (.fork (leaf 54494462076) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4309321)) (leaf 4456927)) (.fork (leaf 4571549) (leaf 51132995575837))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 62129722466349)) (.fork (leaf 4210967) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 55433817)) (.fork (leaf 4211023) (leaf 4440541))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 1193447346517305449837751713954)) (.fork (leaf 40669405231) (leaf 48934106112023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 118211393151111)) (leaf 639)) (.fork (leaf 113811198697607) (leaf 4440549))) (.fork (.fork (leaf 470893077275) (leaf 4325657)) (.fork (leaf 4473315) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 56924943)) (leaf 18144022437905)) (.fork (leaf 69827109511271) (leaf 4342021))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 141303956185305)) (.fork (leaf 135805189939383) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4489631)) (leaf 58383297)) (.fork (leaf 95115071037453) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 4309357) (leaf 4473223)) (.fork (leaf 56531679) (leaf 4243717)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4407803)) (.fork (leaf 58399683) (leaf 54712833))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 134702322573365)) (.fork (leaf 58384717) (leaf 4407755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 47380054034)) (leaf 58384685)) (.fork (leaf 136905641205941) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 132507191861423)) (.fork (leaf 473846227747) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 31339772813337)) (.fork (leaf 631) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 44964896879) (leaf 133)) (.fork (leaf 66528440279095) (leaf 96211495673871))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4555255)) (leaf 56892171)) (.fork (leaf 56187573) (leaf 58384719))) (.fork (.fork (leaf 43756789853) (leaf 55777923)) (.fork (leaf 139103053652125) (leaf 1084509830141125496230477217846)))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 57269049)) (.fork (leaf 56908557) (leaf 478275953455))) (.fork (.fork (leaf 453979579121) (leaf 4391245)) (.fork (leaf 66526426865737) (leaf 35736342732825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4268551)) (leaf 846815667870933741150711365654)) (.fork (leaf 461496689413) (leaf 4260119))) (.fork (.fork (leaf 42817151055) (leaf 476799378221)) (.fork (leaf 140204713140347) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 138003542139035)) (leaf 452368769771)) (.fork (leaf 641) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 58384741) (leaf 4358465)) (.fork (leaf 5014110) (leaf 127008827564131))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 633)) (leaf 140200686117039)) (.fork (leaf 1049843277800734667185862017064) (leaf 54628696190))) (.fork (.fork (leaf 4407727) (leaf 452771472107)) (.fork (leaf 4243763) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 132505178595473)) (.fork (leaf 931005867408065628105368862776) (leaf 56695539))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 35738221977645)) (.fork (leaf 46732801122309) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 18144022454287)) (leaf 4260161)) (.fork (leaf 647) (leaf 57252663))) (.fork (.fork (leaf 4358521) (leaf 68725718491165)) (.fork (leaf 101716973658265) (leaf 51133264076869)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 4473301)) (.fork (leaf 70927023825015) (leaf 475188568873))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 18143888236557)) (.fork (leaf 1183547452611514839355532492894) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4260113)) (leaf 134705544077493)) (.fork (leaf 66526426865689) (leaf 47782756376))) (.fork (.fork (leaf 70927023808577) (leaf 475322802985)) (.fork (leaf 24740152582149) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 4276485) (leaf 110510650499207)) (.fork (leaf 583) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 4276503) (leaf 4456873)) (.fork (leaf 4522397) (leaf 4440501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 140202699514015)) (leaf 4342049)) (.fork (leaf 58203051) (leaf 69825364353055))) (.fork (.fork (leaf 107213323526147) (leaf 43488321625)) (.fork (leaf 4276533) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4456849)) (leaf 56138415)) (.fork (leaf 4456905) (leaf 119311039013063))) (.fork (.fork (leaf 4538769) (leaf 1158778375661147563935220793428)) (.fork (leaf 141304358985975) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 89619258433539)) (leaf 85214231765019)) (.fork (leaf 50601672770) (leaf 66528440148023))) (.fork (.fork (leaf 106115691307167) (leaf 467805692693)) (.fork (leaf 114912858284177) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 1119161876109595754168954421316)) (.fork (leaf 458543538941) (leaf 4555259))) (.fork (.fork (leaf 56548065) (leaf 4587979)) (.fork (leaf 124808194449539) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 137997098901595)) (leaf 51944013910)) (.fork (leaf 1134023806189555049689116655690) (leaf 113810124955783))) (.fork (.fork (leaf 55450203) (leaf 55024167)) (.fork (leaf 100615985488007) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 67626341195803)) (.fork (leaf 4506031) (leaf 1005271996146404661023355322390))) (.fork (.fork (leaf 4440533) (leaf 478410187567)) (.fork (leaf 68725718556749) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 136904835899561)) (leaf 55056939)) (.fork (leaf 44535523123217) (leaf 124808731320451))) (.fork (.fork (leaf 139104664330421) (leaf 53746059)) (.fork (leaf 822053845287203943693542785036) (leaf 61029271347279)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4243821)) (.fork (leaf 55073325) (leaf 70927023743041))) (.fork (.fork (leaf 92918464454791) (leaf 62129856700463)) (.fork (leaf 69823350956063) (leaf 812149115899509319876720754696))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 140204310323383)) (leaf 58006419)) (.fork (leaf 4473321) (leaf 95119232573485))) (.fork (.fork (leaf 455724622579) (leaf 4506063)) (.fork (leaf 130) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4243805)) (leaf 4555235)) (.fork (leaf 66527500738601) (leaf 30239992635415))) (.fork (.fork (leaf 450892194535) (leaf 56711925)) (.fork (leaf 1010224360840251973481320841240) (leaf 4211019))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 135805726941411)) (leaf 851768033450251791294591041608)) (.fork (leaf 990414902064898750246514917392) (leaf 96210421866511))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 125907840344261)) (.fork (leaf 4538783) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 54860307) (leaf 54680061)) (.fork (leaf 4538777) (leaf 4555249))) (.fork (.fork (leaf 31339772813353) (leaf 55990941)) (.fork (leaf 1015176725534081272640691126410) (leaf 827006209981051255601953849414))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 99509896421429)) (leaf 4407743)) (.fork (leaf 132506789404841) (leaf 4334095))) (.fork (.fork (leaf 54696447) (leaf 472369652513)) (.fork (leaf 1163737994057491022556762914902) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 58384767)) (leaf 4440493)) (.fork (leaf 4588027) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 757673105447744466510940487698)) (.fork (leaf 457066963705) (leaf 4424089))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 87421711769627)) (leaf 53942691)) (.fork (leaf 4374789) (leaf 99513654517813))) (.fork (.fork (leaf 476933612333) (leaf 681)) (.fork (leaf 4309317) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 4489629) (leaf 41877512257)) (.fork (leaf 99517816021045) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 139105066262651)) (.fork (leaf 35736342749201) (leaf 4243781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 643)) (leaf 114912455172233)) (.fork (leaf 44535388905489) (leaf 55417431))) (.fork (.fork (leaf 99509627953203) (leaf 55827081)) (.fork (leaf 101716973494325) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4489665)) (leaf 85218258313243)) (.fork (leaf 99509359501333) (leaf 48933972287513))) (.fork (.fork (leaf 49796268086) (leaf 103915459813421)) (.fork (leaf 58186665) (leaf 4555237))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 99517815234611)) (leaf 66526426882133)) (.fork (leaf 70926889607261) (leaf 29140078338053))) (.fork (.fork (leaf 56367819) (leaf 18143888220177)) (.fork (leaf 792339658304644129070137081888) (leaf 114912455614661)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4268551)) (.fork (leaf 85214097530891) (leaf 137997233135739))) (.fork (.fork (leaf 130307497500845) (leaf 134702322065461)) (.fork (leaf 4440531) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 125909316690019)) (leaf 1158785629363639204299945443412)) (.fork (leaf 575) (leaf 56335047))) (.fork (.fork (leaf 56630687899719) (leaf 48185458718)) (.fork (leaf 66527500755017) (leaf 119311441764563)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 1138976170883411369896696709196)) (.fork (leaf 68727597867061) (leaf 118210990497927))) (.fork (.fork (leaf 44535523156041) (leaf 114912858316945)) (.fork (leaf 57645927) (leaf 4342041))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 7129)) (leaf 42336097181701)) (.fork (leaf 69823216672815) (leaf 4243797))) (.fork (.fork (leaf 53926305) (leaf 66524279119913)) (.fork (leaf 35736342732817) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 673) (leaf 141304224751809)) (.fork (leaf 48856629288) (leaf 140204578824415))) (.fork (.fork (leaf 623) (leaf 4276531)) (.fork (leaf 56171187) (leaf 86322064891931))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 135804250415303)) (leaf 693292364427837485998026178568)) (.fork (leaf 106115691372719) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4325665) (leaf 141304358985919)) (.fork (leaf 4555201) (leaf 99517816152117)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 62129722695761)) (leaf 599)) (.fork (leaf 122609976598687) (leaf 4538781))) (.fork (.fork (leaf 4571561) (leaf 132505178579089)) (.fork (leaf 54303183) (leaf 141303956299993))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 66528305913909)) (leaf 931005867666333555936184696888)) (.fork (leaf 44) (leaf 4473271))) (.fork (.fork (leaf 119311441764505) (leaf 65424633258007)) (.fork (leaf 69826572574767) (leaf 4440477)))) (.fork (.fork (.fork (leaf 154) (leaf 141303956300009)) (.fork (leaf 4473335) (leaf 4292929))) (.fork (.fork (leaf 4325683) (leaf 442032743119)) (.fork (leaf 132505178546321) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 464584073995)) (leaf 114912724066449)) (.fork (leaf 4587981) (leaf 4587991))) (.fork (.fork (leaf 58384681) (leaf 1168690358751333830316596461656)) (.fork (leaf 35738356211759) (leaf 58384753)))) (.fork (.fork (.fork (leaf 4489677) (leaf 455590388467)) (.fork (leaf 52212482138) (leaf 4465183))) (.fork (.fork (leaf 70926889525313) (leaf 56498907)) (.fork (leaf 29140078370853) (leaf 58219437))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 732911281978543932467369508872)) (leaf 99513654485013)) (.fork (leaf 128107132035271) (leaf 4211027))) (.fork (.fork (leaf 128108608430249) (leaf 693292364427729395758477246472)) (.fork (leaf 615) (leaf 118209782145159)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 35736342700049)) (.fork (leaf 83022322917507) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 51407077454) (leaf 1138976170883411369896294056012)) (.fork (leaf 4309253) (leaf 121510330736797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4440525)) (leaf 4530727)) (.fork (leaf 141304358985951) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 69826438094895) (leaf 440690401997)) (.fork (leaf 1223161534459014884902752075886) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 140204577906811)) (leaf 671)) (.fork (leaf 29138736029701) (leaf 679))) (.fork (.fork (leaf 40132468775) (leaf 66528037642343)) (.fork (leaf 127008023044231) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 1129071441495734758279226654792)) (leaf 101717107974313)) (.fork (leaf 1079557465668652625655670014100) (leaf 472235418401))) (.fork (.fork (leaf 4587983) (leaf 4456919)) (.fork (leaf 72019286728707) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 56630151028807)) (.fork (leaf 112711552868493) (leaf 135805324288227))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4456897)) (.fork (leaf 134705812644067) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 58384705)) (leaf 629)) (.fork (leaf 4440475) (leaf 4456911))) (.fork (.fork (leaf 42145980485) (leaf 172)) (.fork (leaf 635) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 1129071441495734758279361364040)) (.fork (leaf 141303956250817) (leaf 43433863553039))) (.fork (.fork (leaf 66527500754985) (leaf 140204578693311)) (.fork (leaf 4497955) (leaf 85221748859011))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 106115288703129)) (leaf 250)) (.fork (leaf 58022805) (leaf 128108474425541))) (.fork (.fork (leaf 4538779) (leaf 99513654485043)) (.fork (leaf 66526426767385) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 4506029) (leaf 4506089)) (.fork (leaf 64327403610181) (leaf 132506789388489))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 463107498759)) (.fork (leaf 443509318355) (leaf 106115557138605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 443777786579)) (leaf 136905775440087)) (.fork (leaf 812149115309177476872504115208) (leaf 58384657))) (.fork (.fork (leaf 113812943986823) (leaf 54335955)) (.fork (leaf 58384761) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 473711993635)) (leaf 61029942616163)) (.fork (leaf 127007083520135) (leaf 134702322327605))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4473289)) (.fork (leaf 812149115899509316028228730888) (leaf 61029808201775))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 62129454243913)) (leaf 822024830477183337389646970892)) (.fork (leaf 48051224604) (leaf 125906229502117))) (.fork (.fork (leaf 110511187370119) (leaf 18144022437911)) (.fork (leaf 4342093) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 114908697043081) (leaf 792339655980340863884071403552)) (.fork (leaf 4260169) (leaf 66524816023605))) (.fork (.fork (leaf 42682916941) (leaf 136904835899593)) (.fork (leaf 132507192058031) (leaf 69826975031351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4588033)) (leaf 45631544647683)) (.fork (leaf 4276505) (leaf 130306960662733))) (.fork (.fork (leaf 4563499) (leaf 136905641074869)) (.fork (leaf 4432411) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4473257)) (leaf 74225826193411)) (.fork (leaf 130303739076653) (leaf 54155709))) (.fork (.fork (leaf 112706183635021) (leaf 713101823203226734181224775696)) (.fork (leaf 4407703) (leaf 128107668906181))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 132507057823917)) (leaf 111610833232003)) (.fork (leaf 57105189) (leaf 38521659407))) (.fork (.fork (leaf 100616656707719) (leaf 1010224360840251973481186525208)) (.fork (leaf 1119166712108040132263515553860) (leaf 1143928535577249675704961974350)))) (.fork (.fork (.fork (leaf 4506095) (leaf 24740957888517)) (.fork (leaf 473577759523) (leaf 92919001391241))) (.fork (.fork (leaf 58384665) (leaf 4424081)) (.fork (leaf 965653078595662189055595044870) (leaf 125908377215173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 66528037642313)) (leaf 35737953542169)) (.fork (leaf 444985893593) (leaf 4440469))) (.fork (.fork (leaf 67626072629275) (leaf 44535120453701)) (.fork (leaf 4506001) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 47832447000599)) (leaf 911196409186092209084383756336)) (.fork (leaf 57613155) (leaf 131404458745903))) (.fork (.fork (leaf 4571585) (leaf 58384695)) (.fork (leaf 99517413531813) (leaf 4342039))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4276569)) (leaf 105015105904687)) (.fork (leaf 4522451) (leaf 440556167885))) (.fork (.fork (leaf 4456857) (leaf 53002939)) (.fork (leaf 4309265) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4309293)) (.fork (leaf 96218744217647) (leaf 4309289))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 39192829977)) (.fork (leaf 98) (leaf 4522395))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4374849)) (leaf 4522491)) (.fork (leaf 57662313) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 51809779796) (leaf 57731139264581)) (.fork (leaf 1059748007188411278803332268172) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 53582199)) (.fork (leaf 437334549187) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 35738356211743) (leaf 54483429)) (.fork (leaf 827006209981051255601953816590) (leaf 135804116164807))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 127005338427527)) (leaf 30238650343447)) (.fork (leaf 45636067449) (leaf 226))) (.fork (.fork (leaf 4407775) (leaf 43085619283)) (.fork (leaf 4571527) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 1064700371882249584611865968782)) (.fork (leaf 4424129) (leaf 48934106603545))) (.fork (.fork (leaf 42334217707533) (leaf 470624609051)) (.fork (leaf 1208304440598833875861399470184) (leaf 4473303))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4211031)) (leaf 4587989)) (.fork (leaf 673482905652448238364382035976) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 35737953542185) (leaf 96218744414255)) (.fork (leaf 4587985) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 109410601984131)) (leaf 103915996749877)) (.fork (leaf 31339638497305) (leaf 112706183602245))) (.fork (.fork (leaf 122) (leaf 4374825)) (.fork (leaf 96217938911367) (leaf 4227369))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 437468783299)) (leaf 114912858317001)) (.fork (leaf 58384725) (leaf 55810695))) (.fork (.fork (leaf 141304224686273) (leaf 5021748)) (.fork (leaf 1129071441495703231432567619656) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 58384713) (leaf 4301323)) (.fork (leaf 62127843385361) (leaf 29139004497941))) (.fork (.fork (leaf 67626206978075) (leaf 112711552966797)) (.fork (leaf 54876693) (leaf 99509359386645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4506057)) (leaf 4276521)) (.fork (leaf 55528894341157) (leaf 141304224751857))) (.fork (.fork (leaf 136905775456473) (leaf 38655893521)) (.fork (leaf 665) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 57731273269289)) (.fork (leaf 4391271) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4571545)) (.fork (leaf 53778831) (leaf 445120127705))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 54499815)) (leaf 103915996995637)) (.fork (leaf 4407767) (leaf 54893079))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4235779)) (.fork (leaf 4522421) (leaf 807196750615330164414538596358)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 435857973953)) (.fork (leaf 101716972740661) (leaf 140200686117023))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 58384765)) (.fork (leaf 57088803) (leaf 5021876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(monoC true 24 8 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 53762445)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4334095) (leaf 41743278143))) (.fork (.fork (leaf 4292893) (leaf 1183547452611514839356069757022)) (.fork (leaf 138003407855771) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4506065)) (leaf 136901614280857)) (.fork (leaf 464449839883) (leaf 460154348287))) (.fork (.fork (leaf 134702591025205) (leaf 4440517)) (.fork (leaf 4227353) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 51129505521691)) (leaf 55958169)) (.fork (leaf 99516339658901) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 54352341) (leaf 141304358969537)) (.fork (leaf 831958574674898568059919368208) (leaf 56154801)))) (.fork (.fork (.fork (leaf 601) (leaf 4211047)) (.fork (leaf 655) (leaf 4358503))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 466194883345)) (.fork (leaf 57731273482279) (leaf 1049843277800703140339202981928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 836910939368709853920291733522)) (leaf 87421443301511)) (.fork (leaf 140203907735727) (leaf 54319569))) (.fork (.fork (leaf 42334217805837) (leaf 58384727)) (.fork (leaf 455456154355) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 56728311) (leaf 136903762026697)) (.fork (leaf 4227417) (leaf 455858856691))) (.fork (.fork (leaf 69827243728991) (leaf 131403384971311)) (.fork (leaf 99509627953173) (leaf 649))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 458677773053)) (leaf 1049843277800734667185996464168)) (.fork (leaf 136905775308983) (leaf 50467438656))) (.fork (.fork (leaf 140203773452463) (leaf 4555265)) (.fork (leaf 132507192074449) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 812149115899509319876720771140)) (.fork (leaf 935920755438411884356153589818) (leaf 85214097530899))) (.fork (.fork (leaf 4358513) (leaf 139104127590573)) (.fork (leaf 87420906365063) (leaf 1010224360840251973481320742936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 58039191)) (leaf 4555181)) (.fork (leaf 1010214688548219814063071363096) (leaf 4243757))) (.fork (.fork (leaf 25840603766799) (leaf 96218610196615)) (.fork (leaf 4555177) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 585)) (leaf 4571537)) (.fork (leaf 53823291506) (leaf 4407687))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 47245819920)) (.fork (leaf 124801482793059) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 118207768879239)) (leaf 4473241)) (.fork (leaf 137997233119323) (leaf 4260121))) (.fork (.fork (leaf 57285435) (leaf 117110136316053)) (.fork (leaf 4342105) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 732911280207620468745741565960)) (.fork (leaf 105015642808479) (leaf 4342045))) (.fork (.fork (leaf 53565813) (leaf 106115288703145)) (.fork (leaf 464718308107) (leaf 139104664461493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4465183)) (leaf 46843117578)) (.fork (leaf 457201197817) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4260137) (leaf 4522419)) (.fork (leaf 48933703852101) (leaf 1148880900271092483464258715728)))) (.fork (.fork (.fork (leaf 4407735) (leaf 139105067180253)) (.fork (leaf 1158785629363652716749034520660) (leaf 136905775440055))) (.fork (.fork (leaf 57056031) (leaf 80823165411331)) (.fork (leaf 645) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 56515293)) (leaf 56628003282983)) (.fork (leaf 131403384741935) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 140204578889951) (leaf 96217938927759)) (.fork (leaf 55401045) (leaf 4522453)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 1178595087991454503742496538716)) (.fork (leaf 861672762837928402911926845516) (leaf 4522393))) (.fork (.fork (leaf 4292909) (leaf 64327672045637)) (.fork (leaf 911196408632676376074215096368) (leaf 117110136348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 66524279119897)) (leaf 439079592649)) (.fork (leaf 100617059377319) (leaf 24740957921293))) (.fork (.fork (leaf 136903762026649) (leaf 4555191)) (.fork (leaf 4325725) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4407779)) (leaf 119309428007063)) (.fork (leaf 4432411) (leaf 141304358969585))) (.fork (.fork (leaf 4506083) (leaf 141304224768245)) (.fork (leaf 4301323) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 119311441666201)) (leaf 96214716899343)) (.fork (leaf 117111747322053) (leaf 4538829))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 121510062301381)) (.fork (leaf 54532587) (leaf 57730333745221)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4325655)) (.fork (leaf 132506789388457) (leaf 141303956283609))) (.fork (.fork (leaf 120407060602907) (leaf 91818415939715)) (.fork (leaf 70926889607285) (leaf 990414902064898750246649167888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 54843921)) (leaf 4309351)) (.fork (leaf 4530727) (leaf 5014111))) (.fork (.fork (leaf 4588005) (leaf 990414902064898750246649135120)) (.fork (leaf 52883652708) (leaf 4358523)))) (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 470758843163)) (.fork (leaf 4407711) (leaf 53689057392))) (.fork (.fork (leaf 96210421899303) (leaf 931005867666333557036501631032)) (.fork (leaf 4407731) (leaf 48933166964805))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 85218258296859)) (leaf 990414901474535384244131266576)) (.fork (leaf 443643552467) (leaf 70926889607277))) (.fork (.fork (leaf 65427854778423) (leaf 140202699579551)) (.fork (leaf 4309361) (leaf 1138976170440675999679115264076)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 119311441764553)) (.fork (leaf 46734143692805) (leaf 135804653068487))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1129071441200555326253214793800)) (.fork (leaf 45501833335) (leaf 128107668906183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 693292363247137775041065943048)) (leaf 62129454227497)) (.fork (leaf 70927023349823) (leaf 51272843340))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 70927023808625)) (.fork (leaf 55530505150469) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 112705378295877)) (leaf 91819355463811)) (.fork (leaf 128106594902153) (leaf 467671458581))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4342097)) (.fork (leaf 4407759) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4292941)) (leaf 4407799)) (.fork (leaf 140204578660475) (leaf 43354087511))) (.fork (.fork (leaf 4325659) (leaf 139103053717709)) (.fork (leaf 132507057627309) (leaf 57072417)))) (.fork (.fork (.fork (leaf 4407763) (leaf 58384669)) (.fork (leaf 100617059360903) (leaf 127008962797667))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 57826173)) (.fork (leaf 48934106603603) (leaf 34636696870927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 29139004465157)) (leaf 4391289)) (.fork (leaf 69826975162455) (leaf 120406925860891))) (.fork (.fork (leaf 4489723) (leaf 114912858317003)) (.fork (leaf 4555253) (leaf 26)))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 1084509830362490931463398277174)) (.fork (leaf 95117218521101) (leaf 96210421899279))) (.fork (.fork (leaf 136901614280873) (leaf 4227345)) (.fork (leaf 4506061) (leaf 140204578889967))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 931005867666333557036501762104)) (leaf 4596271)) (.fork (leaf 68727060930605) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 106115288719541) (leaf 4211015)) (.fork (leaf 767577834835439090877182820374) (leaf 55630449)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4391281)) (.fork (leaf 59928820162629) (leaf 127004935774343))) (.fork (.fork (leaf 47834058006599) (leaf 64328208916533)) (.fork (leaf 105015105675311) (leaf 4505991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 69827109511223)) (leaf 4325661)) (.fork (leaf 96214716899367) (leaf 84122371432583))) (.fork (.fork (leaf 141304358510783) (leaf 69826975162423)) (.fork (leaf 105015105871919) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 841863304062557166928214392852)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4325697) (leaf 34638307647519))) (.fork (.fork (leaf 4325685) (leaf 100615582834823)) (.fork (leaf 62129453998121) (leaf 92919001325703))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 62129856897071)) (leaf 653)) (.fork (leaf 4456839) (leaf 4440499))) (.fork (.fork (leaf 62127843418129) (leaf 698225385127853240133640929290)) (.fork (leaf 940910596906454227163330347068) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4506085)) (.fork (leaf 53959077) (leaf 42280214599))) (.fork (.fork (leaf 54663675) (leaf 55530236715013)) (.fork (leaf 98416693764227) (leaf 68727732084829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 141304224768237)) (leaf 4210999)) (.fork (leaf 464852542219) (leaf 62127843418185))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4325717)) (.fork (leaf 35737953558581) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 4399639) (leaf 139104127393965)) (.fork (leaf 76425118900227) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 135805190037703) (leaf 70926889590897)) (.fork (leaf 52229017165851) (leaf 30239724216359))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 33538661785629)) (leaf 841863303177095435342177665044)) (.fork (leaf 4235779) (leaf 116008879808643))) (.fork (.fork (leaf 59930162520133) (leaf 136903761928345)) (.fork (leaf 4538839) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 56351433)) (.fork (leaf 4497955) (leaf 55974555))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4342033)) (.fork (leaf 1143928535060736335292688089166) (leaf 4366867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab444c4ad188de121a567c99f03912b3635681b89597160c564c2ff00212b1e45182ff11292b1640d84b293ab274c23283fd125e0602561cac30ec205d44ea4ac3925e06024eec4f113b92b061d08287137e2afe13e8330957b2adc3244abb843209f419883b5096e1da255cc4050a120e8255bc8750b7126fe4df81649383270404c4ab58e0e27524e9c0ab13a527463ba89d09567023c4004ab18aca09ca557c69d07ed2ab607a875c955712740d84aa9865600a2553c2db0e052a9622f817095471eec28c4aa18452193a54fc3a701512a7640a857295370a243604a998822042254bc33d00792a5642485a095270ac436f4a91887a04f2547c79b09c92a360fa861a95170db403a4a8981b61d12543c48d03392a1644385d295070ba43874a818f9214aa53fc2350cc529f623489c894f705e44e44a798f8e272253bc523139129d611889c894e716c426c4a718b6207aa537c5b10c1529b62d8836294d72724046853c92df25bc4e44a6989362722533c1af1391299619489c894c7009c4e44a6190fa272252fc5c71391297638089c894b711744e44a5982de272252bc25d139129564e486831395294e4e480d9139529464e4848b1395293e4e4819b139529364e483151395292e4e485d1139529264e482e51395291e4e4870d139529164e4846b1395290e4e486430a7929064e483930a7928fe2d88072947b1f9c4e44a3b8a8e272251cc25b139128de2f789ca946b0d044e54a33909a272a518c2b5139528be4e5802b049923be47789ca945b272c2e4824c9457205c4e54a298aea272a513c28b1395289636189ca9447104c4e54a218216272a50fc7731395287625889ca943707144e54a19867e272a50bc9c90baa272a50ac9c905d6272a509c711139528464e5846d1391283e4e587cb139128364e586651391282e4e483bb139528264e580b51391281e4e58825139128164e5857d1391280e4e58295139128064e58855139127fe4e5822b049927f64e586550499239647289ca93f7272c12089c893f30f244e549f7817a272a4fac82f139527ce14e89ca93e31b2c4e549ef8b6206a24f6c8150ae603224f5c57108b6126431a82090eb604cc37f877f074a01ba4f4c6bb04b1279e00889e385fe111a4e1c9c309420a1a4f2c7690b0a11c44f084b7076a27944e1898313b20ab41e3828705e212841198111028e278a4f2c27d06620a1a4f1c55913b527864c184f113b9277e278898513bb1a3c4edc8f9066d27664df8875122a244c10c81650b7227124ebc7c90a5609124eac57913a7071c4e8c8ab115224ac49684271062154c1598620939f09f419883b4939b14d4461824293931fac4e449cb8a96272631b8388938f0e844888648938b0e844d086489387201c4e0c7ad137f21d416849bd8b7a11f24ddc6f508f926e60b3847c936f1ebc23e49b58a1a11f24d9c21d08f926c61cc847c935f129c23e49ad806611f24d5c83f08f926a62cb847c934f079423e49a588fa093c0c549a388fa1ccc0c549a188fa0c240c5499f897e14f24cec1d50a79266e2fd853c93330d3c29e4997809a14f24cac8630a79264e0df8672932300ec339498f908a19ca4c6c6dd0ce5262e33e867293130f7433949878bc219ca4c2c67301820f4a4c1c673106a0f4a4c0c6730d9e0f4a4bfc47d034203324bec47d063603324bdc47d002a03324bcc47d111203324bbc6730cf20c124bac67307b20c124b9c67301a20c124b8c6730e760c124b7c7fd0a7925b6199853c92d714f4018824c92d314f42ca824c92cf14f4151824c92cb14f4302824c92c714f4031824c92c30c1404b867292bf0f14066495d819a1084397495b819a075c3974959819a013c3974957819a21943974955819a19fc1824953819a0f7c1824951819a0354182494f819a1d0c182494d8b9614f24a5c2dd0a792526382853c928f0c1423180cc928b0c143de80cc9287037418249418e8e0c1249fc48f060924f600b83049277222c18249398bae0c1249bc2ed060924d638a830492670c1408c800092630c140238000925f0c1442c8000925b0c142d3800092570c1415f8000925306ec0c549278552062a492c0690315248e3ef818a924309540c5491f8cee062a48ec3d70315246e0c5889d08f924660c585e508f9245e17d818a922b062c123847c9227062c41c847c9223062c36a847c921f0e04126490d810a0932485c56104992426137824c920f0f6c1e949058e7a0f4a481c48307a524060bf83d291ff14cc1e948fd87a61e2433948fb87a6130433948f987a60e1c33948f78316044c39748f583161dec39748f3831612e439748f18316072c39748ef90fe0932476c24d00ce14f2475c541049923a612682510a79239e12680c70a7923961d6824c91c71f3c39748e1877e1cba46fc0b90e5d2376414872e91b7160439748d990b61cba46bc5a90e5d2356397862f0199234e39780830199234639787f50199233e2af872e919b1cbc24a80cc91971cbc01080cc91931cbc43b80cc918f1cbc16a80cc918b1cbc37d80cc91871cbc22c80cc91831cbc2118000917f1cbc3c38000917b0934157853c917704ec12648b98f32093245bc4e3049922d60f9824c9167185c12648b186d20932457c01d000122b600084a3060922ae000835d060922a600080610609229e00087dd0609) (ReplayFast.packedGroup 6 0x2fde17883c696371cfc58d89d497eb16b45f9c08b167312644f0c45b177315c45f7cbef06ce2ee25f8c13917e227845e28b3897e325dc4f04bef867624c412c4bed926209625f5ca8b04ea1e725f4c51104361b4c5f3ca8911ca1efc50d84c6956f28cc134844c96932a6424f4bd18d42141c5daca8914822a045da872297c72ab45408531012201045f1853693bf152417c4bc5922a244c5e24bc7915622a42d7827f0402233a4c2ca8b0f39274e4e98242956b2a1410349cd945a03dc0ee4af79562113448285b695db24c412c84ad0c2a2a14497818115da2bdc3cf82f493ab24bc0c0895d12b60ff44ea8ab513992e765ce8376926724cc12c8985020a244c48a864b178e277c5e88649156e2d225e3cbc70b892c3e06b8b0e97cb2ac45088a0b10dd255654e873512a92f8e595819897c323440e74bb190862ec25efc633149a1fea5eec8f711e2242c23a844297b7212c2754bd99012181c47548d78f1610ac13f839704021b340ee805711be235c4674bd7899610aa5eac42b09961b325e9c8eb024e13543034bd19742277a5e7c6c910cd2f3631a875a979723940f049c193820a1a5e4c40d141615b25d9ca891765278627883eb05e202ec0ec815504e2009428a876f0d76192c12c85c513c22f1e1fa847109fe16141a84bc5957627765d08abc93b71cb409689ff081e078410f83e6930b24cc4c289db04b20bc4082864b0b8a0fd427f83510b0a0f1c23882ad12ee27725e1c62506a5271625681f093b3101447888f5122624544ec89c50ad2092c0508a33031d2c86590850297832a5442e893b09792c2e54488e516152efe54488e5037a28a40f04bbd92de2a3c38f4abf93b22afc1434bbb80b628343764b1b81ae2c6a5dccb110e7d2ede20e8312976b2b243954bb38dc62b9a5d6ca8f145a2eb25d8c63f07cd2ebe359854302012eb63a48a2309852eae3cb867a975308642b44ba782da1bbc3ed4ba592de047c38f4ba3852e225c4c34b3395061ae24f2c15b100527a6547896f0e3d2ce61568b3903b2055413880250a2a1dbc4f4864b13ca2cca5d0c9a1139f0e844e78286973f0d4c5cec625053d2e6e19182b697332d0c3734b9782b22df25cac3fd156a14d25c9c9e311292e460ac8b7d112a0ef4451850715cd25de3b484b712ee0ed259dc3cb16760bd25c7c323014d25de4d28976971b28ec3bf856292ef25dc4888649050e2adc5c5c331043209f25c4ca35113d271e20283950a121bc44e34b87952e074a5c2c63501e52e0e11d84f2970309fc004891696ff1d3c2384b7d92de2a3c38f4b7b96ce0ed425b8768960f151458349db930a2c544ed4b79953e227a5bbc88301612dd6237819296db2ab42ce8b6c96e72abc3204b7189fe1a6c0f64b3f967e1da25b7c73f0d0211e24dfc0a1074226fc2b44b0794ea170c5834b6d8a1e1d2a594c4ff07ea1714113806f014621ec30786ff0eb61e9c59481330952095c1de80ad16c92dae202864916d31bc41ca4b6788a2086413e8331050d2d9620d896b021d2c462448b10961f06145874b37966e006a4e1c9c30a492b0e1098ac296732ce411f4b15962a15624e2c45113892d8e4108883050d2bb65768615095a24c412c4b6184b212b430a4b5f85fe12a25aec6e716b710740014b5981461bfc3ad863510ce1b245ac86290e9e1c7401c4b5993460e8414387690a1217cc202888310412d5e37f83a496ab048c1834b53953a2552576caed15852d461f0850103852d3e17f8582969b10144e2c3950a121bc44e24b0794862c1a577c7e315dd2d2e17f87f295772aec1434b4995760a1a5a3c65d0d6d2d1613b85cc92ef25dc1434aef948629f437e8b06965b17145964af795862bdc4e88aef0cd12d0e11b882a968317cc3144b3f876a12da575caeb0fb12bbe5738aef05e92b9e5208ae6967b0c8c1354b3b824a01643d549cb9516272a4e4c82d10cd272e1b7861d139604544e44b3991222cde1318b15828e2c544e182329653028c37f8b290eb52cd62e2864a96472c8c2814b338b8a0d44598c4ff07e92cbe4ee871d00712cb6113806e93830cc44e080a096571f343624b2989fe1e9c1fa81330b8a2c94113825700dd2c9e23785aa964b210452a85989647016439f81250d0211e41e54b218796049402c4b1f864605224bbc9a30742273e3b489bf139e12da576caed042525564aa897712fa064258ec0e70fa92c6e3ec8b198c760314262886a962f1a3c2384b1582221da2583c07110ba2c1c3084b13955a0f9a588c539161f20dc0ef85b3071a2b0a586c46f03192c2e4368907098d2c2654484671442131a583c6ad05312b4e4a5897f12f22b4a571c94b15c52b4e2c684b515a6060a582ca41030d2c0e1068b018e7e0654340872495ff24641af4afd88f624e41244afb91622a041658af982ae23741054af7903611941fe8af58c761cfc43580d7098a1f640624ad7951e25bc44c8313104e08dc252800b15ad2bce495842695e312cc329824295df084c576c86b098a03143ec8aeb81ae1cfa570c6a103f2141c4a58a4305ae1634570818695932b244514ae9953e095c3bf8a3b02612b861838ae103052b9e532872a95b72a3c56d4ae58a0e1caa571c58d03052b863e6819895bf0bfc4514add8d5a207256dc1590e3d2b66191838e95af1c7c229896c95ab1f341864ad3903a)) (q (ReplayFast.packedGroup 6 0x2a242634d7f945a2a3c0ee4d7d945a2a3c2614d7b951a076a555caab063935e6553897b0a3535de553897b075135d65208a890e552c165448b0495fb2a245208afc9ae72a24520847a95c72a045714971954a25e40fb4a97954a25e40a0497592ea2a5c4bf8666918325d454b897f04712a7654e88c1107528fe4fd86ad0c2628fa4f6c8c113d929be548897114dd29ce548897114e529b6548897114d929c6548897114e135c6476862502a218c26b7c8ed09aa13e43184c1b91f6048c3ca8c1a9adb23ec20e84df183535ae47d86ad0c22306a5f8c8fb026e306a587c73f161e06524efc73f17e2277a561c2f5158603142624b4583022d1429a4b95972a06024f2c9e5030135a60c0827705bd359e0c083fd08c9359612186690a3a105a4e8c2430cd2194c4e84b77850e2ddc35b4b8b97160a1a6b1c28705c60a4a5fbc33700721a3c38e4b15866e0ab458a8bf696230cdc01c8b150bb52c5e58b8336963b2c7419b4bf3855a10e45f9882d00a12cde1568039166e0f1a4f0c2ad07d62fda4e4c9c905592fd65fa829b05592ce659c820902652e160f68b8513c1271612c867b138a2c4259ac259166a04126b0c02d0a69357e1d080a10a121aa25b4c0a10c922da43544ba9975202826aec5fd0871356e307887b01452ee65dc82d90c1d2d5e0378b5717dd270e3b486b7138612da5a0cb410ed135663b4804500f9355e01c83eb0bb5355601c874f0e3923ae31284d311d527be31283ed13dd354e31283649aa318944304d4f8c4a1b4a509c4cb0632284a6a6c4cb01d227ba6a5c4cb10a5352626582229a8f132c0f449a782461b644d34987824612144c3496d8246101c4b64d45824615ea6a1c1231141350609188709a7f048c28b4d3d883a065c4c34d3b883a03f44b64c55883a1fbc62a4d39883a038a69bc41d09f934d620e889a9a67107438b4d31883a00d2697c41d057134b620e83ae9a570bfc18889869a530bfc2a88c549a4f0bfc1664d2585fe0812691c2ff0e25348605f826513dd347e05f88329a3b02fc2c549178ffe1cdc48b4d1b8ffe1b6c6284d198ffe1e444754d178ffe07ea68ac7ff0251344e3ff85889a231ffc1504d0f89020dcc62a4d0d864613444d34c7d86460adc63e4d0b86461a1c62a4d098646113a683c32302e5341619180ce9a070c8c3e84d018646170267fc323084933f619183a299f715ac26d8c50919f15ac10088ce99f315ac4054cf78ad60b8267ac56b0f0933ce2b5856e99e315ac1b04cef8ad619b2676c56b087d33ae26a801314252f8626a878117c133a626a875113dd339e26a888499cb135433a4ce389aa1f92670c6690756105a5edc66910362742579c8310b0e2f6c5794cdf8d5a1e3c4d34cdd8d5a003c4c34a578d5a1fa452b4cdb8d5a12944b6495f8d5a08f44af4cd98d5a1b8266bc6ad07a93356356859a984b08846124cd3914a309257fc5eb15fd33461558c50999f067c5094ccd83ce23aa665c43111d5332608d8be0998f107c5f04cc58d8e2f82661c4cf17c133060a788ce997f1a444f74cbd80be27ba65dc12f134d32e615289a6996f10cc4d34cb58e82261a659c36b14ad32c61a28c7c995f214463e4cad808631f2655c17d12bd32a63e9895e994f01e462a4ca584be3152651c70b104132860d387d4993f1bfc0514ac390d62b0a64ecabd15752d665ac8b1a960f2a5447d899d160d2ebe5428bae956f2ac455b4af995022be25c6ca8517192e2654f8b8899372a842044c9995421aaa64bca9f0009325655180b695332a641ff4c9395321a92648ca990ec5323e542880e991b2aa41f94c8b950211da644ca810fad321e5408536990b2a043914c8395360d6a640caa3088931fe55181fe98fb234c3724c7b95021ba263cca8b0ee131de54584ae98eb2a143594c73953e10d2638ca6b034931be558866e98db2a7c0984c6b953e0a9a634ca850709319e542808898cb2a843a94c6395420c92630caa101d5317e55081aa98bb2a541a54c5b952a074262cca950091315e542856298ab22b41f14c53956221ba628c8fd0c1925864b080b2989f2a2c09f4c4d954614b2625ca850201312654f818e988f2ac41644c45956216da621ca95010d310654a8382987f2a543fc4c3d952a080a61dca170e1130e654c83b2986f2ab406f4c35955a124a619cab30ef930c6540820a985f2a5427d4c2d955a1a22615c8fb0e4130a654087a8984f2a040ab4c2592361ac2611ca9b0e4d308654c8520983f2a643e24c1d9532196a60dca4300e1306654a85f6982f2ab40204b9b9502060a603ca2d180d2e5e469843b14c20e2c0ac8b970dca2e6c1794c1592f62a9c32849cd951e27325f0c8ef17c1276654f89d897972a245e54b7d94c22df25d2ca8f17492db61608b6c95cf2a245734b25953e2c92609ca8517bd28fe4a78a3e93df27f44f74aff945e2bfa5ddcab117752f265428bc894232a7c3988a1108fd3046556874a95b725bc56d4bbf88ce2efa607ca61172d303654f88f111ea0bdc4fc847e981704cc3d3875a981310742824c07951e015c10784c2980b2a2c35f4bed95020dec133853696372c6c30a84ad17d92b965208a8903f22b92601c9990eed300644a8bff85fe19325fec75f17592fee21c875b0bfa18d25fcca9901f12bce2a988a915e5279633586d106ae2792588cb110e7d) (ReplayFast.packedGroup 6 0x25d447c8777133a2fda753c2831a153a962b3861f190a178c5c7843b151a0cb45878a5d059e3a0c6da4ea385ee33a40938b0a9d4324bc6e04e9f93a624bc6b34e6d94ca39b274ec61f14ca2f4274dca1514422b9459d4e998c3e2f7c4f38c849d2f2d8474a8ac515d62c644978d669d2b22ac5794e9395ea36fa5dcc58506a22cc45dc8d5b179a2c6c4e48dbf16322d845754e9196c22baa747c279184d37560068dd49d1b2dc4745c6bd184d3a2651489c09d0f115c6134e85921e0ee41bc48e591ca04b466581b71b013a0e5248c049d0329846078b93171939fe6a785109cfb28440f78a9c9cf7289c1cf8d829cbf296472f4e79944e360273bc09f1b0530e60528619023a30e273ac9ef198d39ce61585e89ce31e0c61c4e6f91e223dc0fe4a099412281c6654e6d8dc62ed260ec6bd0bf23072735caa3164933166898cc49cd3288c6be4e67957a2ea25a6c451035a1be45a64e65835a1be45c04b5d96ba2b9a731ca21180d39865c5814b00fe244272fc20d177939765c5855b09ea244272dcbb7190939664f1894e9caf31c42054c298d7a30a272ac90b0a52393e5188e4e9c7b22ec71e4a0f917623bc41e8529121e330c5078a0b199603fc6be4e53944239466f4809b1af9393e2df8afe9c9b35f4725c7b118f5392645a82151861391e5f38b3a9c8b041c63d4e4395362d92720c07f02960af44df4e3f9446361a71ec9f70cc2330a600cc0118ed38ee4f988b91c4536264d08d88922f344c46489f114462f846c38c071242245a71cc5f9186d38de29489f11176330a71ac9a513462e2c488c911158138ce5a288c31bc926fe4df8ba91223244455e4e31957a2ae2717c90b0bf22c4a716cb550cad38ae0068dd49c5327cc7114e279ad22dbc5904e25820e30a2711c4751979258650089609b9b30ac44c8c849307260c6e64e2191f22c5a70fcc8f1c3b35243664e1b933a01b46b64e19978a13c270bc60319961abc6134e158ace3212709c8c9119a2d144e94e11865a35fa707c95d1a1938364978d67172a2f6c4ab87f113a5277637c81ad13b9382e0fc879f19c22bca704cb57179a16144e4835116362cc45964cd19162223c57c4da396f2325c6d183cf057633bc54e4da396f2325c1e78c7e9b0b2d144e94bef9ace2e544ab89d293d727ac5f74e07931a04ac6f9c80d1b2538162cf81630f3e299470082c71c0937d65b089c5115624bc6fa8aeb163137d64588b611ace37d46b388b116c237cc6b38dbf116227f451688c306ea27d45ca8e070bfe21a46898be11b0a03dc07f8d19124a245a703c38b13ea0dd42838a89116227f45168c7b18621ec422b86450d5e3614090829f08521b3468f89ef11d6339c5f08d49120224946b8888d1b161ca42f38df117b629943cf8aed087637bc1808a93171e381c6d18b810a3e3342703cceb14322c3c1638c77155e33426f9c9d312ae2e541f2875f020e361414f8bc318f537d66fa88b107ca1d7c0838d851be60a7a6facb9512ae274c1ba8aeb158628846c3829f1a9e37d2702cae714920c04701cb8f180938062838a650f3e35d45ae8ab49b8335a46e04df79a92312c50982fd1bed37fe5108d809bfb37b45734dfb96c62d026fccbcd170a040c5ab4df7864e36326facbc31b02191463d4df3978631ea6f8ca23189537be576843b1bdb342c1804deb98f619146f4ca211b01379e4a68c2a9bcb35a45784de39662327c6ad8de11baa302a6f0cb31193e356c0068c0a9bb335a46ec4ddf94ce2bf26eecb951ace230c4e94dd993a237645ed4ddb94ce2b926ecc8c316892fd65e78bf5179a327c58d4dd790be16746164dd5917227e465e49c788a2271a6e9c8f91621374664b8b89079e2a726e7caeb163137365a088f91639372e35a8c649a2f345c1a14dc99682371e6d38b629b8b356c5d8c85f1761370e4978d69119a23246e04db191ee23c46d88d5a9b832f6c4e88957168936fe4668dbf1192255c4e9892f1acd36fe4978b9492a324c45b0494f9472315a6b0c931125e33724a2c8c913a62334498892f166a2d142708b229b6f23345ed8b4512622c8459a8db69b7336e446688c911aa17a456f8b5b00221b9c64389d7128a25242b38d6112be27444a78951156936f648a89131b772ea44df89a1157936a66d48b4495e724b45794db993be1a8c4f28b21126724cc6dbc4e116dd36d61fd843b190a279c55a4db394be35d26d8c14511d21e826d7c3b1177536b652f8217041a36ae6ba8ac7177936a66b4895715e1369e48a891308a22d325d6c4ed15022eb45cf86e897232a2452f8b9095df23ec4ca8aee95c32a045448ae09b4b28b4547832d09852ec6556890b17612b4e540899915a5368e50084cb0bea169261dc123065e30ea638c8d109020984638496186460edc4b04da1940213541a485a49b3f1ab432f896098572344356874d18e127fe4ff81891855367650081cd0b49366e29389609b3323443468c709b2f23440728c709b2b23441f48c7097bf2a1430f843b17bd2ade5158ab697bb18fc45c8bdc974f29045448441174d2c264728b08966725445994d93955e05824b9ca9312e605aa6c8c8e5151218026c7ca930ed5363654880d2970f23dc5c34d8b91e22a941734d89954a25e427348bf950622fc39c4d87945a2a3c02b4d85945a2a3c1aa4d8391ca2a244364d8191ca))) (q (q (ReplayFast.packedGroup 6 0x289c6c18757175d31fe636873518e53b7650e8473191d3afe5a18c5c982f22c45d68b9515d62c625d6c1070ebe2eb26bbc9b31aed2cae4a68a3d0fda30aa75eca2717ce11cc68887b5191d2a7655189c9154a1fb459c86f317e62a7435a8c971522316a67ccd2917e53aee3a484731c3d34a621686b5173634a40084e1d94462ff470e8bae9c3f288c70f8d7c9d5f3abc76c8eaf18e23aec4978b61177233e45308b1b12563a4c6e78ea5139228e44a68e950c3e1a8475e8ec31b9a32147568b0f154a0dc43f685e3113200440cc87bf14362ce46818ad91a0e2b744f18ad5165635144fc8ab518ae2ef45d28a83108e25045518a8d0d26305460b8e0905ee3afa67ccb611772271458d8e931b9e3a944e48a39129a3a5430f86a11d3a37346428ead154a1fb40088b3913c633e46e78a21115222ac7498edd14ba2c3c19687bf17ce1e2c0938d1117ae33b446786cd1a3e236c62789cb140a0d1c67287ed167227e463f4edd8fda2ce44fc8a2114723a4c55a8a830b3e2c3c19687bf17ce1e2c0938d1119da33941a38c4f1396281463f4ed79dae321276dca2117ce2f546d24ed9925e3b4276bcbb714c2002c5de4c9b9572007c5d449ed885a275a72dce5b0015305e216857f192230cc4cc8c170f4625d43bb49058efe095c5e04dd19ba2304a60dc99d0a8a306a6e8c94118b1235e6728b79167e28dc2788bf699f327e451088a91156373c7498a2d05ee33e452e8b0f065a1efc5f3878b024e2f5c6768cef119e339467486cd11ae347c46d8c4f139628144938dd1170133e65108a39129e2ad45518a830b3e2c3c19687bf1d7f2f9c3c5812719da33946278a0516f131c65b0892f1207240c5ed4ebb9d5e3aec4978ed09d773abc4978b611d762ee44548a61163624ac7498dcf139222ac51c894d11623af47568c711b9e3af475688b114723a4c4e48a611d7e2bac58c8b9511c2237c46d8cf91d7a3ab4458894d14723a4c5fa8a6118561fb459c89f905ee309465e812710d22d9c5f38af9161e08342cf82cf177a22545ff8c771362241267cc1530bba2ef41068b0f17ce1efc50d878b024e34446768cef19f217fc6278af9140630946748b3913da0c9c2898c9b17e605344238c689d7f22c46e7894d115222ac7498ebf185617745de820d161e2f9c3c58d11119e17fc7224c719c12050c7618b0f17ce1efc50d878b024e344467688cf19ca17fc1a38e4511be236c57c89cb189e2a6c5028a0319d22a4463f8c2b18e2054c2ee863d08c217641168ab5177a2e945b28847127a25043498975182a3242459c8b318f61abc76ac9f513fa23bc6738be1184a2f64769c9251b153b464618b6119453b3e23380371b213b364a68371133e25b46cc4ecb9d9234e469784f318aa0a0c5554ec98206084462a4ec78b3e320a762c9f9184931fe6778aa50fda2ce40bb83b118fe2a746244ec394c208342cf8bbd1d832e4c55a4ebf91621fb459c89f905ee30944f788691c8a330275ec94d147229842838d890bd22b7c5ad8c2b112a0dc45d28cb69d772acc6fa4d9f9402367a75cc1030422342a6e7cdcf1d3d3ade57a8e9e9d4b2b14481cdcf1acd250e3cf850715cd36263cf8ae699472bd45ca4ead95d62b0a75ac2f719793abe5b08eaf1d6a2bac58c8ead16c2328c6c48ca316c22ee44a18b1b02b2303c74989c91166298417985dd19ae2b3444a89e317fe2e5c4fa8903087604b47528cbd17ce2ad46348a9105ee2c3c49c8b39190631dc0a68a4b13722d4c707854f18e5240e5b3843b17ea26cc48289030bfe21a46888ce917ce2a4417b8b0f1672320c51d8a4b18d2383c0a6854f1d65240e4fa88b31392309c35e8645170a0a345f984ab1205250e6518b6115d62e445614d899d26382460782f31a0e22545ff89e30bba33640058d33168634b456a815914c22bac4598b1b17ea255c4958bb908760e2c0a18b97172227d46098ab51d022b0c55188570afe29245f98c83161e2f9c09681271a3a1144674842f152236244a189b31af2112c60c8aa91aaa2d04559817716c62eec5d44d89994e040c34c89751af236245b24eb592ae3a7c7488b189d672d4c639490585963554482814b19bd309617b8ce8920736440938d1119d2012c17b8b39147604d46348aa3188524165a38b409d1f1af47474ca3956637d2754cdeb0f62026c63d8dff17ae014a68fca191b49320e1678c049d632eec68e842e97231e7c5c84deb916228846be829f1a9e2f0c6f54b5d8f3e2d72752c9fb147632f417b8b3896bb10ec2838b5d18253a8e4fc8ea29d5f2d8474b8eaf15d62c647568b6115d62ee44a5856716363a4c5fa892b0876187c74c8e9d190a2b0c0cc8ad5181e27145108ea51d623a942b3861f190a00444f18aeb1d3a2b0c74c843b116e27d474989c919060a7c6a789ef17ce0bdc5878b3914ba28ec6da4c83944222dc4fa8d7f14422a8c74989c91d462ce451d814d156a2fcc52e8b0f0f7e2f9c3c58d1119de33e4732804b0b1e27b409a84ab02ee310c64c8cfb0ef2320a758ce090afe3ac441e829f1a3e353c5b38b3f085a252c2b38c8511322b742f18d03176e35547548b411566342c6518a87063e2f2c6568905120606f455389b3184a2da2758ca21156635fa757c9571d3e3a4458c4ead97b624bc6b34eab96ce092c5bc8a3313813aa6278810301de) (ReplayFast.packedGroup 6 0x2b146fa8e9512963b641c589f111922c6c509850703f23b8c4e287f11a0207e4283894b085a2e6c0088adf15ca296c587832d1c3e2a0c4498cf89a0338243f88a2319ce2c3c19c81f90a0e29044a5838b116e229c4f888c3161e0b1c52d8ae50bd20c0456f8b8f1a02342c0088c8318ee264c5cd8a450b6a35844b9899d1542336c4738ed50c8e182445f8c8e94272d845758b191ace2b146fa8e951db224ac1c588b713e223245dc8ac3144e284c5b08aeb1586289c58c8d67158a231c6fa8e95116e3b6458d88c913922fd44f888c3177234dc5f3812d0f16049c6888d1d16ce33d467b8ce90f6a10bc5c38a911b5e05644a5838b085a13a464485e3113200445a78b3f1bda2a0c4a08ce318e937b61c58b1b18fa26cc5978add133a337c4d685ec9b5f38246d78a83038237b463a4daf82b236bc4a5838b00160bcc5db8c7d19122a9c54d85b5170a13743c18c1e9b5f2b6c5318ab308a235545a084ab16c636bc5d44d3782b22bac5618a271772252c1c588a713922c3c19c82cf14b2397c00585dd112a0bcc5db8d3717fe341c63e8c851912320c63b84e90b1a16d452589b91c1235e466f8aa1072209ec4cf8cdd191a35ac70d8a91167233a434a86470c1222fc63a4a13938a1fc476d8b0f06720b3c5098e091ca230944624ce793e21fc451188b713fa23bc1968d1f1c3e0a7c21486cd13de339c5f08c251daa35246c58281036e312c49187b70eae3b84312843718a13b862a68cea9ca3049c2148e50918b22dc4fe88c511de339c5f08d8b124636846754a13929610b42748b9b0bc622646818ea71d722b744ba8e75133a337273ac8b70eee12d45488aa51ce937b61908bf29b5f0df46d74ce39546316a753c8731d4d2b2e5658c5a9beb2d8476c838b116e27f45758b1b119227244f888ef177215545f48ac30a0e37d450a8a23143a28ac4e28b0f0672338c3018cc3197a31ec61886bd0d5e37b466582cb05ee177c5094ce3867205642838555071622dc46489c919c60ce40ac88c9139227c445b8869119233a45488b6708a22fd46aa8ee10a0e11046d985e906022e3c6418b3f14962cbc4ce80231ad53b867048c250bbe2ce45bd84f117ee267453e8b4116c634545d44ce398f61af45c28e5f001622541798b5b17fe349c63e8afd18ee0a3440c898d099a364a6facb6115d62fa45618555116e27f44538ed9163623244e489f111de37d4283838b02b2297c67189371b5537d64e28df51a3231ec61887b10d5e39a414f842911d627bc5f08901124a3b82509c9251ae20c5c6c54d1590f22bf46a5cb0d17e134662ff8ef31a26347a671c5070aaa22dc4fe89f111de232467186bd0d5e37b468c88b71daa21a268ccc311166191c62583270d2a32fc4f78d19062e3b4c6634ce399c6155445b89f111de31ec2ff886900a62f846748d49191e312c3f08d4a99c7141c2aa88b7114e27c446188c91de631ec35e8ded1166191c3048ee69a9727f43948d4b19ce338c68a8d8b124624844928a1317b21534342828118a61d5c3db8d1a98a7363464088ff18a52fa62aa88b713fa27c44778a2717d22f9c0938d1119c62f8467485ff0f6a31ec4598c4b0d5e1ca46778bd897d3289c2aa88b7114e27c44618ef318f619146c0878b1a2233c43da8ee699df24046c64ef393e2230c2d7805319e235247734ef196c224bc7784d739ae636ca60bcd751ae70a3c6b94ef19de2255c4e98d671d222c62778ceaf1b9e3a947788bb91b9e3a4c58d8c170d4227cc5dc8dcf1de633bc5118bfd053e353c5854cef972a2bac58c4ef39d5a141c0fc894d176a296c587832d1d762e545758b18982f271460b81f909d224ec49b8ead1c123bcc513894d0d4227cc74989c919de289c4f9894d13921efc5f38be908e61a7c3c58baf19da2a8c34a832113962ce45f98aaf165622642ae84611912318c2da8d7699df2c3c1068a591cbe002c2ee889515aa2edc5958bff19122ce46418a9b0b6a1a5417b8a49170a2ebc6cc839b0a22191c5528cef1aa2339473e8c3c9de72e545758b18982f373c3508bb9129a2c6c642801115be305c7498dcf129a1a84642819915aa397c58789f3115222ac5f3878b119e25343508c8503322b5472f8b0f17ce34443da8a271d26272444c8b2b16723af45d78ef3085a289c4a686a1190a00445a788991d26237c46d8ebf149a29646158b0f0f7e2f9c3c581271a2233b46778ce50f6a313c5d78a0515393afe46d88df085a289c4a686a1190a066456a8011169e178c7498ba5177a083458787bf17ce1e2c0938d1119da33bc67287b5189e2ebc5028a9d1b9a294c56b899f1a193bce34a8e08982f3ab42838db29de33a547788c17138a22c44f98bb91636124472285ff10d2014c6888ce91a9227cc76e8b0f14b20b3c106894d1d26272472f85dd112a0bcc5958bff16720bdc7048ef3088224dc7568c8318ee289c5248baf191e30ac3f0837117e602546864ef39dba2c3c7798a911d26289c75e8d83175e323c5878aa90eae2a8c3f08e5f1c122fcc00586b51d7d3bce6d68eac9de32e545758b189ddf2a0c5498d0a9ddb2cec775c1f914be2f42774c507129610b42748b9b0022066456f8ee516093b9e6258c8f0fc222fa772c16d0046261a771ca5f176937b67048df9088237b46d94ee1803235ba766cecd134d31fe3b38c7e9dbf)) (q (ReplayFast.packedGroup 6 0x310659d81f917a2299c6de8b6316823552777cdbf06a22cc459a84e116de2cb47748b3b193e2f345e78d551b9204b45844d5f9abe36fc1a88b31166a13845b78ee916762f345e78d551b9204b45844d5f965a357c5e68bcf025a37246aa4d5f96162cec28381f917a2321452d85e3113200445808d0315ba2b7c5828aa91abe2a6c6aa8dc903c6032c63a8eef1885357e6af81e3019631d454188931a1635745498811188225d45488777133a2cba6afcdc91aa926365dc8cf10b0a0d445988b3509c227cc7578c9f179a34045e7898d1756357c70e8a2313e6256c4ae89d513a62c645b78b21168a2ff43af829f1d76353c5808b0b1dc538764e48e1d16de36fc58c88cd12962f345e783211a52288c4f988a71db6284c45f8eed0f2534a659d8d2903f2296c5e84d299602347c41e8dc91aa938766f881e31b9235526afc58506a22cc459a8eaf193e2f34680898d1756288c67884e113e62ee45968d5f12b625744bc897b12fa25fc4e98b6f16422ca470e8b449abf27246df8b6f16323ba459d8d5f09d21a844a58edb14262c0454187e1059e34a46ae4d5f9be23bb43da4b6988a224544898b691342357a62ccc590831390e1a88b31166a13845b789d512963bac59d89a513462f345e78aa306421a546ae8c0b1aaa31945f3812d138e37ea73fce7f175d22ce45989c9119a2dbc5908da89167256c5918de49bdb36f45b14ee39676296c7714eed9a222c2a774c6a11dd126365dc8cf10b0a0d445988b3509c23abc64f898d16de36fc4a58bcd179e35546e48cf91dd926365dc8cf1129616141a88b31166a13847578c9f179a27244ad895d13aa274c5b78b21168a26341a88b31166a13845b789d512fe25f44bd8979129627cc64f8bcd15462ca419086951aba302c6328ebd1676297c0fc8bd0931b26344f98a27175e1ed46888b0a931b2cec52f81f917a131666888b0a98c3141c6b94c6593aa2c644be897b16022c0c1678a5918ca34fc2ee89e89a7f25f44bc8acd19ba01b45924c658eda0e741c88c6518ee34fc1bf4b2995461a844a58c9f179a0d445988b2d09d210b45cd8b290bc6226400886f3167a2b745a78d5d096a1ad44ce8c6118b226346b04cf18b0a0d445988b3509c227cc4538eaf193e2f346808bb919e2232446188b716de2724590895d12f225ec4be897f168a2b1474a85551bda16141a88b31166a13846788b6f1d5e327c5e688c9139227544618b2112ba2d145628e9517d22cec2838555163226944d1897f12fa25ec4bc88b713e6229c5dc8a5f1166297c28389f31ae617a41808adf15ba2cf46fa8b03143a390c2888c4b191e2a8c54187e11b963572459ce091166297c2838555116e27cc64f8bcd15460c846ae8b4b1bea2c0c50e8ed9193e2f345e789c716c62d046aa48b39166312c5e48a1d15062c045818df515be2ffc5af8d2715fa320c63b8a4b14922634695898b10f231cc6c98c0b154230945e14ded9756288c68c8ded18f6312c64787b10d7a2a8c54187e11cd22dc46ae829f102231947218d2d01012f0e30488be916714443238bc311652d2e56f8b4b1b6624ec49b8c649c872f0c4f78c311522390a678c58506a22cc459a84e113e627f44538eaf193e2f346808cf10b0a0d445988b3509c227cc7578c9f179a2f3c5dc8edf1482297c46388cd16de2c846d48e95116225cc46a8a5f148225bc5988daf128a25342838d730bd22b7c44a8bbd174a114c66d899f197525ce596897311aa25bc4f9894d183a32f417b8c0b147a1fb45958d990bba2ef45d284531d9930765e68bcf1b9235524b9ce1302b22ef400582f30716141c5ad8db315fa24dc63e8973019619c465e85df1aaa2d045548bc509e223dc4798bcd179e0d445fb82d710f22afc5b18b471b7a0b2c1be8c1d18862dc409a828d1ab925ce5e68bcf1b92355276fc58506a22cc459a84e11d5e327c5e68edf13920d445988b3509c22dbc6df8973167533c65d58a2d144633c44ad895d13a62dbc5908de5168a3a544588bac99e32724466891316de2c846d48e9509da22c46f68c4b191e1f846718c3118f61ec422b86450d5e39a435e8121053e10a43668cf119e6354c4f788eb148a22fc6c789011ade37dc446854d19f5338e2d785ff19e2344c6d288be9c9b180c41e8e4c9bdb1ed42888d13178639326d7ca5f02b22ef4005850716b635ca5c3c50702b2297c6b98adf112a2ef267ac2f7181a34de6908064918f297c4f98bcd0b0a0d444e4895b12ba25e44be89d513a62c645b78b211bca2d1474a8ef111621244434805319d2141c6a48a911dba2c045818df515be2ffc5af8db31ae624dc7048c83184a292c5248c73181536a66d48ac49dab04b45854973993e33e46e48bcd1aaa2f3a522c8b118620c9c6744cf9944e04b45854edf93e6327c5e683511662256c4ae897b12fa27544e98b1916de2c8459d8b451bca289c74a8ef1116212442ff886900a63af46888ce91a922c045818edf175e323c52c8b2d15461f845418df51aba2d2c6e54d019d26272457a89d49dc707e44a58bd09beb22545de4ef19162041c2488c7a9c8b22c47224eaf9d5e3bc44978df493e3229c3f88a2313e2230c6f88c8f0fc21a5445f88c50c11284e5118e1f191e026c3da8d111b013b6630181e3197a30c41938c4a9ae7297c6b94df597722d845758b191ace) (q (ReplayFast.packedGroup 6 0x2d9430188b10b0a0d4454d8e8d15f2309c7048b450d7a274c5b889f5169232f44a082f711892d965b28bf915222dc465e8e8f13f232645964c93993e365c5e64c979d3627547578c9f179a16141a88b31166a13846738b6f1d2a2cec4588e9b1d5e327c2c2835116622cd427088d519e2325c301812d17ce39d40a18e091d1e2dc46498a9b184e19142558d90992f327c6cb8bcc9d532eac6f68ea9192e2cec751879f0a0e38b45734ded87ca0dd46c24c99971a302a751c603116239146188b451536274c5b289f5152232f264bcd971799324e10889d5163225fc4bd8b011cea397c49d800b1812324a746ca9b08963a3273ac9d516322c045818e5f1d8622545248bff1d8d2ca623384ab1b2129fe4bf897b14fe1af45b881031a1e05746494cf1925e16141a88b3119e23a6c59a895b12ba2ca276acc4b0fc2323a594c4e1164637626cbc9a51346271c774cbcf1aaa2d8c5a04e9b9d5e327c5e6858506a22cc459a84e119ce33c46808bb913920d445988b3509c22dbc5908dc31b7e23344648c9f179a3a6c1a88b31166a13845b78b211b86327c5e688b11dd2365c458835116622cd42708b6f1642370c6df8aa316522eac76a8e7506a22cc45b78b211b862a8c76a8dbf0f3e2cec64b8dc91d45365e6cb8c25181605346ae8b31166a13845b78b211b8622c46128c0b022e23d44798bcd179e35546e4853b026a32645a080af1bd9365e458835116622cd42708b291756365c5b78dbf0f3e2cec5108c971b923a8a6cbcd971b7e2c645b78a151416288450c8cf516762c0460585071aea167c51d89169b2f0d445988b3509c22dbc73a8dbe9dd30d445988b3509c22dbc5908dc3193e2f345e78b2d1dd2050c6df8b1906a22cc459a84e116de2a8c6cb8bab1cb20d445988b3509c22dbc6df8b19131a299452e8b3b16020cb45f38bd70d9a2acc6bf498d954626345e68bcf1b923552774cee916de2c846e18143179a2f3c6cb877f0afe302c4fc89d91bf63552774cbab1dd21dfc2bf8d55181627e44ec8dfa9dd32cc459a84e116de36fc58c8ed51dd2299452e8b3b16020cb45f38bd70d9a2acc6bf4ee9979a2f3c4c68dc91aa93a6e74a894b0c3e1a8474d835116622cd4350861f12962f345e78ee9085a2e6c00889e316d22a8c3bf8c0b13f223c447a8d551b9204b41258c49141a2c2a74dcc851d3a2cb40088b3b13c62b7c5b48aa31d36252c642819915aa22646df8b1916623b5c6078b03128a2f9c5958127181633946064e9b97563a6c62c803f1b7e2c647288edb19ca2c046068a5d0b3e23166058a3b15692f561968be717aa35fa5b4c61f1b7e2c642708bcf19420d445988bdf128a253c6098a6114d22974541884717562c046ae8d59065a2f9c3df812d0f16358c67686591395358e5b48d62984b27e467a491796b61b9c6334e759cea2f345e78c971b92355273acb3b192b29942838d7516ba2d6c4a286e7129d3a8e5e68d55179d325e0968b0a9c270c9c65e4b2996de2c846df88f111ea365c3cf893716762ca45308a3b18d2054c1628b2b15aa303c7094b2998160bdc4fc8b2913de283429f8c9696533b140938b0a9dab36fc58c8b6f1cb3288450c8b3b16022d742cf8945147238024c6cb211b7e04b44c68143129e1b9c5ad8ed51cb126367098b5d16122cea6cbcb3114c22e4c4a2894d129e365c16289e306e22b545d28cba9cb32cec2838d74972710ec6078b931825365e51c8e591b2d33c62c2835116622cd42708a851d5e327c5e68d01179e2ee4678894b131a232445b8b6f139225e44be897f134626944ea8b1916521fc45d58eeb1676289c75186a1129627cc21684e9173622640cc8add15aa2d9472f8a91160233a40938be69d4738247518c0b192a2f9c09689c716c62d046aa4c958d42252c5808b03059e296472f800b0bba22545db8acd17fe348c6428937180a31dc5258a4918d631cc0368d6107221a9c64a4b298b0a2ee47578c9f179a3404678898d11922724594835112fe25e473a8e09116e2cc459a89f3122e2cc459a84e116de27544a58c25144e3bac59d4c25916e27cc62587b50c8e344461288c517ce3bac59d4917975637c43da89170c8d3ba62708dbf16de3ba459d4ce7958a22cc46488c316de2724590895d168939d635088b7129627cc21684e91736178c44c8add1cea2d944ce8a911ac233a4753864715062f22594c35116622cd44bf897d12f625e464f8bcd179e2a8c59483210d2a35746058ce70fe2390c5d54ce789c227cc6738b6f13aa26944d188b718ca28746af86a112fa25e44f98a5f0a0e07e457285e916aa2b3469f8b25073a2a446538ce91506191c6474d5f967635545f38b41025a271c5b14ce79756288c67389f1118a191a4c6cbb919e2252c2c2835116622cd427089f31d5e327c5e68d01179e26346af894b06a22cc459a84e113e6327c4ad895d12f225ec4be897f13aa274c5b78b21168a1d245d58e7f1dd62cec5138e43175e1ed46888b0a9cff1a845b78b19129627cc1a88b31165a2ca42168c890022066456f8ad518c2397c59d8b01144e39fc5f34d5f93922f146df8b6f163224ac3508d5f06a22cc459a84e116de36fc466894b15022a3c7758b3b144e31642d14d5f9756288c6af835116622cd42708b6f1b7e252c64f8bcd179e3bbc1be8c4114462c2c0968dc91aa9) (ReplayFast.packedGroup 6 0x2d6c5d38afd004634f2762cbbd1a57002c44a8b5b174e2bf40118d2a9caf16bc2ff8d13180e2e02574c94d14721fb472b8ae891c7238c6514cb9997223145ca8aeb163132e64348d27171a2ce2693c8b9001a27e46744c5b973e2e545758b189a63050c75c87a515693a2e07d8e8a94e3373c5308a3914d629c474989c9117234c46fc8e0908ea316c6f68b9515d62c62698cdcf14c228e474989c911723914587859f059e3b0c1068e5f0286002c2ee889516ea38246988cd7159a278c5ff8d27042a31a47638c771862292c4348cb91d8a2ce408b814d00ee364c5a9898118e529c67568a410f3e141c6d68d750bd22d6c6cf8cb3135232da62dc5ff10d234446748a0b161537e66e78a6114723a4c45c88ab11522a540a18ec3161e286c3df8be70f16344467688cf0bfe1a7c46d8af9189e2a6c07d8a031bf232fc548800d167227ac5c68b999732316a639ca7118e5391645588a917ce1e2c68888cf0bfe3912462c3e51c8927763af8ba187ca35f25cfca210ebe0f946be8b9f1c893aae5b08ea492072d844818bd51d2a3aac58c8b6115d53aae5b08e9313e63abc45c8b951de212445d6886900a627146748d4908ea3b747048b0f193a3ab42208dac977311d44f74e3795be32ea64ccc6d18e613dc5a94b7b96c22baa666cc3118f60bbc3228ccd17ae360264ecef10bfe34445138b0a97ab2d847524bc5978a25dc4e48bcd193e2f544ab8b6115d62c646b38e9f158a32745bd8c991d2a38dc75788bb16f62cfc30f843b0e5a2ee402a89a1071627d45e2897713922f3464f8e231c123aac5ef8b930dce1e944e28bb718fa321c40c8a9b079a2e145d089c3121e277471c4e37978a25dc4e48bcd193e2dec7578bdb1c7638245bd88bb11de2d845758b1911a638dc5bd8a2711ca243c5d04e37958636bc71b4c9d978a25dc4e48bcd193e2b144ab8b6115d62c6474f8eaf16f632744628e9517f2271421d8b7b049620f42c9895715d62c6474f89f5178a25dc4e4892714422acc5bd883d139a2af455d4927958638145ae8e01161e2a8c51d832d1a3e286459c8d7f11b200345bc8a0515762af4493802f17d532765bd883d178a25dc4e48bcd193e2d845758b191d5e234c5ed8e3b1c122d945618daf138a288c7068c0719392f565e2897713922f3464f8bd51cce2dec7688c97025a164c41e8b6115d6373c58c8949172a1a8430f8e9d190a3ab4008819913c62b5446a89c50ebe28846bf8d7d167e236c4e38a6914ba2c3c3df8bcb139610044e04e6797aa2f144bb89c9179a327c5bd812d0b2620f47688c9716c22bac6e78b1912922e54350861f1d3a3214756801113c63a1c4e2875f144235fc6be88db138e29a452e8b0f17721efc5e589cb0802249c73349bb887601541c58a651d3a141c572896506022c7c63e89bb09e53aae4fa8aa313d615fc330800d1d5532667578e47118a2f6a5fcc61f08763abc5308c0f112a278c55a8a3b1baa2ce26bcce0910ae0d646bc48c593ea3abc45d8bcd193e375465e8e23167238240a18c9306ea3a044e24c938c0622ec6494b65825a289c5854a519b2631da723c60313ea22ec2aa8cbd1927330c38c8c30938f28e455a859f17ce2c3a743ca391d862f9c5874c97907a04b45ea8bc512ee27245e68c9f1d5e3b446388b6115d6373c58c8949172a1a8471d8bfd1c1227142748eeb190a3ab40cc8be715aa397c5874bd5978a25dc4e48bcd193e2f5464b8b7b1da220f45b08ea515d6373c74a8b1914723a1c5ca8ead1c02141c2cf8aed161e2b7c44a88d5138d325e5bd8bd5178a25dc4e48bcd193e24b47688b611d4a373c74a8a6b14723a1c7568a4114ca141c57685e91c02167c6cf8a571352337a4e3c9c7138937b645a821515f13a1e5e2897713922f3464f8ed116c22bac58c8b951d5e22d46e78a39025a180c57c8e4517ce08541f28b0f1c1227140a18ec297ab2dec3018bc512ee27245e68c9f18e22d847528aeb1d2a2c647788b94938f0f9468f495594ba255246aca6117492b4e63d88e31af937ae551857f16f228cc4df49dd835a277455c493d8c3e28e46ca8c2b176e054c645893d15693aa60b4801f1c6125562cf8ab49c4b0f947124d0591322b342f18d0518e625546364e9b93e622e42aa8cbd0d16330a71bc9c51c1a38dc5d04bb98b9e2cfa678ca5f15f93abe4978eaf193e2f346788d01177216141a88b311d36256c4ae89d516322cd42708ce716de2c847548a1514ca298452e8b3b17562c041968deb1d2a2b4c0968be695a7187c3508ad311aa26944d18c9f179a2f3c65089c71ab22ddc5f38bd51cca1e2a61acc35182223a47434bcb94362f2a6f5cded1bd52f2e3df8bca9d533a6c7578c9f179a16141a88b31166a13845b789d5163233c46808bb91d52252c64b812d1926187c5b789d517a2391c73a4c939756324c350861f12962f9c6f48b01150e167c64285e3113200445c78d0b13c62ad45298a5114923b1c63c84531326336c4ce8d2a99273a7459d4c979b2e2f32754ce9b1d5e327c5e6895b12ba16141a88b31166a13846738b6f164227544bf897919e234045dc8e9511623aa47578c9f179a16141a88b311d36256c4ae8b3509c2339c74a88b116de2c8446a897f12f625e46788bb9192e1e7c2838ae70bd20c0456f8b5b15ba2b6444a86e71926180c5de83ef0d26))))) (q (q (q (ReplayFast.packedGroup 6 0x3abc71d8b2d12922cd42708b6f19f23b9459d4cfd948213a4496896f18c2297c6d685e906022c3456f8b5b1b3e2b3467e83c1000e208c0088ceb079a30cc3ac8a7719aa28fc65986d714ea29b45d1828318b929de52884bb14ee2ccc5928c6f0fc6100c5d14e39921638e2528cacd0a0e1a842748d0b1d4e337453e80230fc635ac592896b0d322e6a5e4c4bb14ee31aa652cd09171e27cc0f18351197a378c5488b25194a2a8c27b84bb143a2f245808b0315063a9c5284a878d4213a44f984e116de2c8441e812d03c60d445138be71cf232f46f18b01150e2a446528d850d4213a45818e5f1cb6002c2ee8965176e2b346758b25079a2a8c7658a8318e936165d587f117fa3612652cc8f18963b545418aa31aba2c9435a8acd19493a8e6808b61193e16141a88b31166a138467386031d2a3a8c7438d0116c2327c2c2835116622cd45e78eaf11722f144ad89c91b7e36dc4f98e3b1c562cb46058cbd061e138441e86031c9628f45b78a6b125a13c46cb8b3b148211046308a5f0bd22d6c6d68d9f196629f45fb4e4b975613b47258e689d0f274c5b78b211bb23bc45a24d97825a240a58dcb1b179a327c6cb8c711da22d846e78e931d563abc74389c5127a39ac756493d825a2c22651c75f19453a1e743893d1c112c6e5e68c9f1da22f5474a8b611b9e365c6388a391d263abc45c8eab0b2604b43018b1b138a38dc7048215184e388c5018a0b16123ab447186451c022a0c2cf8c4f161d38de41e812d0c0628e471b88b91bd22f9c7458a87161e325c5c24e379d5a38042cf8b0f1a3e0f9457a8b9499eb08546184a71941635f275cc1431d720c046c44c2981f630a258dcbcd193e2c6c4968b5114e1365e5e68c9f17aa2d847558d971d2a20f467a8ed116c23a4c7578eab1c7638246e78e371d5a34646d04cf5938a2ff45ca8aeb16313b9627486a1190a00440cc8adf0a0e3b945824d97979a327c5b086031de22e545758b18978f22e423a8a7e9d573aac5e388c91b2e27225e3ceab179a327c7684d4797ae35246a388a7144e2f1a6d5c1f90a0e297c6d5497f99aa268c4bf897b184630cc5a48941013a38046098d6114aa28ec2c88e2d94e635aa53fcabb17cd3aae7558c9f179a29fc7558c9f179a2f3c6d38dfa94ff365c4e44e6583f213a459d8b2d1beb11d44f988b9144e33a46fa4c739b6234842f84ad180222b4456f8b0502da31ca5dcc9f311722ee276eca270f6a34445854dfb9bf63552755ceab1dba2d846e78b1b1d26272475789490c3e1a846428e9d1cca3ab2743c4751292187c45c86a11dae3214546801113c63a1c7758eac9d0f298451c8ab5150625545878e870f16049c6768ce90f7e286c5018c4e927b252430f8a61127a298451c89490c3e10b43508c851b9a22640088cd913c62e344d68a96927b33ac49e89ad1132004466c89e3171a2d4454b4e6b92923a725cecb671aaa2d045b18b4716d6242c5a687650bf227345ce8c369ccb28e42f18899002230ac4f18955161e2f9c0938d27167201dc6864d1d8c3e2fd43508c850022278c4aa8b0f17ce1e2c68e8d5509de39945a04ec594be3b12636c6a11735399654d83cd06b22d1c5c2890b1cca38e271bc9491dd53b766388edd16c23abc7558e371b9e25246368dcf13e63a4c45c8d191c1211d46748127120531b67758eac9c6f27143a48e0d15d62c62675c6a1190d32060b18a5b182d346668c84e9152a289c4a489f311be236c72d8b0f17ce1efc3c581271a2233b469387b5068e272c5d783b102ee320276ec9f316c23a4c75788b91d56373c4a48da11c1211d467484291de6271476e89f3117211d4674812712053b767758eac9b432d846e789f316363a4c4e48eaf117222ac4548da112923bac75e8eac9b4327145168a231de6048414f84290d9a353c4f78d271a922a4459c8c4b1546240c7568da11dba233a6d0ca3d13fa22ac5878da114b6058c6758c17142e17a471b8acd00ee31b2779cbfd15ea2e526b9c29f1a9e2c2a75ecd1909d225244f98ebd1cb62c3a68ccb9515d62c6272dc6a11cb6397a755ceab1a32232464f8bcd1b2e272268cced11d55395e4fa88bb119221a472b852917c13a8e5e6858506a22cc459a84e119ce3a545b78b2113ea3abc45d88d1119237642aa8ea31d5e230c5e6858506a22cc459a84e119ce3a545b78b2111a237642aa88c913922e544e38b3b0a0e25fc4be897b12f2340458c89f5114e22ec2208d190a0e16141a88b31166a13845b78b211bb23abc52f8d7318c22e9c58183ef0d260c043b38a1d15b23bcc43480531a4e33a46a48c0b152239ac6254ef39d163bcc5b84d199756288c68c8c3118f62a6c3d88a7f1506387a751ce091c9311d47248d4d00a53bce0818b489beb049c5854d7394be35cc56f8df4938f27d44fe88bb11de155451389c7144e229c2ff8ef31a222f9a4e3cc7b0c8a1abc6c08ccd999a2aee67481269d573aac55d8eab193e2f346cb89c8984b30946054c9794ba167c6984e6794723b0a55dcc9f1b922f346aa8bce9dcf347c7734bc797ce3b9a493ca0b1a99240e5138b0a9d5724b4755890316c22c6c74a8eaf124e2d44757492794e2271474989c918b63ab4532879f0a0e35d45ad86e7197238244938475117217fc4348d1319d2282c4ee8bc6924f23145ca8aeb163131ce0118cb4974f) (ReplayFast.packedGroup 6 0x36be45c8d2719d22ce423a8a3b13d631a24e3cb6115d62c646b389f511de3a4c75788b913fa255c5288bdb138e2b0c7248e091b5e27145118e5718f61ec43578e69053e10a447589ef01c22f82724c8b91c91367645c8475197e34445944ccf917227f44558b8d18262ce42bf8dfb001a2ea453f89ef145228cc6ce8cce94a3359c74f855517b52d4e5548d6a99eb22e467a4cd799ae250435a8b5314a12cae595815302862ba45278b8c96373abc2c2835116622c6c6808b611d563b94507895b166a13844a2897912d22eac73a8b2d08ea22e45328ae516b61b9c56f80110602342467f8b8f163e3a744b5896516aa17a428389d51632268c30f8c9f179e0f4441e8ee91aaa38d45a08ea90c3e33ac54d8cd50d422a7c7428a7315722af463c8b011af6286427989cd0df205a45a389bf17da0f0c7038cdc9d53302c51d895518ae2c0408b832d143226fc7548d7e9c0f29d46b54c798b3e25546098ca714aa292463c8e07132635ac66e4e758b0a0d4430f8a6515ca2d6c3738d0116c22e346f149698c3e29945728adf002233ac54d8b5b0dce2c34411830b06022b6474e896912d617a435089a3148224b46808b61193e16141a88b31166a138475788b91cea36b46d58d9f151a1a4c4bf8a6515ca2b7c30f8dad002233ac5ad86e7161a208c00383c1060234242f48cd5171a0f3461987590afe304c62b88471282295462e8c6f14da26045b9497f965a25fc23a84c916e22ab455989a3179e0c0c1e8858506a23ba471a8e41143e285c51d8c0b1d0a0fc45198cd3157224a46224a17943e2ad462b8a57108e2a8c50b897d1ab924a64948abc92fb1964622497996a23aba4a2ca650c3e16141a88b31139225144a48bd0964721e43dc8cdc92b73b9458d858506a22cc459a84e1141e34045b08eaf11723aac096895b1dca2c6c2c2835116622cd42708a0f0c3e34045b08c9f179e3abc7558593178a13c43508b23128a27244bc897d1346275458c8b6f1676399c7298b1b0b0a0d4459889451392275458c8a0f166a138477289a31a022d8464f8eaf1d5600344bd89f9001a27244ea8b1913461a845a8861f1a022f3c270858506a2236c46f8a9513f200344e488b90496164c2c28a1b0f7e313c4e58a0517962a8c42b8b791aba0ee43e18abd16b12f2e0968bcb1552187c6e88aaf1392268c4be861f0ce20f442c2835115360d647428b711dd22ae455e87c318723574549884718be2c9c6094a959602167c1678a9511be238446e861f049619c441e8a211afe37ec6f586a10dce2edc62a8ec919d62a4c5b88a9b1ce137ae609857f1bd626fc1dc81691c612a5652e8e75175525ee5a288ef11b238d44bd824b13f20d445988b3509c2251454a861f179e04b45108dfb1aaa37ac5a08ae704961a8454a861f150a04b42cf82cf18261b9c3d28bb718aa3a9c6758c8504da1d545d1896b1ada2efc50b8da295cf2c043df8bcb065a2b9c60986e7176e33ac1e68037168d25ee5d58a611d5e003412589f9139225ec4d1897d152a187c2c2835116622cd42708593025a39d45458a1b0f7e2f2c5548d4113fa22e44e489a301fe09d46658abd121e2ae47744d4195ce3504551885716f23574502898500d6313a6a0c6a10c3e304c37382c50f4a2edc6a08d431a8a2cf47538ceb1b962e8c5b983cd1b09399e6058a3b0efe399c51d861f1791399e5d58a211bf6355471a8b411cce1b9c0a98bb7159a33ac5928a9b079a1f8c5a38bf71216276a733c955171a304c5808a691506211c3df832d137e272c32c8d5c92b72cb44ad8945139227545b78b3b1c46282c585495b8c3e3404270812d12b627246df8b6f16322cec5f38b011cce2c245d54ae784962a142c98a83108e313c4e58d5d140a19646d14b27964e18b2729cb1b0b0a0d4459889451392275458c8a0f166a3b947578b510c3e34045b08e531d552f265308b8d0dce054c1628bb7159a35146758bc9079a30ca6e8cc870022278c5a78dd09b0b30cc53a8c6e9ca7138441e812d1bc62f9c51d8b011d86394c5d54b238c3e1384096895b129228e44e48c851b7e00445b78b1913c62cec4aa8be716012d164e98b231689283e2c2835116622cd42708b1b19ce3a546808b611d5e22e475583d10c062d445078eaf16a216141a88b31166a138458d8ce71d2a3b946808b611d56050c6c28a650a0e2b9c5ad86e7171a378a6c2cb51193e22e409686030b0a0d445988d85117204b4301858506a2256c51c89c91b7e2dbc58c8b3b17ce3a2c5808a8716e136164a289c913aa2c645b78b3b17ce3a2c6f18b0116e228ec5434a0f965a085423a8ded1b6232f44e489f512b6274c5b78b211689334e5598dfb1aaa2ae45a08abd168e0474720881f19a52a1e52e859f059e34c2772cb1b1a0216141a88b311d563a8c772858506a22cc458d8d0116c23abc755895b166a13845b78b211bb238ec59689d51632268c4be89791d4622e441e8b51150e2cec5078cfd1b09283e2c2835116622cd42708b6f1d563abc58d8d0112b62c846ec89a3107a283c58d858506a22cc459a84e116de27547558eaf117234045b08ea312b625e44be8b191642376471d8b2d16a22a1c59d85070d4213a46308a5f0bd20c045668ca4941f2eac5118bfd180e2d1455e89d3141e2ae47744ee5939236fc4a28db719f316141a88b3116c2)) (q (ReplayFast.packedGroup 6 0x2b1c23a88b90bfe21a46888ce914162c2a563cded172a2bac58c4cc19d5a141c6608c7111aa2b1c6c44cc1915622a44f98bb91c9212446604b7b979a327c58d8b611d5e2dec63881431a562f3464f8ed116c2373c5bd8c711472050c7498eaf18b627146fc8ec31c8a2c3a695cead14ca34ac5d389c50dce32e25bdcb6116f63ab464e8b1b1d5e22e45d689c508923b1264ecb9515d62c625bdcb7b163232745ca4d2b94ca34ac46a4a5594aa2ad2549ca93020630845b84b99828622e43018dd51d163a346058b710efe095c5c6810317313a5e7558dc7025a2c2a58dceaf163616141a88b31166a138474b8c9f179a339c5fc8e9512ba27245b78b211b7e23246808bcf11a63a847578b51163616141a88b31166a138474b8c9f179a339c5fc8e9512ba27245b78dbf11ee23c45e78ca1117227cc7328d210b0a0d445988eaf1d2e2c6c59a84e1193e2f34673895d13922dbc6df8bf91d2a39944f98b51122a2af45e28c731676141c4894d21965a11d46fa8e291a422cec6d38dc90be235645ee8db10c4e2ddc54d81b511da24345b88be316393a86750843b0c3e36e42708b6f1b7e23c447a8c9f1d022eac5d98b3b193e2f347738bce9b732cb46dc89fb1c022cec7608d51175536e664f8bcd179e22e47118dc71d553b060ac8b7d14c23b025d9c61f08760e2c2838a6517662d741808db90d32342a5f1cbe31b7e2c6457589511ab6327c5e68bcf1942356401182d7165a2ddc5ee8d171b89244e4898c9f179a2f3c45c84f11d5637ec6e38ab9197a378c53d8a91061e2fdc011899b1a962c12639ca27193e2f345c38bce9a6f353c0864bf996362fe474b4a7994f235aa740cc0f112a278c530843b1172050c7408b93156a302c55189fb001a34da5c3ceab1b8e04b45854bf98b0a0d445988b3509c2257464f8bcd13922dbc59088c91b7e34044698eaf17f23abc5a8858506a22cc459a84e112ba327c5e689c916de2c846df88c91172234c5c38b51166231cc5a88b6f1642232447888f5193e22e44698b65193e2f345e78d971b9235525b2cea102862e4c7408a1098e72cb410a84751b620d0c6888b28970f2cec5c88ea113e62e1c6394bf997562fe44f78c9e97f32cec5fc8c9f179a2f3c45c8a2309da39346e38eaa97f33a8467bc38b0876141c3cf8d890602342c5498b5111ee23cc64f88b9166230845b88103165a085423a8db1109e35344fd8e00984303ec35e8e8b184233dc2d74ce39446014c6a48ed519c6323a731c3431a222c2a6a8ceab1b8e04b458449ef979a2f3c773ceab127a371a639cb2d042a11d46394a119546302c6f089f91a6f34dc50848a7914e2f6c7068a231dcd33166628d7c997f27d445c8475197e34445944e979d2e3abc58d8b6113de2bac58c8d6713ea34045e688b9178a354441e8e631b5627145448b571c762f6c7028b0f14320cb45598d7e9cc7354474b8b1b16c227bc5758b191ace27d47498bf51a023abc45c88d31586388c7048e6316c234045fc8b6517b5398e4e28d4717b62884274883d025a3aac6fd8e6317162af455989cc9cc7398c67585e30022383c4f1891917be2efc2bf8dbb15662732544c1f90a0e2a241fd8e9317ea36945ed843b1cda38045ae8def15da25ac52a87f701de17a46b58b2e9b4b07e4283883d07f6288c3f88cc31c7a36945528b39161e0ce464085e906022b7c685801119ad398e54d83cd06b22d1c5c2872d121617e401b8b129aa33a5c7578b5116362d844f78aeb1632359c4fa83fb1a022f347498bf5178a2d9c6a88b6708a22d847498bf51a02234c4ae8eaf1cc627d4749815917c22f6c21d861f14c2303c5cb8b93001622541798bb713c62ffc6838ceb156a29247638b0f178e35e2731c9c51442351c5ed861f1cc638245ce8ceb0022278c5ef8aa30afe215c5f98dfb16d62ea41178169177e06f47584d519586141c0fc8dab138a35444fa8bcd114e234c51187f111ae07e42838e9317ea2e74675801115be2c140118b2e91af3b9c5ab4d5197b610ec7368e011c0a2d746f78aed12d6295451d8b0f15462a4c2f48adf167228641968cd5002200343308ceb15362e745ab8a73156635fc14f84291aa2235c5a98c2e9dcf2ee426b8511053e3b9a6d5c1591b55398e51089f5117211d4674812716152e761e68359173a2e126a3ca2113ea22e43f88d731a8e398c6be8cc9013614a473c8b810f152f860ac8b5113ea34045e688b912ae2f846828bcd13ea289c7498bf5117225c44fa8bcd11722aec4858a9b06b22e142fc8ae900f600dc5894abb96ae11d455d8e7a92e325c41e68b471d5525c65ab847519d2049c5854d0599d622640cc8cd915aa397c5de8b0f149a293c53f8a91001a2ce468289ad12e13aae5a08d5495d3289c5eb8b0a97c313a46fa8b5693df2c6c5b089571d3e2bac58c491795ea359a6ffc9f319793a5e58d8e9716c234047498eaf117237fc47789f515d6271c21d8d9d138a0dd472b8e8b19ea2e147048ccd1d722b0a6ffcb1b16c2255c74f8aeb16313ae62838eb8999b22e463d86af0c8a27f45108ccd1bfd395e4fa88b910d2395c6938ce9142a288459c8475158628ec70489eb0f3e141c48b8c169b3b10ec57589f51a022f3475788b914c22e446078159158622544f18bff1b5e049c4348be71d162c3c5c282cf1d8e29246988d9d16ad) (q (ReplayFast.packedGroup 6 0x22cc5908e970a0e2d144798e951376370c0fc83fb1a022d8475788b9179e2afc47b88f1178a2b446438a9b079a244c1e881fd12162d1c755491393e611444894e29965a11d47148d4d1b4e37244278bdd1b62189c5bb8a9b036a23b44868b7117c62c7274bcb511d5d22b658d89a516f627244568a211d2e2f3a645c94b085a322a456cb7b163616141a88b31134a27244648b3509c222cc4798e95168a2dbc6df8d01175622b45bd8b1b0b0a0d4459889a51392232459a84e1116623cc74a8d0117562d143758b6f16422d8464f8eaf117223c447a8b7d16f62c6c2c28351166226944e488c9166a138445988f31d2a34045d58b450dd62dbc1fd8b611b7e2c644668bcf1d5e399476e8df5165a2d444e38a2713e62a0c19c8c8f16022f9c69b85a2938f271c54d8c870bc626cc63e49c79172271c737812d120539be6508d591b4e2ddc4858e6f068634444814b7d9b8610ec30f8a6116fa22544f18bdf156a3a045518a3b184a2cb2456cdab167523ce5a28b1b134a2dec4e4858506a22cc459a84e116de2c846808b61193e3abc45c8dbf11ee233447988ad0716015467b858506a23abc58d8b7b179e34044d289c916622cd45b084e116de2c845a28c9f117236fc47b88f111ea23cc6748b3b1aba289c5c34d5d9b862e5c740857710322cb46ae8b7103de308267bcbab19ee27bc64f4cf7967633dc6e189f31c9213b46718b2d186231ec7458a9315361ec45b88e1f10321c6c6488a83181232b2674cb45163626945bd89c90b0a0d445988b3509c22dbc5908d0116c2327c75788b9179e32846ac86eb1d8a297c5968ba5042a002c2ee889516b6278c57e8aa9164633a46e1843b0f3e2ad46098a3b15463092674c475117227cc7148ce91ac60b0c1be8c3e924f1a842838ad119092d165bd858506a22cc458d89a513922cd427088cd11922d144938d0119f236dc30f894909c22dbc6df8bcf0d4235cc6428b3b03322b5446a8d51175533e658d89a516f627245e78d011b7e33e46e38eaa924f3abc58d8b7b0b0a0d4459889a513922cd46808b6109c223244598e95179e2d444938b1b134a2dec4e48dbf0b0a0d445988b3509c22dbc7578bcf1a022d8446488b3119a2d1474a8ea31b6e35546a88b3b0a0e36245ad86e714ca1e7c5a88c9f117223c447a8c95171a2842493cb2d042a11d46d883d11b8e3aaa6aaca39134a27242708d010b0a0d445d58a6116de36fc2248bbd001622545ad89e31aaa2d4445c8dbf16322cc44938a61193e050c5c68ec31816378458089f914fd249e596821508ea36c442789271cc535564a18b3a9d472c6c4d28b7b13922a145e78ea31b9235524e3c05507f60f3464385e3136631f25bdcbcd193e2c6c5ea8b7b138e3a545b08e931d5e22e44d08d9d15ea2f3464f861f08762d843758a6111aa22544f18bff156a36ac4fd8a491d5a36bc763812717ce2c3a57ac9c513763ab457a89f516ae27d4516861f08760fec5fa88b913fa24f46fd84511572243c5a6809b01fe2f4c6f44b4d969a0a7c6a78b08969b24f42288dfb144228b46bf8b4d19360f345348c8713ce333a5abcb5708ea33a40938b089b3b2f3464f8b1b17aa2dec4e38e9516c23a4c5fa8eaf1172234c4ab89a1178a245c4f98d9d138a288c5758b191ace3a7c70688a71c12351c7568a8919892bd64ab8af51d3d33162288cc5157237ea662ca2d117227f44878529198a331c07f88ea9b3b2f3464f8bd5138e3a545b08eaf16f636746898eaf16362f345bd8c9f17aa271c74a8d9d11de1bac5b088b913423b147568a2717c22d9c472890f1581344e5ab8cbf1a25367664f89571d3e3a4458c4d139b563ab24e3cbcd193e2d847498eaf11722dec4e3843b1a2627145168d9d13ea0dd45758e571852333467a8b851d5a3ae47044d9d979a327c5bd89571d3e3a4458c4d1396f62f3464f89c716c2367468949c7979a327c5bd8957138e3a7c7488b189d5b2bac5614d1392ae3a7c7488b18922f245c5ed4b7b979a327c7688b611b9e2f545bd8e951a263ab477589c51ae631c45118e931d5e2ee45b08ed11b9e3bac4e28ca30a0e07e43508e93115622a47358c7113e6286c09086cd1a9223f476a8749119d3b5658d89a51c3e3b545418bf30d6a342c6538301130e008c5824bb99c122f3464f8ed116c2373c77589c517720a7c7794d7392923a7250dcb611da2373c77589c517fa2bd45ca4d1396362f3464f8bd516f63a543508ed116c2373c4a48eaf178a344c50d8bcd193e2f545bd8e951a263b445b08dcf1d5e289c6b989f31292346472d8b57178e2c3a6b9c9c51ae62ff45ca8aeb1631286e6388a39190a00440cc89e315aa255446a8b0f138a0cb43df8a1b1b9e28e44a48e9317ea22e445588a909e23b6c5f3812d0f16049c5eb8b6719da233c69386cd11b62ce46278a0319822f1c53f8e0913d60c3c68e8aef17ed344e64f8eaf1172187c2748c7116ae27cc513847519d2049c5854c019cbe29646004b4d969a35fa660cb4d1afd3af64f189549b9b252430f8dcc9dd725247754d199a323af25bdcbcd193e2d847578b7b16ae33044e28ca31a260f945ca8aeb16312d365b38eab1bf62d345a34d1388ea22e467a85ff10d2344c5388ce89c9327cc2768e4899832f345bd8b57193e2c6c7688b611d263abc6608eaf179a2dec5ab8c9f16c2) (ReplayFast.packedGroup 6 0x20143538a0b1b3627044ef8b4691cf23cc4978a091416239c65e84f3152226dc4c78d0d1392337276ccbdd1c31274e4978e9506ea0f945f78aeb1631240e5b08aeb16323bc44978b61122e2f5474a8aeb1632369c6b38ea51522240c756895713a62f1447689011c8e3b6468a8b109db3270474b4e47974623cc72389f3116227f45158ed9189609a46c68ed292072f744978b611206245a647cd571463270459f4b7991ea2e245bc8a331b7525864668a3112c123de4a68a3d11ed2f364798bcd1ab5271e45d88f29beb39945c54bb196fa2ec276ec8cd17162aa416b8bbb1386143c2df8e6593422af2489caeb09c2297c52d8bab12262c0265bc55b09ea32da75bc8ef1d6d3a9649788f31d4a245c6ff8e94919b0c0c4794b7d8e5a23ca47ac24b11e52c7633888f297c70f44479490d819623ca5bbc83d11e536c62c988f297bb04b44794ba383c623ca5b3c60311e531b6216894b18d930464e18b3f18221cb45b34dc99b9224bc5d185e90ab613d44994ba39bbe21e43dc8ba29b930c046ef88791cba3882492ca21161535c64928d709da723bc3018c7b19861abc7698cca9b4f24bc248855517dd3ad64fc88b11d693536530894f182610ec6ee4c358e5a180c1658c349d5f377451c8eae9d572c04711891386ea347a5e2c92f13fa23cc3018e9f1ace23bc45b8ac51d2a294466586af18f538a664f8b31181637846ad8a3313ed310e09a8c429d2f2cfc6ab48f185a6142c68549a591e620f45c589c1139a2af24dfcb3509c126864d08ac09c5f23cc3968e2e96c726fc5b14dbb9b762d8a778c8f30c0624bc6b38b95158a3bc45ed4da3966e368c4d24af382862552465c8cb15e523de3f68d949ab3250c6b98b5b195135fe5ad8afc91bf361c46f8d7e9de33bc474a4ca19472187c62b4eaf8b3e3802680c8f3107a2ff26e1cd571a1a052c4e149bb91e604b46c04cdf91e604b45148d809c8323cc0968b63177e3902490c8f3107a288c3f88cc31242361a741c8f3025a3a0a6decdbd16c532a6495892d19512586512801f15ed2afe55f8e209a3f23cc41e8d1e974328640d98ba092b3298451c895914d62904283879f1b123b0c2f4830116b625840058a5711aa26a466f48c180da2302745c5e300222e3c4f18e8a915b187c350894919092c6e51c8dce95a324c45684dcf9262373a711c9311c452c8e4988b2297ab24c45ea4ec592623b12768c9311da13a464988e9096232c4458d4d579aae2c6a59ac931166932d64988cb4974724c45d14cdd9262337269ec9311a792c5e58b8b1a96c324c45b049c592622712479cb1b16ce2cfc6ab48b39b3e295a6e6cac51d2a1a845628bdb1b9a3a526fec79f1bf9380e52e8e029593252c74e4b4183f208945718ac91681232627489ec968b1f8c6b54a79933e151453c49c9933635aa701c2cf058e10ec4a5861f1c06385274cc94b1d313a2e163895514923b1a701cdb50bc6292470148af933a29d445749779a6634b40e485ed0a5e25d2460c99d14fa2fc24a9c0231c412c5616b8e209d8310ec7604dd39ba62c6a55fcabf11f22c52719ce95125e38ca54cc5d902ba251c54c4e2196362cfc7104983850a28a46c14c6d89d231b264cc76704a632626dec9c11b7a260a4fbc66113ee2de26cdc14b12653b664588ed89b6b187c6da4c01841a30025e8c1f917a128065008d9a9b3f254c6cf4947928e23024bac94712e9270e4e184f0967f2cfc2784dcd9472373266fc97719bd3b1e52e8ec69d330fec74c4bf58b3a2fd2749c4ed1d2522d645a8e8a985322d46144e83944e2c2a6ffc8b11bfd37764978ddc98cf3a0c6334e339c662b126f3ca3906e2379a4e7c9e1139e13c25bdcb7b1d3e2dbc59d4b7b91862dbc59d8b9496ff24245bf49a586a2302a58dc931163527365128169139931366268c129c2b252c70a4d5382b2252c2b38ed6979f28946bf491197161a5c31589109c33119c6c8498392ee260a59bc9770b0a2cdc70c8d56962b25dc58a4b47968e2f3a654c9771951269e4bb89a6996f25dc65b4cbb92ee32ea686c9771a1924ce4bb8cde995725dc655495f92ee257a4f0c97713c135964998d6496c72d8c5e74951979e2d8c7208b471cba270273bca291ced3a267448b67025a39dc4e04977926225da749c8b114463932457c5451ad534565338a751a29281e45882cb1861393e4848e4e91ff23fc4808a0692ef2c6c4bb84f11aad27fe4f98cbc940f27f40968d831b22283450381b713fe22bc6654bf58a1e0a445dd4e2d99aa38b25e6ce3b165930b6287834d1859275e644893513ad277e2078d8293cb187c6434b4183f2141c5824e398eca38e25bfc5bf1bad260e4f08b3f09e12bce5ca8d67158a22ac6d58af29197230c4658d671d3e2b147758af29b9f3b445b08dce979f2f3c4c18b1b16822dfa499c8810d462c8449989df13c92f3e5e78bcd193e2fd44a88e929b1b36346a983169c472bac59a8baa963724bc58d4b8380aa2e0a45dc8bb13ea388a4f6c94b13d9384650c8e10992722e44fa837519252b4e1f28ad29927324c65e4b1b8b0a0d445988b1b134a2dec4e48b3509c22dbc5908b45119222cc4798e951b7e22b459d89bb1b8627cc0fc8d0116c2327c75788b9179e32846ac88f711e23a5c7148b1b134a2dec4e48dbf0b0a0d445988b3509c22dbc4568b3b1192)))) (q (q (ReplayFast.packedGroup 6 0x26862208ea6934b269400f89a097ab06b437c8df49c7f35a46708d011c7e1fc46d44bcd979a2f525eec44116b61b9c532894e924b2f744924ed39da623ca5d0cb77174123d675a88f29cef2f7473b4c35986a23ca714cbd511ea38a2486c90d1885327e64f88f51b45237e5bb88de9c4b2d9c7124bcf96ee2f3a709ce1311e530b65be8c2c96f724bc5bd4e1196ee38425fdcbfb193d27de47a89f69c9f393c4794bef925e2fba70ccbdd1c3127365bb89cc93ff27fc47948bb917623ca568c92f15a1232e49788ca926324bc498892697eb23345fa4e27925e389a5bfcb7d16fd2b4e5bb8b6715a5324e64988f2940f2d9c5034e939d2623ca48bc92f122d2c8e4978b229c732df471c4b2997ba2ca25d1cba313e129464978a509d8b24bc76249dd96ee2772462cb67118937b65b38dec9d1f2d9c74748b596ce22d2746cc9f16ce3a326ecc92f1bb137fe6ff88f29d373a6c4794b99993e2e644794da9925e36a2614cb671851393672688f2963b39344794ecf97ba3b3a734cb771cd139ee5ee8e7a98732c7461c48e591ca23ca71dce3b11e533465b38cd09cab39544794e179c2e23ca71ece3d11e538fe5bb8e3e97cf2f745f34cbd997a23ca6d8cdd511e5330e66188f29817302c64f4c0796ee301a6adcd5b17a92e564978b9499bb24bc66e4bbf97ba2efa5f5cdb117d52dc65b88c9e99472cb45ea4d67925e359a6b4c92f1ad12ff64978de49b8324bc6e04dd796fa375a55bc8cd156d37c65d18df0975f2e8c5d74aff95fe23ca665cccb11e537866f08bd49bc72f546f188f295f32d9c57c4b0b97ba2c2a50ccbdd16152bde4668af697cb23345f24b6d96fa2db25c4c8f51711272e6d889ca98f72d9c63d4d8397ba360a63acba318e92eee4668bba988f23346234c45919a311261bcb7d186d2f8e5f1837896272df45894afb96ce2bea6b2c9f313ea35924cbc9971c1d2d063508b40915f170c4574b6197563ab26d9cc9311e5327e64f8bd4956b29943cf81530bd22ad449f8db2938b2df45598c371386355a5eacbd5138a2d8450c8bfc9ab3296c5724a19943235645874a55949e29525fecb7717fa27145598e109beb37d459f4bfd96c227145fe892f16ee2f74587809b0ebe328c5758b191566361c7068e051bd23ab25fecb77125e27145b08b0f17aa2bac58c8bfd16ee24bc5b08aeb163227146be8b0f11863b447068e051d5a2f746c1890713752ff65f78e9f17fa245c75ec61f115a28e475e80109ab324bc5118a21122e3ab47028d58938b24bc5ee8bd516c227144e98dcf1b5639047564dcf9b9e25247758ead1cb62f744978eeb1d5a252430f84e9127224dc5f38917161e289c52c820d1cbe30046c1800b0bba22541798b7515522edc5ff89d7180a16345258a491856366c65a89951c5a01dc03f8d0c9cb7396c5f38b0e93a72f744e28bd516c2274c6d58ead15562d844e98bd51b563ab4481889517fe002c69c8d2f15aa05644f286a1059e0ce452c8c77196226e46da8965018613cc4c88c549b6b24bc16789d3067229640ac8b6117aa36ac7568903112a2ffc6028a491b6a3a0c48b4aab97ce2c3a76bc61f1dad366e4028d9a932326443e08aaa93a72f7449789e513a625bc5ea86a116c2373c4a48eeb1d5a22f400585dd112a0bcc5ba8bb71a66302469a8bff115a32144a38917082a24e449b893b144e2f9c6c18b0f155229641068c77180a291c5258a491856341c4dc89b71692308a683c92f1a66251c6838d35181234344d780771a76308c71685bb169232d41c88c14917b2f747758ead1cbe2f9c58749e597ba24bc5ea86a116c227946e789491dd63224756819915aa397c5f38b0e93cb23cc5ee892f0d4236ac0ac8ead1206002c2ee8895176e34bc5ff89e513ae33ac48b896512d622f449c8937144e2f9c27989ff1b062c3c5488aa914b231dc602898f149635b466e490397ba240a4e9c92f17ba2f543508b611296274c5ee892f17aa252c3508b6118622f746d58ead120624bc6d58ead00162edc70a861f1d06245a618cdcf1dd63ab4618800b0bba22545ba8bb717fe22b46428917127224dc5138be71b062c3c5548a59041a31dc6028a4b149230ac31183710aae24cc6b68805196930c65ee8b6117aa3bac7568e5f17ce2c3a4e9c9d317ba252c3508eeb1d5a32240cc8ad51cbe2f9c58749d39b9e36ac6448ead03322f9c56a8e5f161d240e72f8be7161d2f565b08bd512063ab25eac92f16ce2f744798bd51d2a274c4588c3118f619143578d8119be36446f48a09138a22344a84903925e274c5b0890316362c3c68f89c5172225646e74dad96ee35f45128a311aad2c6e497890312862d6c373879f1c0a2c6c4aa49d3925e2f545b0890313a627144b78a611b5a2f745b3892f11e62f5474a890316c2274c4e28be7161e0b3c2cf8c011cbe002c2ee820d112a2ffc76388fb11622bac58c8a4b13fa3b645548c2717ba24bc4818bd516c23a544e989c517ce2c3c167859f1802397c00585dd041a34bc44a89e317fe3b1c5248955126a292c1798bdd11623b6455488e7111a3a5c73089c31aad239e4738b0a984f2be46138bef0d5e23bc4fa8ccb197a23b45488d6d162136b67568a4112861e7c5c885e916b62b7c6d68dcf0016367c51c88d514ae26a465d48fb925e23cc5ee88b111f623fc4c18d3d197a) (ReplayFast.packedGroup 6 0x356c7268c7b144a328c51888f5140d38365ae8e169b5b34545884d019bba2e546b38ac51c2e35cc4628e949c2f359c5ed8e171a022e525c4c37507ca2fba4b0caa3166e0d444b08c0b001a2e246b38ac51c7a2fbc74f8d731d2a23d46518df50afe0fe46d64df19ace2f6c51189f3175e38346f84c6d98da255c74f88b713ea22d475b8be91c06359c7418b291d6d3a0e7418bda9c072b0c7118cbd166e355c1a88b3509c2385c7018b011c222cfc4d281170afe302c17b8ca292c3355c59b8aa30efe045c0a68ca314622fec4b08335015e37d40b48bba934b26945184be99ace2b1474a8be917b63adc5948ac31c46324c63689571d3e359c71183751aae2fa45ed8eb7116e2cd4769857f163a28a45184b299d2e2ca45df89c10afe328a75bcc6d12ae3a7c45b8d67158a3adc6518e8d116a31b475b8ca3166a359c5a88e9917b62e8c5d58e831d593a3674a89c71da62ca45614eb7916a31b44ab8e9f116e2cd475b8d671d1a10b44f38bdb119231b445a8e8d166a10b427483fb12ae3a7c4fa88b711a632f4548868b1986322c00889e3169e2f7c5e08e0d1756374c6ab8e971d5a2c1c37e8e89138523264648add1c2e355a56ecbab1d5a2b744ff49e789d20fec5ef89e719153a366b38ac51d2a2fa45ed814318da255c74f8d67158a3a5459b8351116a22dc7468d67158a3a5445a8b351aae374c59f8a19160e28a44e04be9916a31b44ab8e9f1d362fa250ccc6d12ae3a7c45b8a191586388c1ba8b1c9747359c5ed89571d3e234c5d18e0d065a39a25f4cc6d12ae3a7c7498be914092b764a584e9152200445a7889915ba178c6818a271b06239455488ed18321ddc0818974992731b44ab8c931d3d22d663689571d3e356c45a88bb1945375659b8351022e302c6ea88f2916b31b459a88b51ace2f6c6ab8e1717563a0c7564e179ace2f6c4ab8e9f13ea22dc4698a231c1a24846038df4916b356c6368b3509c2359c56288b51ab62cd463689571d6e3a7c70b8c931755385e6ab8ead1c2e3a5c4e18bbf1222270245ace95116a050c59b8d5706a23a2c5598e109d173a2c1ac83cd16e2270c5598e389d1733ac0088e8b13c62c045ef8ebd158522d65d58ead02862cdc6ab8351116a33ac1ac83cd16e2270c01b8e2e916b00444f18bdf1d7b2efc2bf8a3098db2cd42708d67158a2e546ee8c6d14723af474a88b51ace2b1475e8e95172a2cd45d08c6d02862e646b38ac51d7a3a544588ddd172a2cd459b835117ce2eac1f28e250ebe2a6c6d6857f160e374a5f3c94d1ace2b1474a88b114723ab45f38d5715f23a345878a5d0b3e0b3c5958af31a62302c3738b7113f234b46998093197a25d44e18a9118052e8665188c517562ca475648b59ab637b46518b371aae0d4445a814311620f945d08b9f1c4a30a45618a9b02be2dc458089c30422040c298859f059e343c54c48b597563ab45f388b5161e2dc452e859f059e34c25cccd67158a3af474a8c6d172a2cd46f68ca317322e546b38ac51d7a3a546368ded1946334450088b1150a2cd46df89dd1c4a283450a8a0b14522a6c0d1894f193e1b9c5a1890497332eac7568be7161e29745cc8b3706a1280659a8b951d7a2aa46b38ac51d2a23145d58e191d59253e6ee8c6d0286253c2bf8a311aad3af66ee8c6d14722a14535892d1ace2a044a4861f0d4222b46e68ebd0bc622640088199176e2a945008d0315b2335456e89e31a4634946de8c6d1bba22b400889e3113233645428a811ace37345a889cf14d2328408b89ad152d273e4e78b35172a28a45df8ac31c46237c4e6801f1301273e5188d569b7b356c1b887ed1b7a273c6868ea7191a343448d8dbd15b2340c58f86a10c3e36fc21689e106a2302c4fc8c13128224fc4238bfb18762504521854513122b2c24b88b2987730ec5bc8add092e1e8c52b896312ce13cc3bb89bd11e12de65658a9116f211546474c8d991a26642c689b314de1ddc4ba8c91102225046264ea79bba22b42f1861f0d42226400889e3139e06647538ddd115a178c5428a811ace37341b887ed154a343448d8b3706a2302c17b89f916f20fc46474ea7994610b47538b4f128230642a288fd1ac13a9e7538a5518363372537c98b14dd23c6648897498273a9c6098cdd0fee23c44b649cf9bba29ac4a488ad1132066475e8a3914d2273c4b188b314ea23f46b049cf9bba29ac4b688fd1ac136f62dd8d0d02f633744b6ca43133a25b24c0cdf51aad32366468981155203c24f0c9e11b7a273c55f8e4f138538be3b28e2e940b388c5614bd59aae2f544e14b619386355a636cb951ace2f6c6368ac31a02388a636cd671d062f6a565c4e9085a2b2c6364a29945228945b0491d866a287c1d8802f1776311c48e8a0517d637d25f2cbbb17ea16fc6fa48e991d22f947094dab925a24ac52f8dab1dd62b945aa8caa9ae30df45d74b8993f20ee45c44e17916227f40af890b1c2d281e08b8c0a968b29f45a24abf8dfa2afa489c2d719e217a40a5807f1265245e5ed8d671632245c50a8a5f12262eac4ee8dc098f727d44588441128610ec2f48b5b197a1b9c5488dd3133a008c52a8d6a9da727d465e88ef13fa328c71185df11ea0dd47698cc318f6281c18b86af1ae2332a6d4ce951a0236a2455cd690f3e22ac65e8a0b13e627d47058ad31b813ade5168bab1d6d)) (q (ReplayFast.packedGroup 6 0x35a671185071ad22ab42708b511d2622c448b89d11bb2305c755838b06020ce44d04d65955a13845b78b211ad235946708bfd180e22dc4908dba9b6722e46d989d1144613b472648b19d2622c463689d094eb29d44ce88c11ad6302c548892f13f222dc65e4b31966226fa636cb311da631b2755cc6d16623aaa497cb31125e23cc59a84e116de2c844ab8e9f1bca2c6474a8e911d6a2cb25e6cb311799388e5988e2318d9302e59b8c0a9ab72cc46ad4aad96622cd259dcb3b15592dc659b8b7099472cc46514b01960231b270cce19155200dc4a84aa99c322aa46548aad166238645548b3509c205645b78b3b14be2bf45ad800b13d132a65988b3509c232a45bd8b5b19e132de353805d18ed386670c8b31155a23e459a84e1196e28c472e8e96996f2c5c5b78b3b1b2a297c65b88791afd2cc65988b37966e0d42655ce0516aa32aa519ca3307e22bda655c92b125a32aa4dfc9bf1ad1301e51187f1180d26fe4df8b2098db2c6455649bf937e2dba556caad1aae270c6368e611d2d2ab65568ddd12ae3bc459b83511662359c5628aad1d2a37744688bef15f6328c7618df51566242445889fd145e332c5988c37147225345958c2b18162a9451a8afe986f356c1408c369beb3b0c59b83511662359c5628aad1d2a37745598d571bea246c5308de7126529866ad834d121630de0af8c369d8731b459b83511662359c5628aad1d2a37744688bef15f6328c0a18a391d8629840a98ab51a9a2e345348aa310ae302c5598bfb1b2a2cdc1a88b31166a138473b8a3315862c0450f8659188937766ee8d67158a2ab474a88b1166e0d445988c6d17b63a7c6b38ac5155a3a546368a851b4e37fc5e28e471b2a397474b4bdb97b6298421d8c0f172e22544f18b93194623d474782cb18162dc451d828d18d22fec551884312192e4e6ee8c6d166e050c5c98d57154615fc42b8a3117f616740578be49b2b28c46ab4aad966e0d445988aad18da27f43508d951bba3a7c47788b713e613a46a98d5b1216332c1408e5514c62b6c0058bb7190e2a6c4e24e559216355c5188e551bea143c6eb4d5393e613a46ca8c6d1bba359c6a98bdb0d422cdc1a88c8b113206645db8ad515b62acc5268a4f14c62adc12b8c99154a26b47278932956f2adc6054e4f9236393a4f9cd951d3e22dc6ee8d671aa62f6c4f98c6d1502232c59b83511662328c5e68e7b129632f45618a9105ee302c6428e5f06a22cc459a84e11c76287449b894b18da05644f986a10016177444a82f3176e34b46998bff18fa32242da897514f624dc49c8c6d02b229647078c0094f72c0453d854f159d29ee499857717f60c8453d4c85990a066456a8e5f98da0d445988b3509c22b6c72f8a63160224741be8a311aad24766ab891d146129ee4498c74943b24dc49c894b18da05643508a15143a2b6c580889505e630045ff8c7d1c1f320c4dc8a491c1e153c53d899f1d6629ec4cf897718fd3ace4bb82530ece3aca6cacd671aa62f6c3508c6d1502232c59b8351166236542748939126e328c5e68e7b15862ebc1a88b31166a13844a48c6d142a28745808b031cbe30042ee889513622ffc4998c83135a29246154baf91a22fbc4a48baf181623dc5db8c891872355a6cac94918da321444c8199176e2b546ca8949190a2a940cc8c6d135a269c48d855b1c9d36566ca8a4d14a62e9449989ab15ad2ade6ab8a310b3a2ada727cd571462393c6fa4d538d4231b45408d67150a354c4a488ad1b9a3b5c44c89ad136a24ca6a9c61f166e0d445988c6d1bba3a7c6a98c0f1d82356c0058a3b12162edc6058de11c7a33ac54d88b917c6321446c89491d3d31b66368b31166e0d425d7c9f30d2a0bdc5d78cbd116e2fba642c6a119092f166b38ac51d2a2f6c7788dff12ae24045e24a69947229a42bf8c5698db355c6368b351a022eac5288b9b1bda328c6ee8b95166e0d442838ef11b1228e45ee8aa310ae1dfc2bf8bfb181628c45198eaf1c022c3c541869f143e19646238907139537b66b38ac517363a545ca8ded1bba2cdc1a88d67158a3a5447a8c0b147a25343f68ddd0a0e3bc47398d889bdb37b46ad4b9b9bba2e546b381f9129235cc5ed89f30a0e1a845cd86a10a0e25240fc8ad119092e6e6518bcd18722e6c0088adf1aea376c50a8d71146130e659b8351153616d42c68b71138617e426e884318723044589891f1be929466b389571d3e29445ae89571d3e27d445b8cbd152238344ab8e9f166e374c68a8e97133626544ce8ac1138639546ad4d158a0e0fec0fc83511a2a008c5688b0513da17a45a28de29a2b328c5e6837d129624745da8a5b161d38365188e0d1a2a374a5aecbdb16ba2a8c21d83fb03f22cdc1a8850712863a745648dfd1c0217a456f896b1ab628ec66a8011181637847148ceb13ee28c434c8a3714e636b2528c9571d3e359c5628e9514a2255c74f89f5116e2cdc1a88cbd15222d745518db11ab6250c63d8b0d194623d42ef8c0b1d2e2c4408b814d14fa26745f88a311dba2fea528cbdb14a23a945e28a9111da24045888e471a2a28c2706ca6712d62f4276ec0af1db936c64e38db119461dfc6054d0198da34047068d011ace2b1470b8aa31a022cdc1a88df108762a8c4ab8e9f159238046ad8a3b1c5237545184e179d2a385c5c489571d3e22dc59b835112c2) (q (ReplayFast.packedGroup 5 0x2e3c58f8d09168e0ce463e8c771706342c37b8d92929707e470c89cd1ab6141c350894b144a03b400f8b8b168e2b847104a25955a13847088b0114b62ed256fcadf194638645128aad09c22a3c45c8475156638445b78b3116022c8471d8a3302c622ac6058a3b12aa1b9c5ad8d88951f2b7c5598a8f155a13847088b6f16022cc45908caa95bf2acc640c507088224b44958e1915622ab42708bcf1c222a345808a5b190217a41808adf12be2e3c684838b067231dc4d08d0b195e26e435a8d9294cb23e45324b8b9cca2e2a6ebccdd1131242e4858dd694cb2acc55684e116de388c5988b21167629946518dab1c322bc45328ca3162227d46d58a5f1c32244c4928e33172205641c58a2b06fa31d45de8a8305e631f44d98e971b862e2c5fa8abc95e32bc474a8c3516462c5c4e18e61167d2c8e48989c31aad30d64098c34924b0cd461a89c31aad2e466d58e951c662e446704a65925a24ac63085e912be05647624e199c3224945324e199c32388a532ca6516462744350850703f2386460b8e23138224b44958ab3155a13845a88e111602296c6ac85e906022b344af8b8f1a120b1c19c8e39136a31dc6418d0b168e2d8c4cb89931b26292c5248b15135a337435a880d0f6631ac7164a659566386455684e11ab629946ef894b1c4638445808a5b17a1377e496892b1566386455684e11bbe27047118e1116022bf44a989c7128617a4702895e95fb377c55684e1156638647118e111602296c2838d5b125a24ac57e85e90602257c5c782c7067231dc4d88b631c0a271c6b28a791ac1299655684e116de2cea4e8c5071c32305c711892d12562acc55684e11c2227445808a650f3e250c2cf85e906022d6c4af8b8f1a121b9c1c582c71bfa319c63b89b1132637ca4dac9b1136a31da60bce23182e07e4496892b0a0e376c2f4830112be2ab42708ab31c222c0419c8e391266270c6ab4c17982e388a71cce3916e218e468581031762328a60bc92b125a299c5988c170bd2257c5ad86e706022e3c2838ab3155a13846d9879f087638fc7088b009b672acc6d94e3f858e31dc3c68c669b672ab42708b6f16422cc46d98e3e926718ac34b8932982f141c4a18c171c76328a591caad09c22dbc59d4ddf95662ab470c84e11c46377c3ac8b6f16622c8c59085e9128622c26efcab31c322ab47118e111ab624b449584e11bbe17a44af8ddf06022e3c58685e914ce2c041638339196e33744578a74995722c46558942916322c471fce3f1d29359670c8e23155a13845b78b211aca35a474a49d1966238647118d651b663a524e3cb311c32388c6b288b11d2938ee71d89c713a1) (ReplayFast.packedGroup 4 0x14422c2c7134a219c4e28847114e279c4e2ab427088d114ca389c6b98aad09c22dbc59d48d191a2299471181f90a0e2ab427086a112922d446ad8b4117aa38445808a5b176923465b78b3a96a32d4453288d11d2e2ab42708b6f164207e44a48dc114ca07e428386a1129228545da4dc19b8224c45e64a159c46285453388df15c22702713ce27155a13845b78b3b14ca388c4a18b5b0dce1e7c51c8aad09c22acc708895516012f565ea8e229c4f2ab42708e2716de2c82713c8d11c462ab42708e271b5233846e088c51d2936a671188d11d2636a2711ce231b2a2efc4a88ecf1b2b388c6ca8ca3155a13845b78b3b1b9223e474b89c116fe2c5c6e489c116fe244c4e18d56962f2c5c73089c296ff0cd45bf8b8b0a1e30b41488b6d11d22fd26cacd95155a13845b78e23167623f463085e914d633744898ab312162d82535ca6b14ca31842f48a411ab6253466e899d19b6114c7624d95955a13845b78e23167637246ca48d191a22992535ca6b14cb29945df8e1894cb299456f8aad09c22dbc59d4ae1803e05a45c54b4183f22d045708dd715c52b7e5598adf0d42141c4fe8a2d129622e40fc892d125638644e68ab1155a13845e78e111902289454680ff1602328c4b28bb11996296c6ac88fd121e17a41808b8b12be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20004040100000000040180010000008000040481000000040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20004040100000000040180010000008000040481000000040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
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
    exact eq.mpr (j15.mpr trivial)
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
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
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
  exact peel_all [5,8,34,47,48,58,66,96,103,106,114,135,160,175,176,186,224,234,242,257] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b48,b51,b53,b57,b67,b80,b87,b88,b93,b112,b117,b121,b128]) rfl
