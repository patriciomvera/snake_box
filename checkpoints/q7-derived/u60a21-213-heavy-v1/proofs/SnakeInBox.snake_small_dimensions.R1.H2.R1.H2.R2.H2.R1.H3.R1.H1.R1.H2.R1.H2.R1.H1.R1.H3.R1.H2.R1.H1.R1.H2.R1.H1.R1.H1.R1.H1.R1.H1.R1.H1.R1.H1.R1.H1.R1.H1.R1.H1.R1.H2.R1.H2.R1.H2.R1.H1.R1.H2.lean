import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 140200686117023)) (leaf 66526426767385)) (.fork (leaf 53565813) (leaf 172))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 827006209981051255601953849414)) (leaf 55958169)) (.fork (leaf 4325697) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4489645)) (leaf 56171187)) (.fork (leaf 68725718556701) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 54843921)) (leaf 792339655980340863884071403552)) (.fork (leaf 55530505150469) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 58384753)) (leaf 4407731)) (.fork (leaf 4358513) (leaf 55777923))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1010224360840251973481320742936)) (leaf 70926889394241)) (.fork (leaf 132506789388457) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4260199)) (leaf 1158785629363639204299945443412)) (.fork (leaf 68727060930605) (leaf 4424081))) (.fork (.fork (.fork (leaf 4571585) (leaf 4555255)) (leaf 812149115899509319876720771140)) (.fork (leaf 4538783) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 441898509007)) (leaf 141304358985975)) (.fork (leaf 4276601) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 125908377215173)) (leaf 990414901474535384244131266576)) (.fork (leaf 123709622509721) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 61029808201775)) (leaf 1138976170883411369896697167948)) (.fork (leaf 95115071037453) (leaf 4407751))) (.fork (.fork (.fork (leaf 53926305) (leaf 141303419248833)) (leaf 4506085)) (.fork (leaf 101715094462601) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 911196409186092210183895384112)) (leaf 70926889607285)) (.fork (leaf 4489679) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 140202699514015)) (leaf 31339772813337)) (.fork (leaf 59928820162629) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 461630923525)) (leaf 4473241)) (.fork (leaf 641) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 109410601984131)) (leaf 440690401997)) (.fork (leaf 4227373) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 135804653068487)) (leaf 5014110)) (.fork (leaf 120407060602907) (leaf 452771472107))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 56875785)) (leaf 103915996995637)) (.fork (leaf 95117218521101) (leaf 130306960662733)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 66524279136309)) (leaf 693292364427837485998026178568)) (.fork (leaf 48051224604) (leaf 133))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 135805726941411)) (leaf 58384669)) (.fork (leaf 121506572230797) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 65427989127267)) (leaf 464718308107)) (.fork (leaf 4473321) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 58384681) (leaf 4268551)) (leaf 473980461859)) (.fork (leaf 473577759523) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 822053844696854088489839919116)) (leaf 822024830477183337389646970892)) (.fork (leaf 4235779) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 40132468775) (leaf 33538661785629)) (leaf 141304358985919)) (.fork (leaf 56531679) (leaf 4309323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 140203773255855)) (leaf 4456887)) (.fork (leaf 51407077454) (leaf 681))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 35736342732825)) (leaf 4571537)) (.fork (leaf 931005867408065628105368862776) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 123709085556937)) (leaf 46843117578)) (.fork (leaf 139103322218653) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 87421711769627)) (leaf 4391281)) (.fork (leaf 52883652708) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 56154801)) (leaf 911196408632676376074215096368)) (.fork (leaf 457201197817) (leaf 42414448713))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 18144022454287)) (leaf 136903762026697)) (.fork (leaf 4497955) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 48933166964805)) (leaf 58383297)) (.fork (leaf 4522497) (leaf 58384657))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 140204577906811)) (leaf 114912858317003)) (.fork (leaf 69825364418591) (leaf 4260151))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 127004935774343)) (leaf 812149115899509316028228730888)) (.fork (leaf 703197093815532109814848192524) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 4563499)) (leaf 53942691)) (.fork (leaf 1158785629363652716749034520660) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 807196750615330164414538596358)) (leaf 58006419)) (.fork (leaf 140203907735727) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 58384705)) (leaf 132505178595473)) (.fork (leaf 4325725) (leaf 4538781))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 119311441764563)) (leaf 52229017165851)) (.fork (leaf 123709622509781) (leaf 53746059))) (.fork (.fork (.fork (leaf 4260137) (leaf 69823216607263)) (leaf 56138415)) (.fork (leaf 112711552868493) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 42334217674757)) (leaf 454248047345)) (.fork (leaf 443643552467) (leaf 4522489))) (.fork (.fork (.fork (leaf 4506083) (leaf 136904835899561)) (leaf 54335955)) (.fork (leaf 1129071441495703231432567619656) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 78624276406403)) (leaf 62129453998121)) (.fork (leaf 4292909) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4325665) (leaf 69825364418639)) (leaf 250)) (.fork (leaf 4260169) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 14844950634499)) (leaf 136904835801289)) (.fork (leaf 61029808365639) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4440523) (leaf 1129071441495734758279226654792)) (leaf 767577834835439091427274276886)) (.fork (leaf 35738356211759) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1163730740281207899548793618518)) (leaf 40669405231)) (.fork (leaf 4334095) (leaf 4440517))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 57629541)) (leaf 4456945)) (.fork (leaf 46734143692805) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 140204578889967)) (leaf 445254361817)) (.fork (leaf 69827109511271) (leaf 4342033))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 47832447000599)) (leaf 472369652513)) (.fork (leaf 4309317) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 55974555)) (leaf 135805189939383)) (.fork (leaf 4489697) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4538837) (leaf 1049843277800703140339202981928)) (leaf 131407143362735)) (.fork (leaf 4227405) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 67626072694811)) (leaf 140202833862815)) (.fork (leaf 1049843277800734667185862017064) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 66528305913909)) (leaf 4325655)) (.fork (leaf 48934106505241) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 40266702889)) (leaf 48934106603603)) (.fork (leaf 106115691372719) (leaf 56711925))) (.fork (.fork (.fork (leaf 51809779796) (leaf 118211393151111)) (leaf 118211393167559)) (.fork (leaf 101716972740661) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4292891)) (leaf 141304224555201)) (.fork (leaf 127007083520135) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4407791) (leaf 103916265447477)) (leaf 55827081)) (.fork (leaf 54532587) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 990405230067978467210733617168)) (leaf 4506061)) (.fork (leaf 42334217707533) (leaf 4235779))) (.fork (.fork (.fork (leaf 4292893) (leaf 141304358904033)) (leaf 123709890928845)) (.fork (leaf 58399683) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4440571)) (leaf 114912724066449)) (.fork (leaf 4374789) (leaf 4456897))) (.fork (.fork (.fork (leaf 122) (leaf 54499815)) (leaf 141304224751809)) (.fork (leaf 35737953558581) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 443375084243)) (leaf 105015105675311)) (.fork (leaf 4587981) (leaf 4243789))) (.fork (.fork (.fork (leaf 4309357) (leaf 29139004465157)) (leaf 44535523156043)) (.fork (leaf 4555177) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 649)) (leaf 96214716899343)) (.fork (leaf 4456905) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 118208171532423) (leaf 48185458718)) (.fork (leaf 4571527) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 931005867666333557035696324664)) (leaf 4538839)) (.fork (leaf 67626206978075) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 673) (leaf 577)) (leaf 653)) (.fork (leaf 123709085556881) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 66528037642341)) (leaf 87420906365063)) (.fork (leaf 4530727) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4587983) (leaf 137997098901595)) (leaf 54680061)) (.fork (leaf 4506001) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 841863304062557166928214507588)) (leaf 99509627953173)) (.fork (leaf 851768033450251791294590943256) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4563499) (leaf 4366867)) (leaf 132506789159081)) (.fork (leaf 136901614297269) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4538773)) (leaf 51944013910)) (.fork (leaf 45636067449) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 49796268086) (leaf 7129)) (leaf 5218911)) (.fork (leaf 4243763) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 39058595863)) (leaf 4227353)) (.fork (leaf 130303739125805) (leaf 467805692693))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 117110136348821)) (leaf 1049843277800734667185996464168)) (.fork (leaf 18143888236565) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1218209169838954549289179250796)) (leaf 136904298930377)) (.fork (leaf 70926889607261) (leaf 55990941))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 89619258433539)) (leaf 24740957888517)) (.fork (leaf 101716973658265) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 57072417)) (leaf 57731273482279)) (.fork (leaf 100617059377319) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4440525)) (leaf 53582199)) (.fork (leaf 4424129) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 445120127705)) (leaf 140200686117039)) (.fork (leaf 122609976598687) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 112705378295877)) (leaf 827006209390692394298373619726)) (.fork (leaf 4210967) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 85214097530899)) (leaf 54303183)) (.fork (leaf 4374801) (leaf 5021748))) (.fork (.fork (.fork (leaf 4506029) (leaf 990414902064898750246649167888)) (leaf 4596271)) (.fork (leaf 437334549187) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 438945358537)) (leaf 639)) (.fork (leaf 137997233119323) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 633)) (leaf 4309293)) (.fork (leaf 37934560485379) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4588003)) (leaf 54876693)) (.fork (leaf 461496689413) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 135804250415303)) (leaf 4440493)) (.fork (leaf 861672762837928402911926845516) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 141304224686305)) (leaf 4456879)) (.fork (leaf 4211071) (leaf 4391245))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 53975463)) (leaf 4325657)) (.fork (leaf 792339658304644129070137081888) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1109252612881106658073752371264)) (leaf 53778831)) (.fork (leaf 4473317) (leaf 475322802985))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 57219891)) (leaf 103915996749877)) (.fork (leaf 4473335) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 141303956299993)) (leaf 4588001)) (.fork (leaf 4571549) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4260113)) (leaf 57269049)) (.fork (leaf 455456154355) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 35738356146207)) (leaf 57088803)) (.fork (leaf 647) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 120406926254107)) (leaf 1129071441495734758279361364040)) (.fork (leaf 58384761) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 457335431929)) (leaf 105015105904687)) (.fork (leaf 136904298930329) (leaf 4243757))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 4473257)) (leaf 56859399)) (.fork (leaf 767577834835439090877182820374) (leaf 713101823203226734181090525200))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 48934106603545)) (leaf 139100905971885)) (.fork (leaf 817101480593356629586108497930) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4407755)) (leaf 134705544077493)) (.fork (leaf 52212482138) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 55630449)) (leaf 846815667870933741150711365654)) (.fork (leaf 464852542219) (leaf 56498907))) (.fork (.fork (.fork (leaf 476933612333) (leaf 1158785629363652716749034913876)) (leaf 831958574674898568059919368264)) (.fork (leaf 138003407855771) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 688339999733990172990103502854)) (leaf 132507192058031)) (.fork (leaf 128107132035269) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4358521) (leaf 140204310323383)) (leaf 671)) (.fork (leaf 131405532717255) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 767577834835439091427274276902)) (leaf 4210999)) (.fork (leaf 136905775308983) (leaf 58384765))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 106115288703129)) (leaf 96218610196615)) (.fork (leaf 132507057627309) (leaf 57596769))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4506059)) (leaf 4407703)) (.fork (leaf 4276503) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4506097) (leaf 121510330736797)) (leaf 4596271)) (.fork (leaf 53331750035473) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4538849)) (leaf 120407194820635)) (.fork (leaf 99516339658901) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4309321)) (leaf 435857973953)) (.fork (leaf 1059748007188411278803332268172) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 57730333745221)) (leaf 965653078595662189055595044870)) (.fork (leaf 4276505) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 57285435) (leaf 99509896421429)) (leaf 67626341195803)) (.fork (leaf 935920755438411884356153589818) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 135804116164807)) (leaf 931005867666333555936184696888)) (.fork (leaf 57613155) (leaf 732911281978507899821858521096))) (.fork (.fork (.fork (leaf 4489613) (leaf 4407779)) (leaf 38655893521)) (.fork (leaf 24740152582149) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 43891023967)) (leaf 58186665)) (.fork (leaf 732911281978543932467369525284) (leaf 53002939))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 68727732084829)) (leaf 30238650343447)) (.fork (leaf 4506031) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4243741)) (leaf 439079592649)) (.fork (leaf 44) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4489631)) (leaf 4211047)) (.fork (leaf 70926889525345) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 109411541508227)) (leaf 98)) (.fork (leaf 113811198697607) (leaf 4358465))) (.fork (.fork (.fork (leaf 4588005) (leaf 643)) (leaf 455590388467)) (.fork (leaf 4210975) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4292973)) (leaf 4342043)) (.fork (leaf 53823291506) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 57056031) (leaf 585)) (leaf 43488321625)) (.fork (leaf 4227449) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 51133264076869)) (leaf 827006209981051255601953816590)) (.fork (leaf 92918464454791) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 56679153) (leaf 86322064891931)) (leaf 18144022437905)) (.fork (leaf 70927023611969) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4342039)) (leaf 58384685)) (.fork (leaf 141304358969569) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 123709085573321)) (leaf 4243739)) (.fork (leaf 68727329169461) (leaf 1005271996146404661023355322390))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 62127843434573)) (leaf 128106595147973)) (.fork (leaf 57662313) (leaf 4260185))) (.fork (.fork (.fork (leaf 56367819) (leaf 4374849)) (leaf 463241732871)) (.fork (leaf 4243835) (leaf 30239992635415)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 30239724216359)) (leaf 85214231765019)) (.fork (leaf 464449839883) (leaf 4440549))) (.fork (.fork (leaf 42682916941) (leaf 55024167)) (.fork (leaf 4309361) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 123709085573325)) (leaf 141304358772929)) (.fork (leaf 1138976170883397857448144502860) (leaf 4325717))) (.fork (.fork (.fork (leaf 460020114175) (leaf 139104664461493)) (leaf 101717107974313)) (.fork (leaf 4358441) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4522453)) (leaf 45501833335)) (.fork (leaf 575) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 54352341) (leaf 132506252353737)) (leaf 4522465)) (.fork (leaf 4473315) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 26)) (leaf 68725718556749)) (.fork (leaf 822053845287203943693542834188) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4227393) (leaf 106115557138605)) (leaf 85218258313243)) (.fork (leaf 458543538941) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4555237)) (leaf 4309351)) (.fork (leaf 56187573) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4391269) (leaf 127005338427527)) (leaf 56351433)) (.fork (leaf 4342105) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 99517816152117)) (leaf 4325759)) (.fork (leaf 58384665) (leaf 4227441))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4243781)) (leaf 55056939)) (.fork (leaf 76425118900227) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4211019)) (leaf 4530727)) (.fork (leaf 4522451) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 99517815234611)) (leaf 55433817)) (.fork (leaf 458812007165) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4440477)) (leaf 124808194449539)) (.fork (leaf 44535388905489) (leaf 58384695))) (.fork (.fork (.fork (leaf 42145980485) (leaf 53762445)) (leaf 123710025162911)) (.fork (leaf 56908557) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 673482905652448238364382052364)) (leaf 461765157637)) (.fork (leaf 31339638497305) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 62129722695761)) (leaf 69826975162423)) (.fork (leaf 940910596906454227163330347068) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 70927023743041)) (leaf 96217938911367)) (.fork (leaf 56548065) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 475054334761) (leaf 46734412161093)) (leaf 99513654485013)) (.fork (leaf 631) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 140202833862863)) (leaf 62129454227497)) (.fork (leaf 990414902064898750246514917392) (leaf 54483429))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 118207768879239)) (leaf 4407803)) (.fork (leaf 57039645) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 50064736314)) (leaf 46732801122309)) (.fork (leaf 1010214688548219814063071363096) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4489723) (leaf 4211031)) (leaf 74225826193411)) (.fork (leaf 99517816021045) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 851768033450251791294591041560)) (leaf 141303419347153)) (.fork (leaf 96214716899371) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 4325685) (leaf 980510172086854270676569718796)) (leaf 70927023808625)) (.fork (leaf 4309265) (leaf 4489709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 47830836387863)) (leaf 645)) (.fork (leaf 47834058006599) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4260209)) (leaf 452368769771)) (.fork (leaf 62127843385361) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4325753)) (leaf 4260161)) (.fork (leaf 4456839) (leaf 39192829977))) (.fork (.fork (.fork (leaf 450892194535) (leaf 56515293)) (leaf 122606218076311)) (.fork (leaf 100615985488007) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 45099130993)) (leaf 4522397)) (.fork (leaf 4522423) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4506057)) (leaf 4227357)) (.fork (leaf 4424105) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 136904835915945)) (leaf 4399639)) (.fork (leaf 99509359501333) (leaf 95119232573485))) (.fork (.fork (.fork (leaf 4440533) (leaf 841863304062557166928214392852)) (leaf 132507191861423)) (.fork (leaf 615) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 478275953455)) (leaf 1010224360840251973481320841240)) (.fork (leaf 1129066605497276867736515969096) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 54139323) (leaf 34636696870927)) (leaf 56628003282983)) (.fork (leaf 4391271) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 118209782145159)) (leaf 4555181)) (.fork (leaf 4440475) (leaf 4571545))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 141304224768237)) (leaf 4301323)) (.fork (leaf 4276533) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4358523)) (leaf 4587977)) (.fork (leaf 4210971) (leaf 4424141))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 443777786579)) (leaf 136901614280857)) (.fork (leaf 53959077) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 625)) (leaf 629)) (.fork (leaf 44535523123217) (leaf 4456873))) (.fork (.fork (.fork (leaf 4538769) (leaf 458677773053)) (leaf 4506063)) (.fork (leaf 69826572574767) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 708149458509379421723259224078)) (leaf 54494462076)) (.fork (leaf 4243837) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 5021876)) (leaf 841863303177095435342177665044)) (.fork (leaf 4538777) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 127008827564131)) (leaf 4292939)) (.fork (leaf 50601672770) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4538779) (leaf 62129856897071)) (leaf 110510650499207)) (.fork (leaf 473846227747) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 114912455614661)) (leaf 139103322218701)) (.fork (leaf 141304358985951) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555702301)) (leaf 470758843163)) (.fork (leaf 55073325) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 96211495673871)) (leaf 114912858317001)) (.fork (leaf 4588017) (leaf 4456929))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 4489665)) (leaf 68725718491165)) (.fork (leaf 55401045) (leaf 4358503))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 101717107974297)) (leaf 99517413531813)) (.fork (leaf 54663675) (leaf 4473223))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 72018481422339)) (leaf 56892171)) (.fork (leaf 4407711) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 119311307448473)) (leaf 114912455172233)) (.fork (leaf 58384725) (leaf 478410187567))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4292941)) (leaf 1119161876109595754168954421316)) (.fork (leaf 4432411) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 139103322218709)) (leaf 58384717)) (.fork (leaf 70927023349823) (leaf 47245819920))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 66528037642313)) (leaf 57731273269289)) (.fork (leaf 83022322917507) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 128107668906181)) (leaf 123709622509769)) (.fork (leaf 66527500738601) (leaf 4276531))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4243805)) (leaf 4555191)) (.fork (leaf 732911281978543928618877485064) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 451026428647)) (leaf 66528440279095)) (.fork (leaf 623) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4473303)) (leaf 91819355463811)) (.fork (leaf 96218744217647) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4358445)) (leaf 4260177)) (.fork (leaf 66526426865689) (leaf 4243813))) (.fork (.fork (.fork (leaf 4571561) (leaf 732911281978543932467369508872)) (leaf 119311441764553)) (.fork (leaf 123710025162959) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 1143928535577249675704961974350)) (leaf 66526426865737)) (.fork (leaf 136905641205941) (leaf 470356140827))) (.fork (.fork (.fork (leaf 4456857) (leaf 47380054034)) (leaf 139104127393965)) (.fork (leaf 140204713140347) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 85221748859011)) (leaf 70927023743073)) (.fork (leaf 4342091) (leaf 51272843340))) (.fork (.fork (leaf 53332690051161) (leaf 990414902064898750246649135120)) (.fork (leaf 35736342732817) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53331750363153)) (leaf 68726792233005)) (.fork (leaf 123709622493337) (leaf 4538835))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 141303956119769)) (leaf 111610833232003)) (.fork (leaf 4588027) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53286355050)) (leaf 443509318355)) (.fork (leaf 1134023806189555049689116655690) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 836910939368709853920291733522)) (leaf 732911280207620468745741565960)) (.fork (leaf 101716973494325) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 139105067032699)) (leaf 4497955)) (.fork (leaf 141304224751841) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 54696447) (leaf 46173003905)) (leaf 119309428007063)) (.fork (leaf 655) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 454113813233)) (leaf 87421443301511)) (.fork (leaf 69823216672815) (leaf 64327672045637))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 85218258296859)) (leaf 141302345441489)) (.fork (leaf 123709622493385) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 762606125262424593148619816980)) (leaf 127008023044231)) (.fork (leaf 1252872095844639916863203786938) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4440501)) (leaf 58384743)) (.fork (leaf 69826572574823) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 87421577420827)) (leaf 4325661)) (.fork (leaf 117111747322053) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 51129505521691)) (leaf 41877512257)) (.fork (leaf 665) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4243717)) (leaf 98416693764227)) (.fork (leaf 58203051) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 69827109511223)) (leaf 1138976170883411369896696709196)) (.fork (leaf 48856629288) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 58219437)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 128106594902153) (leaf 463107498759))) (.fork (.fork (.fork (leaf 44964896879) (leaf 56924943)) (leaf 136905641074869)) (.fork (leaf 1119166712108040132263515553860) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 132506789388489)) (leaf 4407759)) (.fork (leaf 792339658304644129070137147440) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 55040553)) (leaf 4489675)) (.fork (leaf 68727597867061) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 1138976170440675999679115264076)) (leaf 35737953542169)) (.fork (leaf 4243795) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4374809) (leaf 437468783299)) (leaf 4268551)) (.fork (leaf 105015105871919) (leaf 119311039013063))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 85222151577731)) (leaf 132505178546321)) (.fork (leaf 673482905652448238364382035976) (leaf 4473289))) (.fork (.fork (.fork (leaf 4325757) (leaf 693292363247137775041065943048)) (leaf 4473301)) (.fork (leaf 583) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 136903762043093)) (leaf 851768033450251791294591041608)) (.fork (leaf 693292364427837485998026178580) (leaf 4571551))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 473711993635)) (leaf 44535120453701)) (.fork (leaf 4424161) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 881482221023039860632889884708)) (leaf 29140078370853)) (.fork (leaf 453979579121) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 53332287234073)) (leaf 599)) (.fork (leaf 100617059360903) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 58384671)) (leaf 4276521)) (.fork (leaf 57105189) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 58384741) (leaf 1188490447982663666200514658400)) (leaf 1064700371882249584611865968782)) (.fork (leaf 635) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 123710025179345)) (leaf 4309253)) (.fork (leaf 55528894341157) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4325659) (leaf 464584073995)) (leaf 69826438291503)) (.fork (leaf 130) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 44535522664463)) (leaf 66526426882133)) (.fork (leaf 4432411) (leaf 4260119))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 58384767)) (leaf 57731139264581)) (.fork (leaf 139103053652125) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 140204578824415)) (leaf 124801482793059)) (.fork (leaf 130307497500845) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4522395)) (leaf 473443525411)) (.fork (leaf 128108608643271) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1084509830141125496230477217846)) (leaf 4587989)) (.fork (leaf 99515801968661) (leaf 4227345))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 62129454243913)) (leaf 141303956300009)) (.fork (leaf 1223161534459014884902752075886) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 124807791796355)) (leaf 1015176725534081272640691126410)) (.fork (leaf 812149115309177476872504115208) (leaf 4555265))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 58039191)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4211023) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 92919001325703)) (leaf 110512261111943)) (.fork (leaf 58022805) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4342109) (leaf 657)) (leaf 476799378221)) (.fork (leaf 86322065793051) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 51132727140421)) (leaf 457066963705)) (.fork (leaf 1119166711812874212685653246020) (leaf 460288582399))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4505991)) (leaf 4555235)) (.fork (leaf 105015642808479) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4227369)) (leaf 45631544647683)) (.fork (leaf 1079557465668652625655670014100) (leaf 442032743119))) (.fork (.fork (.fork (leaf 48453926946) (leaf 132507057823917)) (leaf 35736342700049)) (.fork (leaf 66527500755017) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 136904835670185)) (leaf 35736342749201)) (.fork (leaf 132506789404841) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4407727) (leaf 4465183)) (leaf 1267728283084220674327277207680)) (.fork (leaf 64327403610181) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4342041)) (leaf 4407799)) (.fork (leaf 53332555767837) (leaf 132506252353743))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4456849)) (leaf 52228882915351)) (.fork (leaf 4522421) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 95118293082253)) (leaf 4301323)) (.fork (leaf 123709085573265) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 455724622579) (leaf 48934106112023)) (leaf 42336097181701)) (.fork (leaf 141303956250817) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 123709622460617)) (leaf 4342049)) (.fork (leaf 140204578660475) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4276569)) (leaf 56630151028807)) (.fork (leaf 48933703852101) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 35736342749209)) (leaf 4440531)) (.fork (leaf 444985893593) (leaf 4374825))) (.fork (.fork (.fork (leaf 55450203) (leaf 66524279119897)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4538827) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4424089)) (leaf 4358509)) (.fork (leaf 53332690018337) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 138003542139035)) (leaf 85221614641283)) (.fork (leaf 72019286728707) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1049828770395719859609753681960)) (leaf 57645927)) (.fork (leaf 53330676293661) (leaf 4211015))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 812149115899509319876720754696)) (leaf 911196409186092209084383756336)) (.fork (leaf 85214097530891) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 114912724066501)) (leaf 4522491)) (.fork (leaf 4407767) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 931005867666333557036501762104)) (leaf 4243821)) (.fork (leaf 4342093) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 57990033)) (leaf 1208304440598833875861399470184)) (.fork (leaf 4473267) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 125909316690019)) (leaf 125909315919971)) (.fork (leaf 4555201) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 131405666967751)) (leaf 136905372803301)) (.fork (leaf 29138736029701) (leaf 55417431))) (.fork (.fork (leaf 31339772813353) (leaf 4276563)) (.fork (leaf 822053845287203943693542785036) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeac21f856b110d309e24485cf085530964e2869a96432c840c64b239646026a611c82116712cde0578b36966b225459a4c218122251a60fc631058930763ce8482983704144394c198a9a079a60bc3a7004530564e786a898270d1c40e4c118a0a067a607c8f90bb9303613a8742981710cc0564c0992ba190a603c2e10f89301624a812298070edc01a4c01932a19c25ffc3130fdd2ff6265816297f7232c2d34bf984761c1a5fbc3f300e92fd6074885897e714dc0e84bf193ba1aca5f7c35710492fb648285ec97d70a0c3aa4be98a1a2caa5f3c1a516552f964818b2a97c7179c5954be184f62caa5efc6910b352f76348822e97b71a441f34bd9965610343004bd79656023c3004acf959e2caa5eac54b16552f4e0f28b2a97a30e945954bcf80422caa5e6c9cd16552f2e3538b2a97930d145954bc790362caa5e2c50316552f0e0ce8b2a97830abc5954bbf96561dec5964bbd9656039c5964bbb965614d45964bb9965607345964bb796560e1c5964bb5965627645964bb396561ac45964bb196560d4c5964baf9656208c5964bad965614445964bab96561cbc3004ba99656106c3004ba78d2201ba5d2c92516552e8e3078b2a97430ab45954b9f8d22274a5cec6d316592e6e1de8b2c973326645964b978cee2cb25cac31716592e4e59680250539292e5258b2c97232cb4355829c971f257c5964b8d8c8a2cb25c5c2e316592e263e38b2c970f125c5964b85824a2cb25c1c89116592e062b08b2c96ff07fc5964b7d87722cb25bdcb2b0d6a2cb25bccb2b06b22cb25bbc82716592dd6596851316552dce59681a716552dc6596875716552dbe595844516592db659680bd16552dae596896d16552da6596865116552d9e59682f316552d9659689a316552d8e596827705392d865968747053928fe51f8b2c96bf2cb41478b2a96bb114c5964b5b818a2cb25acc97916592d5e17f8b2c96ab1f5c5964b538d22077a5a8c95d0c86034a5a7c6410a021524391825510e2056440c889b085e01a25a6c7bf05552d2e0078b4786e21382592cb250aa20b72597c795165a292c5974b49910e196428d8b450ad610fc5a48b2515c62cf4186845105ba0d8c2a8827d025e05b45a34b49859e0eac16e4b478c4a2cfa5a2cae30b6a2d025a1c5b515ca2d063c58b3f94aa0ec259ecb21138a29cc5388267031a1a6c5934b3b920a17b41494b398c922cde1008b3593fa27ec5428a87096225ec30e83150e192cce16783ab087d2cc62fc8a1905212cbe11f8052965724ac5954b2d8c2a2cae3928410965310ac537873a964f10ac582873a964b253c591c8e71643271419c4b1f901e14a258ec1910a512c6e4748528963317442944b1784d614a258ac7330a512c4e2108528962300b42944b0f931614a2586c6650a512c2e1138528961314a414f81b8960f14a442381b8960b14a41bd81b8960715ec3004b01841e180257fc6e50c012bf61e6860095f701243004af9935e180257bc1f70ed12bd6019876895e726443b44af18cda1da2577c30f0ed12bb63f6876895d718343b44ae98eea1da2573c6bf0ed12b963b480c908b92b8e3b4897f08b92b863b487db08b92b7e29481d501ad2b76294838d01ad2b6e294801301ad2b6629489df01ad2b5e3b4877106ed2b563b4846306ed2b4e3b480df06ed2b463b4884f06ed2b3e4a18600959b0eb43004acb8c0200ac14e4ac98c02089414e4ac78c021bcc14e4ac586ee02643b44ac38b66035a560c39101ad2afe22780d6957b035c4ba88429577035c25688429573035c4538842956f035c1088842956b035c1e788429567035c02588429563035c4d88842955f035c3bb8376955b035c23383769557035c07183769553035c42b8376954f1ab43004aa586921802551c81f0c012a861bb850701ad2a7e1bb88fb01ad2a761bb85df01ad2a6e0768376953321741bb4a978a760dda54ac9e106ed2a4e35b837695230d6c1bb4a8f90520dda546c377026e0002545c37700860002544c377134a0002543c3770d0a0002542c37706460002541c06503712a0648e81b894ff0a940dc4a7d8ede06e253dc461037129e60dc89f10a5129de0dc86c50a5129d61b681b894e706e414a852894e306e44c2852894df06e43f1852894db101c14e4a6b810e0a72534c62b0539299e160829c94cb1e6414e4a6385521172530c46508b9297e428845c94bb06b422e4a5b8bee117252cc45d11561da252bc45d0afe1da252ac45d081e1da2529c1b90262210a528c1b91132210a527c1b90ada210a526c1b9040a210a525c9d10539292614e80630c01291e302829c948b0a74150860094870a7406d860094830a740678600947f10dc14e4a3d9216210a51dc5ef108528e62248842946f02fc4214a3592e2210a519c655108528c64d38842945f1a1c4214a2d864a210a515c8430e36035a514c843010a035a513c843127a035a512c6291085288e421854301ad2886421801b01ad287e42189c701ad2876421833f01ad286e421881501ad286642184fd01ad285e42184af00012856421813f0001284e42188a90001284614e83110c01283e0b0829c941b232414e4a0b8b4a0a72504c2390539281e380829c940b0fb414e4a03872a0002500c017000127fe000855306ed27f600083df06ed27ee000805f06ed27e6000891b06ed) (q (ReplayFast.packedGroup 6 0x28926c4c58b096d361e25b858b0fb136165fb85a89b07353c5a14d818faa26ca6bfc72310e135f651f821c96472c8c16e4b4189222dbc31d4d6597ea359262dcacd0f92316c2454b458b6a11d41b180c3042605f4161801f0bb222343df873f05561a945a28b3f8902146c2e1865907a130a66148d4f18552b965468ae5167e0aac1b1811f0e7e1a9424085c307a21964228851b061a32745a04d7b8e260f4a6bcc55d046d2c9e52b8bf516c226ec0a4895110ce1aec5a98b75106d2cf62448a4d14a229c45398b3d164e18d414d80a3173206f2650cca10b9135de60089a9152a15d2642cbf5147e32126bacbf5147e07d45c6821c9ae72eac305806c9ae3299c1ce80f09adf2b3c5fd8834985b2cf461682dc9653015c5b8880496432c245838267164230945944d6d97da04843c187fe992f039464b4d6b991a214a6b4c4a30709359e61c883e9acb1fcc62b4d5f97f62e446af4d638e5a11c26b0c7b50c12046a6afc85f170e16026aecba9107e30e459d4c6398c607ca6adc8c70ee5356613386349aaf066c40489189aab2b3c0a088349aa70bdc4f68ae69aa32fbc3de4b498306252a659cbfb159e20d25a6c30d196e084c0be82c3003e17644468b4d0e7e2d246594d4f960a2cce2158b3305b935364fd8cd09a970f4c6a4c7130601351e1cd831a9a8b33043fe4d43830234826a0c487184617e269fcb4713d534f600e860b135134ee0c08d2113d6111c4fa85cd18ad341e0cd8d06993b221c2b58c9d087d32e622a8cb906cd34e639f811e9a6f0e6c0544c9d9612327269acba3113618b264ecc9d14de1cec16e8c251a670eac13382ce9a632e6c4f94d2f891210742e7880b165134b6601820c9a571f3c4a04d298e46040a693c2890b6d3496168800714e9348e432851a9a432b3c5fd88349a3f33f421f856b110d34763058c80967f2b946488b3e9a37275c05b4d198a2a070268bc4c90ee5343660d866b1a1934562e1879b046132f665e88869a27214c3bc85229a23028c2158b210c6932065f086a31901343e3818bc09a1b174c4304d0b8b861204352827100d202944e586fb103221c44708cab02b2155c1538447016233ea684c60b15be2b6c4588cfb12ca25bc37589b69a0f0b640224d058aae0dc40584d039686146a680c4890e7633fe405841c99fb13c413382cf07560b72675c47519d616d2672cc290b6a11d41b1865908a2146c186886519ca1c5a67dc4a1159604aa646c5331919322e0d98c8a964b2c942f44c3184be30c265bccb7051932466488624964f13c45934ce199c221fa67cc96913ae0b72630cc610dfe157454582aa99d333a44d44cf78556157437f4cf586e2155a679cbd10c5a20fc678c7fd19df128c0014ced882e0e6c1eb4ceb85ba221c1d58cbc99d3112c644891899cf30842b74ce5960e10ac16e88870b9e1b6424489d712d1338e40c842e99c31cec66fc80b0e6133760608cdb828a0de266ccc0915ad31866308c3099af11a42e281fc99ab0dc432b4cd389122c9e20e85cf10162c9a640cbab1901334660186e2998724846614ccf86e224ea5cfca9d173d30a661482dc999b30a416e4ccb8e9e1eea664c2c90d5d331e0ac806909c609c424086a4993b327416e4cc589c61202661cbab17d2205c6404c638f5e1baa657c6a5195d31b66188c6d166a318c3ae4cc1850a25ca65fc6d90e2d32f621f856a98bf317c48b4c6398ae318c1b34c579752315a65dc39b057d32e60a3805511c92cb65fb8b2c965725dc4d94b2d87ea1c245968133165532de4f382b7192305b46488b2504f932ae0528819195621c265ac6a50e7d328e65185c899671a941e88cb18b861202657c27100d12c8e1d58b23014532b648487ca9957170c470848102b21a946538271054e01a2654c5150d15329e4c68bbf0ccd32963af87dc9947015442981470ef2148c22a4ca188aa051c02a4c9f873605ba64ecb0708562cce4438b21166615aa630cc6104bd2b5e5578ad715ba06fa64dc0f9122132665a38218992f245c64ac729019a16144dc4c938f16146a648c12f110d320603689a919021bf2647cc1b08e132362fe8c8b9302086c34984151861322628a81ba990f2d845fa8b85190b26ec530858699072fd42858b850b0d32063d782f898932fec56781ed110227ac5cf8c4898f72a9456f8ad918f531fe251812c98fb00ec56581b098f719842b38c45036131e65d481b498ef096463ac853038a1de441d4c7394ee0f8a638c52515260a62637ca0517da0ccc51ac17f146a095a636c9630a12121c635c72910a626e40728585122e0332634cbfb159e27bc1c2896f050a15540048c4898cf2a142584c658aca1d141484c6384be31864dc8585019a245c62fc0e510a531763d0823d0b9a2a945d583410cc2314c0da4c39987227d2629c37918a606c262dc9090e9131661bf81451159315e5e8883e989b2fec6264c558b9a20fa629c909039531461b889f4989f1ebc4b24c4d830220d2625c39b082d312641a84f51599311e484837e988b25943d789ee988714542984c419606080a61fc2f9187b1ebc0f94c3b8cae30e61b8800e986f0e142518008986b27d41b889ea9867258c2b24b39966e14242438a89035d30c6618887903422ce2618ca89035d2d062da8b40985f10ac16e8b21185b0b3c1d54c2b984a1cea614c267059e) (ReplayFast.packedGroup 6 0x3bfe29683f91c353bf61cd859316153bee1cd831b1c912afe1cd875b157d3be61cd87811c353bde1cd84ee9deb0e6c0ec4ef387360372778c39b12193bbe1cd86a09ddb0e6c2164deb8c720b546f54eeb8c72167470b4def8c720d746f74a258c72092c5124ee98c72254a773c639069d3b9631c88a29dc718e431f4ee18c720f9276fc6390ec53b7631c84cc9db7165c1be8a749db3165c0088b769daf165c2de8a2498e7165c1158c729b33165c44e8d989dab165c4338b529da7165c4ed4ed18b2e1daa767c597052d3b362cb86789d97165c4914ec98eba10d424e4d918eba258c59a4c6792f6196c6c88c669d8f1ebc45c8b0a9d8b1ebc0068ae69d871ebc4938bc09d831ebc2aa8acc9d7f1ebc1458abe9d7b1ebc22f4ebb8f5e06a275cc7af0cd13ade2118dea9d6b27dc6f54eb38fd231ca758c15718e53abe3668c729d5b0c2c70b4eab9182385a754c5271c2d3a9e0e98b769d4b08a45234ea387c2291a750c4bd148d3a7e45b8dee9d3b04e46cc4e9b894e366274cc5731b313a5e2c88d989d2b23645124e9382ee2892748c4dd14493a3e3c68b529d1b01745a94e8b82a62c2a744c30716153a1e25f8b0a9d0b21545734e8387de2f02740c881159939fe1e08e489cfb26747244e7b807a392273cc1ab157d39de4878abe9ceb01e470d4e738566386a738c1dd122139be40c80a49cdb042c1a54c31937230c2593cbed0cae111c00785209b1f363c5934c7d8b122fb460d85f3012631f269ecc011a7934ae5f88d2a9b972e646e54d1d9802295c5808d1c9ac32fc46b04da1983e368251acbed146935c660d8d70981730544db4d3597e234d2698cc0b1a6139ae606848c9cd3302c0024e67980a1e92732cc0510f5398e5f889569cc3305c23f4e5f97da148272ecbed1229396e5f685fa9cb32fb441c4e579492229272acc070b19394e60380589ca3303c26b4e4f981e234a726cc0f0489392e60781709c9328a43fb4e4797da1ffa722cbf7111d390e5fb855e9c832fc43da4e3f983e13b271ecc0b098138ee5eb81da9c73307c3b24e3798161f9a71acc0b02a938ce60583089c632fc42054e2f97e2022a716cc15136d38ae60688689c53303407e4e2798020f22712cc011351388e600820a9c4330040224e1f97e218b270ecc010ae9386e4ff846c9c33307c4df4e1794b21be2562cac5017138565fb81649c272fc408d4e1197e20b5a707cc0b0379383660f83309c17307c34b4e0998020222703cc0108113816600893e9c0730041274e01980a10f26ffcc1b01e137f660d853e9bf72fb412b4df9980217026fbcc010e3d37d660d87849be7295c41b4df197da238a6f7ca29105537b65f6817e9bd729e43d94de9980a02d26f3cc050bc9379660289009bc730143a64de1975601b26efcc010dbd377660d803a9a8f2fb40d84dc9972237226a1ca29098e2f3420981811a861fdc6a3836498db2fec6364d999496366259ecc0b167935f65fa8d7c9a432f346904d5597f63552686c3271a19315e5fa8c56965f2fec5974ca79816329a6edcbf11b292e9e5548ba696a72d845a94c73972631ca594cc1f16512d065f88b409bb3302c4228b750a55375e60d8860989b2b3c6264d758a1635d26eacbcd1a85374e6058a4d14a20da45ae852a9ba3056447088709b9f128c2e54dcd94d2244c39683fe9b97302c489847b13e537265fd805304b616026e3cbf70f8536a664b86ff0aba36a262acba917ea08f462a4dc593d6370e1b887409b830e8c1384dbf90ea357a6dec77f19f536ee26288710dce1c8a62dcc050219365e0b9814b102e182c0408b0114222b3c6cb8c5b18362b8c506889716162a8460188b90fca1ebc0a2856906be00ec2f9875898b7192c1cd85931615365e5088c1b16022eac56c8adf1b2e316c4b287af0ad21a7401d4c678c3a27ec6334b498ebe1f741ec8b489b73007c6d8c2c3164305f4675c213196f32dc061836319d60b3c59084751b6216d2646cc8d10a536de1b18450992f214c64b8b389b5b36b433d88869b5b24d46d64db58d1a36ce0468b4d8a9230a62808d6b8c8236ae6d583eb1ad52d160af8daf9b5e2d146148b4c9b6330a41864daf993a2d126d6c3930bea04f4346808d0a9214043208da910a632341da83ea9b570ed454582aa9b532a2c1554da797ee0b1c4664da58baa09a43ef8da397ea28fc47e8b7f0b0d36865cc82bb09d9367e602854e999b1e842e68d6797ea2ea45f68d671071366e60d8bed0be6024c01d8d9b0bf53096308836a9b0729140a8805d16c232145b78b52985329cc5388c28984727f44fd868f05a2092c5124b37966e0a42598cbf104a5363e52b8b6116e2363a636cb91020e085a52fcc1f09da297c34b4c6195160aac2ae86ff17e22a240d78c6118da233c1b34b39951206bc55d8ab7090e2ce46118b3096870f2c2384b3f9722204c1e58785042e35266a483fc95cb2a341558ae5023e29c4539873f167e2d0c6c1873b184a333259fcb3f0d49322e0728c8a9b3b307c5ba8b6f137d2b5e604884915ad366e65681ca9b33289c1044d9795b22b7c3e44d63931e358a6cac721176e25026c9ca53149a29a428f84d09b23265c2d64d73916235cc37e87af0c160be46bb4d8f906e2dbc0e18b5309e60ae26c6c9510dea291a6c5c8af096e0b4420f824b0fb2085c0298a37145e))) (q (q (ReplayFast.packedGroup 6 0x2cdc1fd8c5f18622e147be83011e8a3fda803cc5717620dcc802cd371b8d400e2e68bd1119e3dbc6788b309f7b32347de50019e72384c5bb836f1ff13ffe5c28f769ffb3fb462b4ffb9afe30a408e8ce29ff30e7c7c04ff79af63fd67bb87351c8d2e6e6bd8e469fa72e6c7e94ff395aa33ea7f8cb871c253fbe63084c71fdb3be41b94feb9c8e1cd47f4cb851eed3f9e6468c649fcb32c47378f511fc63f546e84fe3996239bc7a8800b1ba13f6e6468fda9fc32f4c6384fdf9a8234e450c8b369fb72cd47ed8d909fbb2f4c62a4fdb943233226dacd811b6a35fc7378da89fb322147c84fd7935619ac6fa4fd5941a2d747464d2f89e234ba7e9ce691a6211646044fd198be32527e6ccbf1f993f3e52a8c929f9b295464d4fcb8f6e38aa7e4cf09077d3f1e65f8fc59f4233e27e1cf511ac726ac6b14fc1951232345118a1f1f793efe5f480670a7238d27d5ca53149a3eac7a84fbd9b222cd45588cc89f77288c7dd8a1f15622cdc5448d389f772a246a04fb9951633da7dbcba11c3d2aae5458a891d892a7e50f8b3714462a2c5448cb51992168c6514fa3944636446648a8b194232d47d14fb19f62288c50f8a2b0d963144677800f0ffa396c59d8a9f154618cc7ac8ebf166a2aa45558b309f6b29cc5388ae59ab234445828c2a9cdb345c6898ca11446287c6198e6d192a317c6ad8ae51f4b3e946644c67950e319a7d9cf5916693ec661287a3169232847d7cae51f47168c6894f5b890a131c72c8b4b166139b66198a23143e39b47d18f5a9f5b2f2c7b74fab82d629144684fa99796099412c8fa79ede30d46b74fa5991a3e8e5588c649f4329cc53884f119a533a66008ba919d1342656c8d0899e72fd45d48cf29abf16bc5f68d5f1a961ffa6aecbf51ab935ce5808a571ae532066008a57190134ee5fa8bcb1a75330e52b8af9198531765f68bf518b93e7e5c88bfb075216026b1cc1b14d2358a683c4cf1802341a63dcbed15fa31ea7cecb650b161b6c3404e3b944e14b415a8e3a9f370e6c2208ac49be72d9431c80410d012d8e5b185970d7637ca7cccb650b2e0f143404f978f5e1d445624f95944e1ebc4318e3a9f272d8c0e18df29f232d8c0db8df29caf1f4c72b4f8f944e1e2471d4f8d944e03dc71d4f8b944e11cc71d4d9597e21c2c2638d949b432e3c6d04d938e5a28346c94c5397ea2f4c5528ba917da19cc25c886f18a60a626abcba917ea133c6ab4c83947e320a6a8caab1aa13e2660e818895a72ffc56981989f0f28fc5fa83da9f0b28fc5fa86ec9f072ffc4444f8197fa0382668ca5319a134b65298d2c9eff2934608835494272fbc509884c9efb2e445fd80529ef72e445fd83d49ef328fc5fa89ba9eef28fc5fa85869eeb2e445fd82169ee72e445fd85809ee330641c74f6f97522fd441f4c7997ea31e27b6cba917ea2462638cbf5175231c2568cbf517520a62601cbf51752149256acad518062b7c3ac4a1795aa300c56f82869813302450b8986974f2d7c4628ba6973f28440f68b9e96a3285c5a84bdf97fa2b445ef4bdb97fa2b445ed4bdd97fa2b445ee4d4d94a635327b5ca490e2605e438e4f699492251426f871c9ecf29242cb85bf0e393d9652488dd0e39378652b8145118637827b1ca57094616846f04f6194ae0dc411a8de09ebf295c3d786fd1bc13d7652b815d1bc12d1642981c5168a18443614c8b90a6322c0e24c2590a62d146124ca586ce32941ec84e898630d9c61880cd0b0933260d78cc90bf135066a081ae96932d240d74c8d835e0b241a54d39835e121c2844dad85221d742f0849c966b0a443ae87451669337e16e842b01461cec66f8dad0226143a6d6c7cd1b59346e16e8d1b0f7534ce69982dc9b6f0b741a882ec99230ec41868c911b6d324e64983b09937326c1d84db3861a13146d98977009934a618684751b6d2cae595830c9b6b36d417e830c969b2d3412a8158998b05646758cc496432c843178230985308c46948c289b630aac37d8db1074634e26dcc2ab00d236e447a811e9af30aac3b98d79191932d61558cb5023d3d6e2fc810b0d5d3d6601385f89eaf10ac05185cf0f553386670842a99ff028c39d8cff0f5535666ac80a2996f32dc2be84c49eab1b9c2624dc18df601a46d88dc09ea71bec0348dab139610ba7a8c6fb139602926b5cd6b06861bea671c06919c636aa592c8870f762c942b54cbf997e221a6d7c887007e01fa68bcdaf1a2d291e3898595148d2d4e389847716a53d3e38987d09e9b1c4c1f44f4b8e260ff27a4c71300713d1e38989ac9e8b1c4c3ef4b778b160e2c5bb4f438b1603ec5a94f418b16088279fc58b133d3cf62c585fe9e77162c0354f398b1609b279bc58b04592c2e0a287e516152b9e0a2852f15cd343e0a28d0e959b05142458acc9e6b05143274f33828a2702798c1450bb53cbe25181c915cd3cb625181151599386e251892f1c353cae25180f49e53128c4164f27894600ba792c4a306393c8e25184389e430dc41c18ae697830dc40388bc09e3f0dc430d8e1a9e3b0dc419a4f1b86e2094278cc3710ed93c5e06382b916a53c56063897c9e27031c32f4f11818e065a787c0c7042929d64a2884b14e93c364a287eb1c2d3c2e4a288bb148d3c264a282409e0f25140a64f05928a1972781c94506053c0629687ad1599392629686d71c91) (ReplayFast.packedGroup 6 0x391c6fd87b1100e44e65ac8b6114963b4c6cc910b1b1a44de5418f7ea26b286467b8a7ca267142c0188f84a2632a9c1fb8b03159a3e3a896d12d1e563c942db8e1b05b23dc2897cbfd19f544b608e825d1c3544ae33790fea2532d748854e4d9dbe30444968b4d034610ec7268c091c1d449e5e682590cde35bc892cd3f1661448e502892d169a2d741b4910b16a626d48318e92a2432a9c5d08bcd0b9a444c3658c5119de3e544f583f71aaa3a1a7cbcc211fed2d965b28f96a23f047412e8ef89fa33f44879511d98d643ca88dcc3322333f4469c5117919e44562e68c56a227233c62b4a7d98d63502888cc5f186144265ae90fb86d23a3287eccf721fa317c64a90fb19ee4424888910919ee43944fd8a7ca22343948058dd513d62d1c5e684c702ce34aa887cba3040e387a886ccd91c79442e1b48ed4a1bf1f0486f510998423fda883cfeb11d602747238fff1b12013a882c1951a01440e5be8f9ea2032d645038301096635ec5a98ed31b3237ec1b48a7f100e3dfa87fc3371b8d29f66d48b2b140a350c0938c290f820b2c6f6868f1dca3b9c69690129a77233c69d4a3f82a23a347bc8bfd182e38927f5ca05170a3dcc1808f451af63faa847c8cf098e17348478ddaa1ef2d7487b50139656304c0938563185236cc3e08c37859608cc6f350fd99ee43a487e8c5f192a43ec67b8c5f1496438c55286331b52439459583051cba30dc809800f1af228fc5c28b471b2a2d6450587cf040e402c5a6836916a63b547a1830102923fa47bc81f1013a10a431e8ea514fa3dd287ecab121e6438464a50fb9b222a2469c50f985b23be253eca7d1ec943de1b48ed50292321287aca891f7943ce59b8a891a7143c63858bd1199943be68d8daea1db2de45c28c55197143ae3858d9516963962874ccf721ce30cc62f8c95151234e2873c9fd18cd43966358fbaa1c719641e88cb11ad63d446bf8da916563eec64a8cf718bd438667b8c5ea1bf0b2c6f64fd580163f5286ecd1521b71f046f650d989f237b286bc7b914d63e4286ac91321a729b422183fea1a328fc0a88ea103e23dda61bc6331baa30dc72e50cf9762371a6b8c4f11ae2375c61384fb160a3402866cbcd1baa34fc69a50cb8fe62b42864cca91a69431e7a285d4a18b37641198c08a187156c6be50c18c7a363a85fcb8b08523de2843cbc3210d42f65c58f76a17702847bc50b9814e1c1409d8e00a16f2e3439c8f78a16b24dc70950b396a63a6a858cf950d9542be4d08ccaa15b100c26c8d2ea1573c2437450a99f2a0be2853ca4d14a6090a852cb6d16d63a82851cb6d020e045c6c68a831a4942863e086e11bc5427e24c8efaa1371ba44da8f052136366284ecc0f194d426e5b78f7ca1332e1c7b94b5b8ea62d6c6cc50979272235469750958ffa376a849c93911aa40da669c4f103c2204c669509183c2204c692508f99e2315a846c2bb1fe1422e5c28dc8a1132edc7ca508784b235ba821cd330c4e16e482150859ad2396282bd05719f5420e5a38fb6a103311c7c74df18f8237c283dd07b1a6541c65ca9070a0ff310c25a507d840e374283dc2bd048e410a83bd0771a6541e68328c74a0b7283c82d507791aa24e482150759fd202747b9507392920fc475a50718d3e3aba837cd3308061364821506d9ee641ae4758e46a0d328241318dfaa0cf330471150659b4632e2831c1211c8d41866038cfa988b31146a3505f810205cc18f903ea0bb2e1c7be505b96b61d4c74b4cdd99ba377a6e2cdc51c8541665ab8a0d2055415e3258c4b1ccd415662786ea9a0b3414653505383c240da828cf05143e2d545c38d991efa372453f8a74a09f1b846ff504d960e2c24697504b94d2323a824c5eb16aa283c74b504794da3aba822cb09160e34cc821d03d185d41066648a191fcd40fe6888d59207b29bc615503b93aa36b47648a191eb140e643a8f7aa06f30ac613503594d21b846474c3f987e388a819c4f10a820cf4669503180163f52817cb57205540b66468d13194140ae28f8e8c9f372d947cd4fcd9f2a27bc72c4ae395c63f32814ca551925409e73190259e721f62811c26518053e1e5c58f869a9f353c2da50218de23a843d88deca03f18cc72c501d943e288c6648b36a0372de45e68bc7202e2d1480cc3a91ee9405e68b8d12a02b2aec77e4ac596ca0dc413f8ac4a02730c45e887f3199940465448d391a8236445588931166d403e32c8a551922324c64e85b4a01b08f44678ec918cd402e6718d7f0cb22cac1e88da9196232ba804cb471f193fbe6648b36969f14e445882a71c46329c3db8cd8998f34e46a08ab1166d33ae67581c70d7a331a6d5cb4f1b552e6e4aa8f88a00f19bc0c588cf17a2400c19790069fef33dc6bc89fd15123fdc62f8c949fef281467b8d391fee34e45028cf7173634e47dd8a0516c22e4450c83fb16b235047f786e9136a3c146cc8f7b020e045c7858a8314e93fbe2098b5907f617345fa8a0516c22e447238dfb11d613e439a87b11ef6050c18084b30fb23c545a98a471da6366479c8a5d15063dac34c89e31efe20f43638ff11b222f444678c61098e3fbc1b98bff1a6e40247ce8d250bc63ab2804ced916fa322c1978e43183a3ab25cdcb3715623504237887502423dec1808d7b1c8d3fde7fb8a0508de21d40908f7b17360c027fbcd411562)) (q (ReplayFast.packedGroup 6 0x2d544988b8714162d8452583a92206409c18084b30fb22d4c7698d99221644e479c8f7f05a607c47098a8111e221b48b987130986385a8b9c6171db130260a484b320e9286e5058b611436292c7698d991efe2a047cc8ed8a2a72a9425c85ab1a8e1b044f78ef121f2447c6278ad51c062c047624e039416225c2b38bfd182242ca809c3991b653b7e6078e22a1f3270c87c4c3b954a12e42d587b71cba30ec711515d99ee450c62f8da9218a30c48ae8b79170e2e046bc8c8b076606042e6861f0826282c50f8b2b1dbe0ecc0c08413143e28743478ee51dce34b46598fa920260d9276fce470f8230a4843800913d60d946778dc31e3a3bec6388e4305ca2584576858f1f11457667b8c5f218a30c430f8a0b16c227e48a18da9143e2cac5aa8a4b22ba1734209818117963b7c5488fa6a2bb35e47fb8fed1c8e37ec47587b121320c042598a4716a6366452e8a8322b93c367b583891efd42d64e48c711bc732247ae4fed8dd245c478291029dbf173430f8a0b16c22d545258a1f1dbe1f043d88fed1bc6282c5aa89b5009e42d489c4de39bf644ec40387371c260e7c3c88e8f16a63c2c1c491371d353b7e76f85cd0c3e282c5aa8a1d1496287c723868f0dd226d40278ee51dce366476a8f391a5a398c709891f1e0e02ec055893703f634946f18fec9dbf173430f8a0b13f22d5450c8a1f22e2391c3e08fed22761cdc37b9164a16b3ce485a4de38276378a783cb61107a3cfc7698ecb1e0e3dfc5408a7f15062ddc6c686170efa0b4c76f886d11e23c3276fcf811ca2296c70c50c58c3e282c5b08b5514962e2c8628da302923c0c7658d991daa1ba44778e472276384c3d8883d1dbe3632862cb8b0c3e282c4fc8b55143245c472387351eee22bc7818ee111de459276fca5d1f0145c65aa8a190d1e013c7708f3922c945be67b8a8922dd42263bf90889807300c7d651519ede300e1738c02a1132cec6ae908913dd45be8b78ab1166e34e48708c94a2df43f47e8911b22de438c7e890e51b5245443d08b5721c63f448b88edf170e36fc1808f4519093b7e6a08c5f192945c688885cd047a2a9c6b38bc519160ea48a38d4118be32528a8cd7922a208f42d58a912222402c8b88b8b154e1e845ab90e516563b7c5c58b57154e2cac6d28d610f222d348a689ef060a397276fcc8b04b22f0c84380090d7227ac6238d69229a370c72e8b4d21fe301c34a879106d22ec46148d611f1e10942ea873718223b7c7a38ed1218a380a8b8cd4118be32528a8cfd10f42438c5538da91cb2003c628915121ca3f4455387a11cb2072c623908719162d5c4fd89fd1b4622bc5128aa70f4239640e58c47210e322c6d18f0311de2e2c8728b2b13de45345a6914b1ac245c425c8b8b154e1e8472c800f19aa27bc8728a371466454c5db8bc31f2a322c47e8da3115e05247818edd1dbe3b444778e151ac22da46045153946628dc25c8b8b154e1e8472c81cb188e003c66a86c121ca35546b78259191623f46d188af02923c0c76e8edf1da223bc70a8d6116d230247e68bbd18d22c0c77e51718f22402a8a8d1110b9a3eb28b7d0e722de45446bc8a0516ae438c6d4853d20c61ba44da804f1e063b5479c8b5722aa322c5e1833704b22a9c8728b2b210e1ae44f58365229a370c5a68369201645c42678a91222243fc7218b8b176235847318f95123e0fdc6d980971df945c68aa8c8b22e22ff48728b8b22963de46b08e631916305c4368c0f123e421c8058db300121edc8a951719f5244428b7cd4118be32528b6ce411c0e2fbc5ff8ef8969f0f1c5a7516b847a2f2c6665169860a14e42b18d4720fe38b28b3c5cd154a12e42d58d47001e072c628916318f145967098e63123e284a8b1c19b003a2b9a8b0c0ff1ee9457e5e58d66a027133c77d901320153fb68058ffb099e3fb47d6515d802a3d9a8add1311615455e4419156a2b32e2c7bc886d1ac1455e71a88491c7945565c0851d1cc5454e6608e26a2a328146af8d4118be32526afc12110ea357a8a7c3691c0d45365538ba5125a3e528a5cb8b1b46147478188ef1cc530266078b2b182224b45a6880d1b6630243db8e6917fa388a8a4cf1f1b65451e42f851d204d3c7e25c87b71a8e3c7c0075025970e36fc8128d60a04f2e1c8138f729f2f40947f850fda1fa450c7268f97151233dc8718fd122362e8455390e70e161e843bf8fcca283450472c5145970a368c6c38f9ea2872a2489a51419ad22f340048d6e9ecb309c00c8d589cd712e459d5085a10a00225a8cad50acd3ba6580860b1bc1448e2a38a991c41393667b8a89223344646c84f97a1fa3e5c54491349f2f43f45448cf71f2e438c4fd8bcd1b5243947e88b2b13fa2e845538a05224244447268fd1224244445028ba121ca2cac5e6912318be32546a08a39146e28cc7748aa717421dfc7ca4ee982f61ae46b782591916368c47e8b7f115e05247818edd1dbe3ba43748e15146a2d9c8858ed5169a2d441cf85d71cd636cc0ba89931c61448e5028fd1154e27ec4fe90e522463e5435c8d6f04b2322c6d188af1e06289437490629c9b402c0b391271916368c47e8b7f115e05247818edd144a3b4437483c320c61e0c51b8a33165a38545b48b671c9a3e540bd87cf1c3d3cee52e8a8305de1a647c08f3b1ec944fe54c8e22a27b2a44718513b940e) (ReplayFast.packedGroup 6 0x325456e8adb18ea31dc19b8bc31c5638a435c8cb29c532b7456c8c3d1d8a019c6534e2b9116109c20c8e2b1c863cc42024cbb981e1e845528e6f1afe0f446588caf0b5612e46a38d0b0d8227bc007880d1976313c66a8f550ace1edc5808e291c422bb45554ee18cb20f446588cb50b462d5c4fc90fd1cde35fc89c90e31dc2287c50c8a0b1a262cac6508abb15b22b6c56e8adf199230cc873861f231619641e88cb1196a168c7708d1321fa39bc6bf8a1f16562ce450c8ca11576332461990e7218a32e42e6861f192a2c2456f8add15b62b645058b5713f2438c5e58c0d179617345ab8c030d960dcc6288c4f19762cbc63b8b8120c217547098e63181e2fbc48f8fcb1ea930368058c0d1796173430f8a0b16ae39bc6bf8c0f073210043c889371eaa333c0588b2f20c231dc1c48e9b17023dfc53791531cde35fc6c08e711b5e36dc33f8cfe981b45647098b4117022fbc63a8c77165e31446e18cf51e3a31c487f8e4317662ec45768f2115d2272471e8f891ba230348859174a317356c5c38fed2316391c7098e6311d61f046078bef123e426468a8f550602256471590611e46020a8bac6f7142545662ea87371af644ea667cc51199e3eb454a8a911c5541866bd8b531bf62ff48304ee18cb20f446588cb50b462d5c5b089f921fa39bc6bf91391dc219641e88cb1196a168c5ab90fd1cde35fc6c08e7121c645645d48bcb2302288c6898ca11f4a439c502917514562f2c5d48acf1962462454f8aa70b9a300c3658c5113d635bc6aa84f51d822c0c7455175995e45d45158acf16ae2a9c8098e8d06d237445d2892d229a3e3c35c8d6f1aaa13d48ad5013954e29cc5388a2b159e2d5c3bf901309ca096427a8d0f230a37445d28f8f22622c2a8bad01d030235bc0048365082617347918cef1e523eb45488daf1df645d43788e8d17fa0da455c8dd0a2eb29cc5388db70932136467051598cb20f446588cb50b4643f47378d7f22b22cac1e88cb1196a168c6898fbb197239bc5c58d7f22ea2872770cd5b17222e1c7708ab715762cdc6898ca11fce33248738a051abd3b865958a2314e2344c6508fa521ce16bc502918b1c26398c48f918d1bf6391c47584f90e6a1ec484c87c102860c0425987d91dc23b8c7a68b53148e3b7c5098f8314ba3d9c80089e30c2e3baa8c6c68f0dd23b847828f9f142541b6378898920d9462e47785d51e0a35ec8364ff3899e34f46838aaa95732ae4093917f0a723fca809cb571ade404c35c9185229a37428c4cbcb030235bc00485cd19de300a8c3c5cd03022f2c6018c5113d635ba687caa715662b3c20087911ba22e9449691311f1a3e3c66f8ac517c6343a8c2c3691ba6460e78b8060a3032f2c5ab8d7f0cb20f445958ab715762b6456e8b39166e32546898ca11fce33248739149140a14f44da804f1daa173479c8bfd22aa31d463b8b2f18a2370c67a8fad18062a4480590ff22162ecc5d88e3d1ba136f6553877f1f2a3e2c7c68f8f09aa3c8c794877f154e2ad46de86d115922c045818ad51e422c2c12e89c30a3213942db517f980e200c86e4fa59f4a30ca8bec095214145ee0a88c84a2f307e42b18efa9957303c61e8ebd1cde35fc1e88f5519b220346e88539195545de20983b31df61264763517582a2321250ecd811ce236bc50e8db69dbf28146fd839f1da9404e55387911ba21dfc6598ba52101385e6768e64a0eb2e2c0a88c84943b29cc53884d9080633828accb571cde35fc1e88cb1156e2aec56d8add16722cdc64a8d13194232e46648fe71716439c8a48a050a7a1ba44da804f22963c0c76a8f3918ea31dc8ac8d611cc62f0c6578c0f123e2fbc5978f55199e3f2a89cd0e5165631ac59c4ad39e723fc25d6c23d154a3332597c9eb1add452650281210a7a391a8aeca0520c545be2498df4a1fb43f48b78a8922b92a0649b8a809ddf30f471a4b5593f224c45c38b5514323fc4731891f0f2224dc5098a1b0ded457e5c390271cc602744778f031eed454e37882231d1a450e6fd839f1c25300e5e58c02a2bb438c67b8c5f192a34e4619915d21ce2a948a1841314162d845aa8a4b143e36a48a985cd047a457c6bc8b8712623bbc11e85cd154a12e46a3800f18a231545e28c8b0752409c5f789e922913bbe8058eef126e3fc447785d50e6e3c145a98d99165e3dcc35e80bb1ece45ca777c931170e2a0464583b3047a17345d48aa50826282c4fc8b551432322c1978bc518aa1b2c1b98c511a6e3bbc77c800f21fe390c57b8d47175a1a545558ad3160230347608a4122721cdc37b8a131cc5454e67b8c5f192a34e4619915d21ce450c542841314162d5450f90e318622e2c8a98cf718be30c45c58c951a7230cc50e915d21ce282c8a18da9143e2cac5aa90e320ea368c45781491e063b947738ed511de34b45fe8e1703022a9420984b90b56397436089ef001e33548098bef15323b7c7205013989e3bc42098a851df6049c0f58ff29c2f402c8858b4d1c2e2fbc0fc90131c81385e0c08aa50826385c552841300120d946b48efb1cba304c60386951852167c4508de49c2f31345db8bb9060a14e472e86c113de3bec61e81091c6941d68718aa50826322c84380091ad20c1472e51539af224c48a28c8b07660cdc8a9900b1812442c50d89371fe223bc7818f0520e945ce08b8d8c9503)))) (q (q (q (ReplayFast.packedGroup 6 0x30340b38fb70ffa33bc8bd8e02981b40748478c831971369627b8f54a1072a9c3bf9082a0a332c45e68d3f153e2a9c7db908306562d1c1fb8c471aaa3a2a701ccb91f2717347b74d3f898e375469f8ddaa1072e848418f8c94df32d42d14ee18cb20f446588cb50b462d5c87e8e6f1afe44e48718ee1154a29bc50f8a0b1a262cac56c8adb15be2ce464a87a11f26380c4988d5b22d632e45c590510f422a945ab84b90b56351c4f781cb189e311c67d908717fa31d476a81491b45414680590f71ba241446d28e4113d23d541248c0ca0a31e845528c75210e00246b483051cb9380e32c90e321fa39bc6bf91391dc229bc50f8b2b1f260f4456f8ad91c06402c60a8a0b196232d45ab9051196232d42d18d1316722a948858b8b22d632e2885ca0b16ae384c47787371e06442c50d8da322d632e2828cd5b1fe223bc82887369877335467d8c7911b63fca8b3c5a31f76344c8b38cb8a02730cc66f8a1f1432344c5958ca115763322701c7a114162a945ab84b90b56351c36089ef189e380c67d8b0117fa2aac76a90f90e6e2fbc5a04f93981e1e8456d8ad9181929be8718ee1154a19641e88cb1196a168c5ab90fd1cde35fc89c8d8114de3e4c55283d1196232d42d18b57156e2aec59c8b371a263284664885f1ab645ac65c8b8b202635844778f0319093e4e5958fbb1a26325454287a11f260f446588cb50b46344c7dd8a23154a2fb45fd916b19722e2c7e58c150ce93e4e6ad8b871f261e841e88cb1196a168c6898ca11f762a947378d7f181e30ec1cc87911eaa37445ce8b871e220ea46d18d890fb230847ba4f118f42344c6508fbb192a2a9463a83051cba1b044f7914d203a0cbc8bc4b9d9972173411e8ccd1cb22edc36089ef187a453480e81f91df2109c7df8ec49877303c5c387a11f760f446588cb50b46344c5268a51154a2d5c7378d7f1b0232bc25c85ab22ce397465c89ef001e335465587b7187638845fe860b054e305c6e88f7902a205247e38ed119362e747344f939f262e1c3d08fbb07a232c465a85a31a262a945ab8d7f097216ac8b38e5d19721b044f7800f19aa3c443d08aa5097239740078cd513de30f43608ef30b563eec64a8a4d14a23e3c63a8da302923b445a784db1ba230ec5fe8dd89e233d547888da313d23c0c4778e409e2330f46278ef31f7632546bf8d8118ea0cdc7888ef1170e2e445428a4d14a22d5c5b089fd22da054445781491e063d147e38df31da223bc7538dd91c822e745fe8bef1936447c5808ad5112d45b65c38c849e232d3c6e84f93995e3e4c5c387a11a2632847dd8c95154a2d5c1e881491e06362476888ef0fb2374c72083051ba22fbc72e853913de453480e917718ea0ea46108f749f27321465c85cd047a333472c8bc517a61b044f7800f18ea3bc46278c51075231e460b8f9316ae0da46e9860300c23d1c788916c9f2737441828f93044603547208bef13d23be47aa8bff12b2381c56a8bfd0a7233ea7c9cc171ce236bc6278fa11f8e36dc29c8cff16a22aac64d826f0d7a2e5c68d80ff14ca3e4a537d0e31dc22a9432c83d1196232d42d18b5721fa39bc6bf913914de356c5c3915b199e2e1c5ab8ab715762ce459b8c951a2632846648dbf10ea0c048a38f4518ea32145d64ccf96563eec6898c950f42333c6898ca10f423eec5118aa51afe0f4460783990f223d546e89169170e2d5c4fc914522be284c71588bca2d332e411e9169047a1e845528ba5125a3f328b4d1692039333e7f88ccf11de32e4782823d1f3e31d45e28c5518a2003c1828d46a2b719641e88cb1196a43f47378d7f227229bc6ad8b871dc2168c5ab90e3195e456c55b8abb15b22b6c56e8adf166e344c6508cbb204a33228adcb2b1f76344c64a91671972456c2d587a1154a45148af8c7517de247c19b8f1f1ea9456e7f88e2b11dd3e4e7ba8f151f252d4658080670da145de3d08aa5060a39744f78c4f0d823bc4542832f22ee3bec581812716a13e3e3d083371eaf16ac552888b1e3d33fe2788a7314e233fc5828f569f973f2c24f50138f422b6c56c8c0f181b2a941828c0b20fe3972863d0c71ac1337e8ba8b2b1446344c6508fa4a2eb2adc6518fe6975b32e45e28bac9c573c0c64251678f42459a537d0e31dc22a9432c83d1196232d42d190fd1cde29bc7dd8d131c5612e41e88cb1196a168c6898fbb154a2d5c3d085ab1a8e003c628918b19722e2c8ba8d7f07a232c465a85a31a263eec25c87a1154a16ac6a3800f18a2462c65c90751716072c6238cd513de1b0464a8b57181e337c5e18c751b463c0c4778e6317de247c87c8f551d8a1edc6064cdf94e629c46588c4d153e45346aa8dd1057619fc26c8cdea2eb384c4778f03190938ae6578e2b0f4232846bf83d107321e447aa8dd122ea2a948a689ef060a39728bad01d03024182715cccf19722f2c11e8ccc94df438c7708aa50cb20f446588cb50b4643f47378d7f16562adc55d8b39166e344c6508cc914de0f446588cb50b46344c59c8adf15ba2b6c56c8aa516ae39bc6bf8c0f19760e643c88f551ba238ac8a58cb9179608f46664a6f94de2d5c5c58d6111de3c0c6424a6f99722f2c11e8ccc999f2d5c5c58e1311de3f2e7818c84a0c32a9418291790d823972606c60b1c45462e2e68c0295db45545a08c7517de0b347214e2b9672) (ReplayFast.packedGroup 6 0x39bc6bf865907a232c47e58cb50b46404c8738ee121c645ec73788cf0b9a315c67787fd18a227ac644844b06e6312c3658c4f140a2b7c56d865907a232c46b784790f1e30345028adf15b239bc32c83d11962443c6e88b5d22523b546578bfd116233ea606c9b5181a316c68a90df195e1f3c7f9517b959e3f2c59c8c9514562c245838adf15b643f47378d7f1dc2438c32c83d1196232d42d190131a26439c65c8a0522f634bc37881511b4631d463b866f066e3fd4843905102ce2a54547800913d6402c6e78dc321be42dc8958e431a2a40fc5d78bb30f5233fc6cf814f1e5e1a745808f2d1ec145ee7e590fd0cb20f446588cb50b463b84871917b1cde35fc6c08a2b19f228144fe89fb1ce219641e88daf197e36947378d7f1b02281456f8add15b219641e88c0102ce3fd45bf8da31e2222bc0a490dd20aa0cb43e78d0b1a122d7482b8c9aa0ab28145b089fd13f628ac6c08a351bda28943d88a4b16b21c3c6c68ed514ba1f3c6848c9a9b4b402c8c28c0d21be345467f8da3029244a46e88da5140a2b7c56d8ad916b23b545fe820719f641546054da59dae31bc4d08d1aa20f356c8b490e7140a344c59c8c95145619641e891071972233c2e68c570d963224677844b0ffa369480590630dd226d478291292206374463a8ba30cde2cc2831ce4720c623ac2598c211ef538ae784898f1bad457e32c83d1180e1a5425c8d1520161b842148dd6a2d311bc1fd8fee975b1bc4502915d1bf633246038b3719f62d645fe8e8c999f17cc62d4c0997462fc41038cf29b4b22c43e78ff29e5b01ec7964cff84ba2ce464a8adf15b631d47fa9087152a00246e78e66981b19641e8917ea0af071c76a50dd980e13ac86e4ff59672325463a8c77210e449c4f58bb11b8644aa8bdca0513fa27ec5158adf15b62b64737865907a232c48bd8a051456461472390630e6a05242ad8f84a2f732bc458917b16fe368c7fa8f11115e45747238a2517d61f045ac8d151daa04745fe9056a2f72ce464a8c750cde1f3c82851858dd23c0c61bc50b0ab63e1277fcadf15b62fac3e08d15023a3bfc0c28e669e231ba47818c849cd31c3c7f74ee1951219641e88cb11dc23f2c65a8ab7157639a2885cf5912623192753cb031d81374e3c88dd29c07384c48f8e629cd3168c6518fdaa0a32f3463a8c77210e459e4f58b471b8638c45d8912aa0c728144fe89fb20c644ec76b4ff5829226d47fa4fcba1fa39bc6bf865907a232c465a85a320263b8489c90e316560f446588cb50b46344c6508fc11f7632545118a1f1cde35fc7e583d1196232d42d18d1319423f04737916720a228141e88cb1196a168c6898ca11f823eec6078e691ab6380c75383d11962344c6508fc1181e380c5028fbb192a233c5488cb9221637445d18f111f8e30dc7188bc718ea0ea46d18d890fb230847ba5051a0a232c465a85a31a2632847e08a051f1e081c6e85051940a0f446588cb50b4639a46ad9051140a344c6508fbb192a0f444678a9119722e148858f111ba23f1c5d18c371c622f1c63a83a91b4636243ec8c211ee941468288fbb192a344c5bc8b6f170a2df48c28cb918ea37442e68f6f0cde2e8c78c505187a232c465a85a3140a39a46ad8d1319423a9c7dd516787a232c465a85a31a2632847e08e6f195e459c0b38fbb192a0f446588cb50b46344c60790511ab645ec1e88cb1196a168c6898fbb192a30345e88bc7197231d41d48da31b121f646108f74981b303c6508c0d1afe36047388daf181e059c1e88db71162420c80e8413098e34ac3fe817b11be330475e8c3d21f22d3c7978dd10c1634747118cff0f6e36928b3d1671a2632847e081670f9e41428b3cd5b0f9e32c465a85a31a263eec64a8e0322ce2f445e38cb918ea0ea46d18d890fb230847ba516782ce32847dd8d7f1b0239c460688b12106407420984c7211e34ac65c87fd02f6237c6608ebd187a43e45a78dd116ba29345288daf1e5e36dc68e8c8519fe05245cc8ed11c1d3f2e8738aa50e161e847e583d1196232d43d0870b154a35fc8b384b91a8e003c5a387cf22b53f2e72c90f1195e1b040078cb91a6e2d1c628915b181e3f2c5528e590396311c4f78fbb192a32c48a08dd518ee2a7c6d1914d029237447688dd29f97356c8768fcb181200dc6678c75178e19bc5988bb1174244ac197901c98133eec64a8c09228a3b4463a8dd3178e19bc6e88ba31661333e8a286cf1b0f0ea46d18d871ee9456e3858fbb192a168c6c08e7107a232c46ca8a9f1f6e376c5e68bd5178e2fbc4c98d5b18ea3d546d783a91b4623f40a888af22b63b743a58b2ca2b733fc6db4f8f96ba461278cccef0ffa38ba753cea7140a0f44658910b1e2237447e38ba3186e387c29c8ddb1772264c2638a9f154e3e3478c8cf51f1d3a9e65c916d97a217347b7908f19de2a7c3fe8fb69f1f33647194c3782f632a461e914d096a40745298a4f1afe36041e885391f7e326c31e8f79115e3c0c6c48ee70dd21f648bf8e2d1842049c2b18f751a2a3d544758c369e2305446424b9d873e3a32734cd1319423eec5268a5120a2233c5488cb91cd22f345d18e3102f60cac8a68c471baa4072734cdd106d22d748858b5316e2180c734510ba25205246424e039f763254689917b970a2df465c8c75211e19bc54f8ba1200530366508fbb02a2)) (q (ReplayFast.packedGroup 6 0x1ba4781804f0b4628346a58da31ab631d465d851f18463212702ccb9119e17346044f1f9b4a28d46ad81871e3d46067378d7f16562adc59b85a31a2632846648fdb1cde35fc2d1901321ce2cac6898b39141a44e46af91491ab61ba47819119230232e27c7cf8f1ba13b3628f8a53149a28347668cd711a1430628f8263174235fc6c08a0d1ce2430464d8daf0a16156c6db8f8519c205247818be51d9a44a402388d11ba23814553806707ee303c8cbce3b091e38d276fc167149a29445068cb11dbe37440058b5d16a6180c6ec8c0f22d9330e5e3866f1e4d43be738871511a229a45358c071936330c8775195941a3b540a48c82a327283486d8d15023a059c5d08aa721ba46446e8889b054e24b47118e3b0895464678e81491905463e7378d7f0cb20f446588cb50b4632bc6898fbb21fa44e44da8a1d19723c746588caf1cde374476fc167113645b250ec6e91e06059c2d18fbb192a368c63a90011906356a800cba1224d37865ab8e6f0cb20f446588cb50b46344c7e38fa11f7629cc5388a23145643f45068de1200219641e88d7f196232d489c8d811ce228742d78edf1ab5287632c83d121fa28345ab8d7f196232d44fc91391b0239c46fd8187143a3b5425987370dee3b7c6ad8b871f05400665782630a3e3d0c4cd8cd71f553d9e00e8de29f07440c8b24edf89b233846db8dae9dc7368c8b24a1d9afe36047388bfd00160e046e88c9b174a0f1c0758be91c6a36bc08c8d1b11aa2c2a6f0cb57141a39bc6bf8d811ce232c437489b51e063c7476a8dd117fa147c1c08ba5195e326c5f491191b5e32e46db801d19c201dc57f8de10c0e04647f94ab98f9e38b2898c7cf1c59343e6c08e711b5e061c78fc9a11a35308e5b78f42997719bc5e68e6f1ba22e8c6588caf02ce226c717817b065630f47988e33176631dc89551199716321267fca8719fe446467b8da921ce43f465d8cd721f932ee7418d7921ca2cac6a2911117a2233c2e68f6f19de1ff45ee900b1976147c50686e9136a3c1476a8b6f1e5a308a65dcda51a82317c64a50639912415e2258e211a0e342600e8e849aaf33bc6ab8c71003a3cba685cd6f1e4300244f58cef1aae31c400e8f209c7b1a3c3748f051b923492860c51f141a29ac8604a3d947a29f25eecbdd1b4a350462f8c9497bb26d478e8d3516993c76506800b16ba3b526a2cd4b1a82317c64a4f2782ce447c46f8b30a1b7043c86d4e839fa22f345d08bd71d0643945958a0d1e4e3fec805851f1a8a361c6a08c5f19293c9e7e88bcd174243945958a0d20aa322c3378337224e0964843816700121ae44f58d1920163c9c75e8c3d168e370c78e82631c6244ac7218dfb176626d47449129169a04d40ba80771f1233645708bdc9d0744445d488cf0b9a3ea47b786cb19de2d947418b0d1d0d351637489b51e063b545b78c849ff73f445e68ba121ca28344fe89fb1802059c8938c8b16fe23f46d188af1e063b7451286e90f3e28cc51a8e15180e043c5b38ffb1d1e2ff40058b4d1b5634d46a28e2297bb2f7471e505593fa27ec6d188af1e062894374915c9d4f1b2c75390b69e231f3c8414da588de4572796c87508de3dca6a5cb8510ea11bc7b98d4b22b933fe67b911aa23333dc88c8d8f21ce33fc64a8cf718bd33fe67b90e516ae43f45068d41229214f46af89b5009e35e476a8f390a3e45548058c8b1b1644442678fa8975f147c5a950b798a23a2a7f9ce351c7a16ec66c4c0d99ee317a752cdfb1c8e0d8439a8ea51b123dda6c5d1490dd23c0c5c58c849b1f33dc88d4b1f898e01442098bd121e2173462a8ac706e6327c77d8b1f0b6d2eee3788a0f177545be7c48e429c8b1bc45ac8a0f0c3e3a345ddce97105e37ea832cba1224e368c6454d879412098c51a4c7b94da3a82871cbc721c53fae5e68d54a20f391c51e8f729f97006481b50e38cde2cc256bc9ef187a1b047798e3d15ae38d2770cbcb18e143f654490fd1cde35fc770913921c619641e88cb11f962adc55d8b39192a32d42d190131a2632848838b7917a22f345e38cb91ab631d41d48feb21ce31ec0a88da298f71c2c3d08c7b14562c245838e6f1afe36047388d2f1b5e346c6d18d87212222ba86ccdfd1bae291486c4c5998ee31628bdcb7f22f531663e78cb318b2302a850cc07029613ac66590a11a29424e5398a712125457e0a88c869fd745a47f5517b91fa35f2713ca991c4d441e7e590fd1cde35fc32c83d1196232d42d18d1316723254770913921c6441c552917b02a2457c3858d13167233348328ff4a2bf356c8af87a10e162a946d18fe918ea2fcc3378e590d8227bc0078d371df22d1c5988bbd17762ec48958e4509ea2bdc7608b011e41457e8788cb8a2f735fc2d18d13227245ec6bf8d81160e2c24697870b0f4231ec7388daf1a3633e465f8aa51a262ce45158adf15b62b6432c83d12282333472c8ff50f1e32e436089ef1b46312c6278f130b6230848af856718b629245808d1519361b848b7517b9ab61c2c3d08aa5167245ec5c88d7f1b022c1c5848d2f18f639c46d78d1b19f232fc55289fd13f628ac56f8ad9170a0c146a389ef189e33ec2b38bfd14922c0464d84931b1e3de445790911b1545ee8788cb8a20f3f2c87e8e6f1afe2adc55d865907a232c465a85a32026344c6508ee12272438c873910721fa) (ReplayFast.packedGroup 6 0x344c6508cc91fb62d5c8d18e110cb20f4465890fd1cde35fc5958b39196a168c68991a315b62b648d58b5717163b347028caf1ac2034460791a4a35732e45e591a718a23152708cd5b170e217c6df83010fb22ebc79c8caf1c2246a6068907f9c5a41fc59651a796ae35fc6c08e711b5e283432c83d1001e2cb460380d1043e1d84610900b1a2a346c28f86e11c563a3a8d2cb2d20fe302a8d1c23d0b5632e47668caea3431e845518e6f1f9a2edc5d28ccd1ba2464465c4ecd8a3e2d5c5068b8b1daa3b328cfcfab1e2e1b528cec7a11546421463a8da302923c746e88ba500ee3f328cdccb917a231528cccd471a13003c6218c5118f2066c6844baf96ae28345d74d4b9b5e305c2a28d1b14d242444d58df4a16f2fbc41990b69c0b2e2c4778f03190942de7aa87b71df1384660784db1c2220cc7aa4ced99fe33b485b4f1f88523de478985b11ac533b667b8fd11b52439459590fd15461c2c3d08e5921e233b488850658a3e2a8c3858a0d0f42450472c8bf9001e2d1c832916b222141965e68ba116622fbc8718c8b20ca22bc0a48edd1daa23f45bf8b671c2932ee3858bcd01a22cb40078b470f9e3eda77fcaa321e140265d090c10efe4022676cba10d8227bc0078f95168e438c6458da302923c745a680771df9342e5e58d0aa1931e846a34e51954645aa85bce4d216e33dc87e8cff1ca23f4455190c91fa22d5c8728a0d213a402c28f8ed502924462864d16b222139466bc885f2022317c64a4b2d8f42396a519c18b178a454284ed09d0b5630045c58aa316ae03bc51b8a33210a322c6d188fd115e05247818edd1e3a23bc1e18b2d1ac210ec0d18e50a16f2d5c67b90e521fa283467f8fd115463e64805851f1daa12cc6878d79216e2d5c506851f1daa052488c50b7a2d644427ccccf71fa22d5c6d490e5165643f450689fd13f63e64551916b229644427cccd7917222e1c6878143060212cc3ec8f4516a63c7479c8bfd169a384c607911922223e648aa8a249f332e945b089fd19163e645e2818b1db245445bd86cb216e30f403b8e349a1f36fc6358d409fdb0c047a28c84a29742742d58aa316ae452c8428c8aa13b350462f8c94a10b1e84842908699ff33fc50f909d1cde35fc5958b071a5e39bc6bf865907a232c465a85a32026439c8c98a1f1cde35fc6da8e711b5e19641e88cb1196a168c6898ca122722d6487e8a0f144e3fb4131851f1daa3d0c4da899b0956437c6fd8d4d22d228c42688d5b14d2268468d4fed943e39bc6bf8b2b143219641e88cb1196a168c6898ca115be2b7456d8ad9227235045ac90fd141e289c65781671fda45a46ad8bcd1a1e1f3c86489b521b637b468a8beb023a26f47338ced1c593fb632c83d1196232bc0b38a1f1cde35fc5958adf15ba2b6c56c8cb50b46344c64a8b5921fa283c7f6865907a232c465781671cde35fc89c8a1f1656168c5078eff0cb20f4450f8e6f1afe2cac56e8ad9141e343c6fd86e9136a3c0c78e8da3197631d277fcd5b170a451463a866f066e38f46fd8e47180e3bfa7f6ccb90b9a2f4462b8d5706e6220c6258fed136a436c6fd8e471a2a301c5f58d9ea13b44d467f50c99e3a3fb46e890c9091d367e08e8e669fdb3c7476a8dd117fa226c6534e3d96b2283c50f89b51c7a17ac6cc51939afe19641e88cb1196a168c80990e71a2632845ac90fd141e289c50f8fdb0c3e464c87e8a191afe19641e88cb1196a168c80990e71a2632845138fdb0c3e287c5958d411bc232e42e68adf15ba2b6c56c9139192a2d644fc8a0f099e3fb42e6865907a232c465a85a31a2632847ed90fd1796463c8c58d5718ee11e43c7837311062e046258d9f136a013c78e8ed51e7237445fe909d1c25367e86d8d9f1a293fb66ad8b871fda37ec7238c0711d63bfc5f79026a327402c834c51f20d23b7e7a1804e9b3f04746cf4ecd82923212860c1670f9e376a8c7cbcb1806314459750b396b2283c8598dfb136a3b543c38d989bc32d645b08a0f1496187c5c58de1171627e437491711e06368a6f0ce470e6a1ec47bb8ea59d4a460676a8148a1672d6450781d713ca42ca67fccff1cde35fc32c83d1196232d42d1901321ce460432c83d119622a7c5118e6f196a168c6898ca1199237846c88ba11f7632547e38a7314e2294c52690fd141a463c131851f218232e476687f1136a37b466b8fab11d61cd4801899b17de19bc7a18c7516ce2dbc70a518f944639bc6bf865907a232c465a85a31a2632846648a9f1bc236447dd913921fa32bc8c78edf07a232c46578167174239bc6bf8d811f7632547e38fa114e629c45298a4d0b46283486d8d15023a464c08e816717423eec64a8d7f07a22f34893825d18ea23f46d188af02923b7478e8dd11a6a1ff41958c471ade2fe41cb8e1b17de264c59681a31ea9464e6ad91931e3e2e847378d7f1b0239c45fe83811fc6326c44d8be91b5e36dc67080771c6a220c66089bd1c453c7e8c88dd1113643bc1df8f031b463ffc63a8bf319853b7e76f8cb8a30333fc7378d7f0cb20f446588cb50b4643f45958ab7166e344c6508cc9230239bc6bf8b2b160e34bc7378d7f1b0239c46d7865907a232c465a85a32026439c87e8a0d22723c7c7378d7f0cb20f446588cb50b46404c8738b2b1a262ce464a8add15b243f489c89b51e3a374470289b51e3a))) (q (q (ReplayFast.packedGroup 6 0x3252676ce83227219641e88cb116ee464c676865907a232c4741913919ee43f45bb8ab7196a168c6898ca11fb641646578b39192a2b7456c9193141a262466b8bf3197244b47768cbaa25b19641e88cb1196a168c6898b3916ee43f45068e83227233dc8c98ab715b22b7464a8ca11fb641646578cd717e632e42d58989225a3a0c32c83d1196232d42d18d1316722ddc87e8a0d227233dc8c98ab715b22b7464a8ca11fb641646578cd717e632e42e687a10b56462c5e586cb06e630f4832512d9ab62e1c7cf8c7514663144007912c99db2cac7dd8a9f1f4641d632c83d1196233dc87e9059195e2a8c65a85a31a2641d46768cb89ddb16ac8c58c51001e0344596512d81a22cb2827ca69209d45be2b88be31c65419677b8d3716ae088c1e88e8d1fca2ff46539065181e16ec2b88b81168231d463b8bef21f245ba5f9c7a10b562d5c2d18d13194226240a8822307a22e2c6d190bd1d1a3f9463a8bf317fa419465d87a10b5631dc843908500121ae45638d69187a2cb46538457181e44b45f78e409977356c4988dbf1fdd41967318e131c062fbc6078f55194e1edc61e8e72a32744e467b8e6f0cb20f446588cb50b46404c37890e72326419489c8cf71cde19641e88cb1196a43f450686f1156e2cac7dd8fa320b240c46578dd121b634542d189890de232ec08e8b571d1a2ff468990911972133c2e6918b06e63224776911f08963ea46a885bb137a388a65dcd5b0b5e41ac84c5065966e344c6508fdb22923322848c15122313a0e7418d7f1cde4244726913519ee3f448728b7721fa41946bc8cbb1dfe444265dc151190529f643a8a7ca0cb419465d900a9d0735fc73791351b1e439c67b8fd1212239345d090e521fa28345bb866302a21bc47418d7921da402c1318ded20562d9c5b78c83222228f439a900317de19bc70a8c8aa1db26240a886f1174243b45068fe91b46436c5f98c8b198630a2876d111200619bc645910308de31ac6a04f9984c637ea728cb6f1ee533fe0b3911f06e6444a6f8c10f1be13a0e6bf8e6f1b522a1c66b8e82a12335fc7378d8f19ee2ddc84890e7131233fc89a8cf721ca43f45bb905920163f447289111213a3e6267fcd791b7e350462f8c9499db16ac3d08e59001e072c62885cd22c631e2848cd7f1cde33dc37891491a82317c64a4e99943e366474c84b321223df25bbcb7719da19641e88cb1196a43f467f9135143e39bc6bf8b2b1b6a39c46d78b071a5e2b6c56c8a191a82325462f85a31a261c2c506865907a246a480590ed0a3e335c689870b16b228345e68ff5228a32e42e68c55181231446e8800f0ea62cb4603821f0ec2308468a91ab1a3543b66ad90ed0a3e335c50f8db51ce236bc3858a0d180e087c3b08d151a363c7c65c8bd118aa33bc3fe910f1ba21d4c6e691ab21220c62876cb2d001e310c62884b521da38b41038dd121ee466a8a2ca0d0a3e46025bbcced0cb20f446588cb50b46289c50c8d4119fe2ddc89a8d1319423f6c32c83d1196243f450f8db5165632d42d18d13234639c46d78db7160e34bc56d8ad922722d6450c8a4b141a2d844fe91450cb20f446588d13234639bc64a91a719ae28346588ecd195e034459681cb1886311c25a9087181631d41e38fe32301469e65c85cd1f5a31448d351459ab624c48a28f9d1972050c18085cd1e962ebc65780d11a963b8a5bbcced1afe39bc89a4ee3965a30e463c4f379b123ce479b89f917163b8a7d3c23d0b9a2f2c7d34f9d970e292c6e4905d220633842f58a7b1d3a3e745bb5145970e28345b089f91c0a3fb48a28e031cc6372484c8a1319c2045c2cc8a6d148d33b667f8ced1cde35fc32c83d1196232d47088d811ce243f479a8a7114e62a7c6d78db719c22e845518fbb192a168c689870b1cde28341e88cd70f4243c472c8fcd1972003c03b8b471ba23f8c8718b5d230231d279ace1119da39bc6bf865907a232c465a85a321fa33fc5958ab7166e344c6508cc91afe2cac6c08e711b5e36dc2d18d1316722c1c56d8ad90e1644e4506865907a2335c3d08f351afe2cac6c08e711b5e344c5838d2f16722b6c56c870b0cb20f445e68ff521aa1c2c3e780d12349435680590d50a3e1e7c5e68bfb19ae30546bf8d811ce236bc6db8d2f0e162fc45068bed180e087c3b08d151a36029c3708a69235a32e42e68c55181233bc6e887fd1842171c8d58e2b1bfe376c221849f0c462fbc67087f50e0a37ba86acb2d001e314462a8cb9134246b468d4f359ab621d48d4900b1e6a35fc6c08e711b5e36dc697870b180e087c3b08d151a363c7c65c8bd118aa33bc3fe910f1ba2435440991aea1ab2d74370851f141a38ac7474f35965a1b0400781cb1886312c6288f35096a43b471682f50642081c6108ce71eaa37447ba8ccf02860c0468a8ee71e9207bc11990d5217233828d8cfbf18c7318c71651af83c2338278fcb851e3d46a638587cf235146b65bf8f1e999f2b7c56d8ccea33b2f7c7af51ab94d21b841ff8fc91bfd46068c08da29c2333b47378d7f0cb20f446588cb50b4644e487e8cff1c2233b47378d7f0cb20f446588cb50b4644e46c08e7119fe43f45388a731f762a7c7d18d131b5e36dc67082b123562a8c64a8d131cde32c48b58cb9233a3b342d58caea357356c8d191a09c232cac55b8ad915b62c1c59c8b371a5e) (ReplayFast.packedGroup 6 0x35a40688b2c9b6f32bc28f8db716be2dbc5ae90031ba232e48338fab180e2cb40078207168e36526dbc51f14e629c47378d7f1b0239c4506902b1e2e3e8436a8daf1b2636dc68d88d519c144960c08d21179a44927d8c70b098e104c2e68bd11aca423c1b98fb10f2e3be27e4cd9b1f76325462f8fb91ea239bc6bf8d811ce236bc00e8341195e346c6c98fc91f85461e1e88cb10b46344c7dd91a316ae335c8c3919517fa3f8c06883c7165a1b044f7800f1de630f466a8e230f6e3364653885b2029461e7028b8b07a232c42d18d131f76468c5ab8413192a287c7378d7f1452356c0c08c1501a22cb436081cb22f2311c7aa90871c0631d433a8da323073d140944b5b9d062d6c6d54d3f97ca3d7a866cdd513d62d1c5e684c7141a059c8668d3f166237446078b5f0016460a5adc65907a232c465a85a3157639bc6bf8b2b1a26328450f8fbb227228a487e8b5b21fa335c32c83d1196232d42d18abb1cde35fc5958d1319423eec50f8a0d1452461c66b8cb12352335c6898ca1143e29345288e6f141a28a48af8a7314e239bc6bf8d811ce242446d78db709b233828afd0f502ce34fc8668c60a35332bc131851f1f560efc7818c36a30f32e469d90f516ae461c8cf4b5b9ab62d6c66b8a1f145232c45c28f3721ea3bb42638e6f2322374466b8d7f1b02059c44d91a91406457c6008a53149a28347d08fc721de321c6c4899a96b732e45ad8a7314e239bc6bf8d811ce228344fc8b57170e16bc8368fa11b5e36dc670918d1bf6061c46a8d1a96b743d47cfc413098e1734467911306e63be45ff8cd714a6293c7378a0d1962379c68a811d195e098c28f8fab13363d0c5af90029bcf043c3e090db1bce3b9c347518d970e013c79c8e03231a398a776ccaf04c6147c7d59067877e3c0c64251a9a322374444d8167141a46545fe91a921b6345408e8ddb0ffa26f483351a98dd23c0c6434f3797222d5c2d78fff1e6e013a8cfccaf04c6147c8cf4c61981e37447f18b5d2307460c6ec4f8393f236448088b871f052a7e5ac8a0d0a3e3a3c7818c36969703448608b4b165936ae6d590fd1d0633dc54f8c5f192a34e489c8c6119ee439451490fd235233cc6c8870b1baa350c69f80091ad221dc59651a99af2422c6c884c70e1646a480580d1165a003c5a390c098c330c42e6823d1f4e35e46308b591afe28344fc8a29170e24c4776823d0b9a12140688b2d0d82003c6218c51096a315463c8a33176e2ee46458f9f09662d6c6cc8b4d18222b5c1e3847d1c5a2b0c77c4eed9f06338a630cd91211e3184628800f0b8e2cb27c1cbaf0b3217541808f829f4f06047d351a9970a2d64506851f1daa0524642508b970a2d6450689311fda3cdc8458f731d3a02742f590bd1a4a22ba679c18116b2121489c8d7f21ca283467991a91afe2d645c58a0d01a2338c28f8ed5029232128d4cb2d0d8227bc0e58ef3187a311c8438d6f19162edc5dc91452302402c5fe800b169a0f1c8bc8cd91c6d33ce2d58ecd19c52a7e7418cf7156243cc62f8c94a00331ac69c4f1996ae3a326d5ce8321d233dc89c90e521fa28346d58a4b16b2317c6f084c71c4e35e41fd8e3d21b63e64614900b1ffe3a946184dab9d0633dc55890f318be3252752c5cd19fd3ffe5068e470f621cd45b08b851d4a3ffa71ecb59141a26d471e8f1d1daa2de45c28b4d0a3e30c45d1900b1b56233c2e68f1922a1389e2638c5f16b244e46bf90fd141a2f3469d8dd5030230c44f58b471b8646240a489b51b46436c6458c29066e44ac5d88f271c4e338a8c4ca0d1e3a3b545a6851f174636ac7184de199ee317c64a8d3916b2292c87290fd141a2d845588ced1b2237846189069201646246bc8b871c7a391c47587b121320c042598a4716a603cc6cc5069941a41a2713ca0d0a3e3a3c7818c3699db34e4879861f1b213e665068f9896ef047412e84eb1ccd466625c91989d0719641e88cb11d0644e467b8e6f16ee03546768e270e1640045e88a9f18aa1b2c6288cef1d72003c3fe8b2d221e034410f8dd11fc62f7c6578d150e162f442e68c550d9643c4565837319de1ff4628800f165a301c5f885c719e6376c5df89931eaa063c1198df9182e3d7c52c8d52953f335c87e4fcba07e2e247be8dc91f9544b64e488f31d8940066768e830cb20f446588cb50b46389c89c8cf721fa28345bb8151200233b4741865907a232c465a8e2716ee1e848968a9f16562b6456d91a8a00332bc8008a9f16562ce46898cb920562dbc64250018e1644e42d18151156e2cac7dd8d13192a32e46d18c752002320c6ad512d8e16168c0a88ab715462e845958e591f76003c6898c95168e32e48718da318e9328e59b8ca3199142ce8ae90b31fdd32ee2478ca91c5d389e32c83d1196232d42d18e832026439c89c8cf721fa28345bb845b0de2335c71390fd19ae19641e88cb1196a168c741901321ce33b489c8cf716ee059c65d8bd10b9a315c67787fd1a6a3f9265dccd71cde28340a886f10cb20f446588cbb141a0544378865907a22adc5d08b2b1f76344c64a8cb91b46436c63a912d1a2932ee54f8b2b167232546898cb91b46436c7f28c751a2a2e8c8964e27995e098c28f8d871f563a345958b59156e2cdc6898ca11991395e2698e57003a2bac0b3889f1c4e4302896cbc70cde0cdc7934bf398ea)) (q (ReplayFast.packedGroup 6 0x2c245958cb50b46288c50f8ca3232644e467b8e6f21fa41d47d1870b1546168c6898fbb07a21e847f68e591972003c0e58b47188e456c7f58d5b232241f283ac65907a232c487e8e83181a44e45848b2b19ee32d42d18d131f76468c5ab8e6f141a36047388daf14a6293466b90751f423f1c6cd8e831612303459591390cb20f446588cb50b46344c7dd87a121fa33dc8d18aa31cb2389c6588fbb0b46344c8d18e6f0806356c8d0919101d63742713ccb90b9a34226cdccaf0a3e3b347a18cb91336364c7d587151a36301c0f78a4914d6345464d83411b35464e87e8e83181a19641e88cb116122cac65a913919ee168c5118a1f1946337c87391931f46389c6898e6f141a3eec66b8a1d1972233c5e885cd222633bc3fe8e171d062c246068b2b1f7619641e88cb1196a168c68990fd227233dc50f8cdf1446328c87391931f46389c50e8cb90b9a444c67787fd17a2233c66b8e6f141a2934528916d1a6a318270bccaf04c6147c7d5899b1e862d748878dd0943b335c7378cb1170a3bb48c88dd1141a294c5278a1d1bce226c86d8d15112626f4418825d01d6385c7164e2797422c2459585a3227219641e88d5b179a344c7dd84e51ade00244f58cef168e389c66b8a0d1f7632546588c23179a39bc0b38d35224e37447f18c7516ba4602611ccaf04c6147c7d5899b1846419a713d1171971464e32c83d119623a0c5848c0d16562d5c5f88a1f196a168c66f90e71446344c89c8cf71cde43f45068d811ce236bc7dd8a53149e27fc8c98fa11c4e32e46358e83161230345958fbb0cb20f446588cb50b46344c87e91391c4e32e432c83d119623a0c5848c0d16562d5c89c8cf721fa283466b84e51a16467a635cd5b20d216bc657918d0b9a133c6f390db1bf6391c68a8c07030e2fac44988311a3639942a28185191231e2713ca2308063cdc6ad4de180a2121422b8e5b0d822c5c77d4c0d9afe39bc7418d8f181a37848738cf721fa28347138c6b1afe39bc38584c719ee20045e68feb13d62d1c6e18b311f4e2d7c5d88baf231244ac0a48da3191531ae6bc8b1f175e31ac5ac8f830e16131c5a54f8399c6147c76a81491905389e6bf8e6f1b1e30346f090e7090a33dc87290fd14522ac48008b571c4e35e462f8c951a7243cc7c1900b0b56422c5d785cd1a122a7a635cab118d643ca54fc0d11cb5389e6bf8e6f1b1e37848738cf721fa30347138a9f21fa3a0c6bf8c0d1cde363c6f090e71c4e200467b8d0b19e62eba54fcce3153e30d2713ce6f156243cc8708c94986b3e9c5d74de19afe39bc67b90e521fa28346068de1098e30d46bc8b911c4e2d641fd8c5f1c7a37c47ff8f9918522ebc752900a9c4f35fc7378c0d156243cc8708c94986b30346bf8e6f1bc233dc7138c349bc335fc7378c0d1562378487990e119293bfe57e814b0a8a31c464482eb162a37725d7cc5f186130d655890f321c23252800d0011b2130366bf8e6f226a33dc7e88d8f181a439c61a911122d635e47f68e4d170e439487e8baf19ee44d47e8916b1af229f42e6823d0f4243944fe89fb1dfe39345ab8f1d02861f6479c8a591b66217c5124db39d062c248138e0317de36cc3db8ef91cea0dcc573801d18f12ebe8058d7f1cde44d467b8fd122d635e45d783011a1d3fb655190f09e3b33dc89a8fd122d635e46df8c6b1a8130d66bf8e6f1b1e303487387a1226a33dc7e88aa321fa30d478e8d7f1cde363c60690e7186a44d467b8fd121fa2e2c7f68b571546452c8428ce3228a322a7f6cd791fda36fc6a08c5f19293c767268ba1213a39640078b4721c6322c7e88da302923c740758b4c986b39bc87e8a0d0e1616ac7268ce316ae2e2c28f8ed5029232126e2d08717863712728c65319013a4e5a390e29fa7110c7e9509d95461c2c7e6516b954645aa8a5d09d229530366bf8e6f19ee43f46068ce31d2635e453e8e5108de350462f8c949ca3147c5068f990dd226d47828e511da941a65ab85af20d13a4e6bf8c0d19c639bc741913519ee439487e8e9321fa35fc6068ce31cde33dc61a851f141a1ba44da8f031daa2dbc6424c359b0e350462f8c949d2744442e68e931c9a3fac61a91129d2727f44fd8b57175e41a429e8e92981b35fc7378e8319ee43f46068e4d02ce3c846bf8e6f226a33dc7e88c0d1c9a2e840b390e521fa35146bc8ffb224e41546454f21a2222f447908d571af21ff45ee4c0d99ee30348888d8b1d0643f45068d5f1af213946854d8b9a82317c64a4c0d981a32546c58d409e432f447908fea9933376c64c8e2c9b572efc5984de797fe04746f38d149d0743f466b8e830cb20f446588cb50b4636ac7378d7f20262d6c8738abb1656344c6508fbb143e44e451490f521fa335c741865907a232c465a85a31b5639bc6bf901316b6439c55d8b2b1a263eec5298a4d1b0239c45068b57234636dc32c83d1196243f46d58e83196a168c7378d7f20262aec5958d131f762d6c87391a32272461c65c85cd01a22cb400781cb18a2458c63c4db7995e147c766902f1e2e32e47d08fc70daa36bc6c98fab0e2a346c60381ef149229ac68a8fc9193543d687a84c70e1636dc3858cd70b46344c7dd8a4d14a239bc65890cd1ab63ec465c919119c23744501889b1b2a1ff46b48b2d180e3eac1df8f03190533863858cd7232a3f8c44d8d950ffa) (ReplayFast.packedGroup 6 0x2a9c55b8acf1a2632e45d48bcb231631444f58d6f1aaa13d47535191a3222e045378a4b226a187c6898e6f197235fc72a8bcb089633546448c029cab395430f8a4b170228145ab8b611802413437882231d2e391c6fd8e1301561ec441e8ea115062974773504d97fa35fc30f8a4b170228145ab8b611a4613c468f85b5209a292c5c08b5718021ba44da804f1d96366479c8e631c06384c78380d914aa3e02826d0dd1c8e1f043d88d1514aa324c00e8cbf19f241346948e1d11de1cdc7858d99150613646134e559d1a3b547478b5309e2347c4da873709763a6c2da90dd1c8e37ec70980ab0f821ec472a8d151e1629945338c9319ca182c00e8e1c94df29bc59b4ee79efe45767c08f4d071138767018e131eaa303c2ac8e1c98072cbc1cb8c02a323350464a8d13231e32e285bd0e70a7a28645a88cb11d06348c5ab8a05229232d437889b5009e13c468f8ed51e7216d45fe9155216e439c5ab853d2292013c79c9155196232d42d18d1314323a0c8c88e6f22ba35fc5028b57229226d476a8bfd0de2347c2da804f1e723b2c3478ee71dca33f4278853d180227ec6918ab71a5229547c08c931a5a32fc67c902f1ac22d045c78833147635647aa90a10d462f843db86831dd2030470e515da1e632548c78cb8a16f356c6bc91111fa2322c7378ba9156e2f5c55382651afe34a42678a330d960dcc644914d1ba2071c6498b01003a32fc7608f5d19f20cec5f090b71ab22e3c731518f98ea31dc132918ea1fb3d840584cdd85b2133c601819b19b9464667b91111916133c7d44b5199622d446589191196243f4737915d192a36bc7d09196a32336447268e6f196a40042d18d5b205a3b248739191159e364469c8c95196232d42d18e8314322cd455b8aa7140a39c40a88f031a3e1ba42da90dd0efe29546498bab1602182c3688dbd04f22edc68c8f0109ea35ba738cab71b4631d484386b909b2100c7634b5196a232c47388c3319ea30cc6588e831b1e34e465a8e6f195e32542d1902d1f8e464267ad197192a34e25a8cd911c9a32bc65a85a3205a3b248738a6f1cde3a0c50c8b35154e281461b815102923c0c68f91290dd216d46e88a35174a24b46038e3b04f229545a88c929f8f2d5c5c58a1918ca2a9c7e38151115e05247818d1f1dba23bc2da8d61181e1e446e88ba5125a3e347ca8cf50d723efc8438c9318ea18f435e851d11fa38548c08b69148a2d8a7e3cb8b190939c64fd90e713fa43145c58e711909465e62f8cb51ab529be53791909f4330cc5c58cb11d06348c5ab8cb50b463e840a88f0309e2347c8c888ef0b6a28646b08d13181e32847f38aa714aa324c3058cbf19f240bc6e88ba5125a2fa48cb4fa197163212817c2bb0cfe35628c8ccc91a2632826d7c9fb21ce43144fe8e71223138563cf8e149ce322bc78186e9229228928aecd391a8230cc873853d22ba1ba47819118a1fb33dc87e8e7122363504873915d0dd23c0c88c4e71a236350429e90e6a1fb317c64a4e8395123a0a8b0cfbb192a2f145e98c751f6a0ea48b0513985ea376a693c0511a4d2c7e5078b59205544c656d8ad9226144162788f651ab22c148824fa3893239f24ffcaa5060a3972735caa51cd5414e6e490531ef942265519088a0332df480c4cdf961a34ba651c7931a5d2cae5c48dc91efa00646924c0d941a2d641fd8c0ca20f11bc8834c0d97763a32741c65907a232c47418b09181a2cac65a85a31a2632846518a1f19be27fc8738fbb1f4632e458f8fc116ae08f489c8cf71cde43f45068d811ce236bc5298a4d232240bc7418b09181a2cac7dd865907a232c465a85a31a263e8c65c8a1f19be173465189ff21ce08f42428d0901a2396a817ccaf0a3e40bc7a18fa11f8e266c6c98fab0e2a346c60381ef149229ac68a8fc91935464666b90fc9f4743f47418b09181a2cac32c83d1196232d42d18d131942328c50f8cdf13fe439c7d18b85090a44e467b8e6f2322374469084851f762d5c8d18ecd195e126406883c7232a01445fe8e5b0d82003c77d8cd5227d34867e084c70e163484657851f20ce335c7d58051180e396c84f86c09a431c2c2638b4a9cbf2a9425c8e5e9f473034741865907a232c45848b2b143e32d42d18cdf13fe439c6518d131f7644e46ad8fa3181a3a0c32c83d119622c245958a1f196a168c66f89ff21ce44e46ad8ca31002344c6508cf71cde43f45068a4d14a234846068e830cb20f446588b091656287c65a85a319be27fc87391391ab6328c4008d13090a33dc7dd8c951446360487e91a31c0a3b346578cd71bc22e2c5ab8bef0766398c7208c75013e368c8c186749bc337846038e5b0d822c5c77d4de1941a378485381512231429e7388daf1f42346c53490a7077e3c0c88c4d219f82131c3858bcd1a4227ac5a38d95166243346078ba31f1e32ba7d1cfa7197127fe6518e8316123034595865907a232c465a85a31a26328489c8cf71cde43f45068fbb14a6288c52789ff1f46104c0288f9f08063a0a7cfcd5b1f3e288c6588f37170a3f0477684c71cde46446e880510826059c44d8ddb213e237a7cfccb91f3e3f045ab90690b5e46346578dfb1c8e436c6f38c0711d634548138961106239945f78dcf1cf53e8e66b90fca0eb0a246ee88170e7a3b128c9c7a10b9a342472c4ca3981a19641e88cb11d06))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5445848b0719f23f643fc903f1aea33ac6058b391d3632e411e8adb15b241fa74dcfb906ea344c80b85a3171232d46dc8cc508f62e6452f4ad197a22b4262cd059195d3f667ec8c0b18b233147ea8fb89fb332747418fd914aa16d4649830516022a9456f8ad90ace09e46218b3a98b3360464e8e83208a332c62c8fd914aa16d4649830516022a946d48adf15b232d42d18d131d2a32bc4c78e9b1b0230846d48c591fb23a0c64e85b514aa324c8228ccb060a3a54657872d1b0241146658c591fb229a465a85a31a2636a459c87a117be00c44c78c5319712f7e7dc88411bf93a6e2b387a104f232246218fdd1a8e1c2c74d4e958b563472629cc53195d3f6652a8d81193a3a0c8228ccb1fb200c460b8c590b6a324c5f08c0b1672308474a8d811fb24114665898f19d636e274ac5a31a2632e45e987a118e208f43658c8918a23ae40078ceb1d2a2f7c6038f5d1596351a675c0d115b62b6471685831ad216ac5964fd99b02411466589ab1f7221047ec8d81208a332c4d58fb9108233ac6c08c0718b23a0c64e85b519262f848228ccb18163ee46d48b39148a29245348db11ea2168c6628d131b06302c6628b5d1d0632742da8c9318b23ee42d58c8117fa3a326c1cdc106d2360c65c8bd31fba3abc85a4ceb984237d27eccc211bad3abe3658eb917bd31666c08c9d208a332c6058cf91f720dd44208151151a2ce464a8c971b522c245838adb15b22aec55b903f18b236045528b09160e32747418cf9207e41146658c0b1f7221042da8adf15b23abc5528fb91b522b7c56c8fd917fa0e0467584b918893abe649866b16020c14757827918862cea757c56714d23abc534866b1f7221042e983271be93abe6158c270d3e2e5475781d71bf931663358d751e0e29a45338db11ea2309c2d18cc51856344c5cc8d0d05d2174c6508cb9180e2ca470c8da11fb62f4423d8b891706370462c8d5a9a3f174c1e58df49e0f19ac7dc884116122c1c4d58d7f1bea3c2e61385d3185531162d587a1188a33ea59dce5d151e2cea74dcfb902a232745468b3915762adc6508cb91fb62e2c7bc4bc1a0b23f6a562c4931ef1302e52a8c0a96a31c2c72d4e3b82d24172605cd811816411471d8c07060a1d846658c211d2938ee56d8ad91c763a0c64e85b519262d445fe8be91ad21e847dc8add15b62b647168e5d0dd6284461e8e8d16be38ca71dc5831c593a564d58fb9108236a46eb8dff131e29a46e04bf794ce309a840c23d0b9a31e2597c70b16592d4656e8adb15b2329c61e86eb1c59464656f8ad9154a1f22605ce83193a16d456e8adb15b2034452a8c931242329c61e86eb181543966198c9d151a2aec55b90409f7336045848b071a5e33e27ecca65172e3f626dac6891bad413e43e904e987f2b7456c8c3f194d35fe34f8fd69a4730cc8cb8c951a7132fe6948cbd0b69319e6a08d39186627f47d38c66944328645108d3921e630cc8b58c6695c72a945518f511fa344d467b8fd09b0336045718e83197e348a5a4c9d51f5f1e8c6508faf184a2d226c0cd811afe39bc6da8fb921c9340e65e8a8d951a340c7414ab596022a9c55a8ebb189e1b4410185f115a94446888919116a232c46a08c95232e32c48738b2f1a8227ec4fe908117ee289c5538ab3156e2b3c6588cb50b4632545028b571d2a317c6898f4319ee32e47378caf17522f2c1b48dd1174a24b48a68e3b1f1a1ae45628d5517822c34744508193f627f46a08c95144e2a9c6588cb50b4628145ab8e9518be31d47a18cf71cde32bc1b48dd1174a24b48404b2fa28632c465a85a31a8232545028b5716c23a0c62f8d1318ea31dc67b8ca119722f0c1328b2f195e33246288dc3166e3eb48118a4b0c3e2a4460b8e43183a3a6c30f8a0513f22ff435e91712276391c6fd873509f2175c7554e9b9daa3a3c5a989b51d36391c6fd8a550f620ccc7b48f0aa2872e0465a85a31a8232545028b5716c2317c6898cf7194232bc6648b371496187c8ac8e13126e1e447018ed51d1e2d4c4da83891d36391c7bf87b115063c2a701cb571702187c8ac8e13126e380c7318a4b140a450c37489b5009e3c1c6cc4f6995063da28b8c6f122e213c468f8b8f14dd450e5028b57228542068409086a22346448738b5119623a0c5ab8a05229232d437889b5009e13c468f8ed51e722ff488890e716ae14f48a4804f1e72455450289b51daa2ff46588cb50b46344c3788d1f09e228647418e5516ae455476a8bfd0b6a3b2c6588e83156e34a45768c0317fa2e3c52a8a6e9807358460182590b9a2d5c7418e631ac2380c5f78ea719c635fc7aa8a5504b2348c7c082bb197e33e46ac82cd1b89300e6458cf7195e1af42008a6e95db2d5c8aa8ed517fa16d46588cb50b463a0c6918baf186233dc63a8c771cde32bc5e183371afe44a435e8dd119262e944968be9197e33e45768c0f1c6a123c68c8cb295db35845a08b8f106635647aa88d715da38d461e84309cab3f448798cf7192a32e46578c770d7a3a9c72a8a6ea223356c6bc9111195e1af45378b8f0802358272acb8f1ac129be2da8d2319262c0465f8cf91ab22f844e48de31fc13a9e5e58e831a4610046598cbf19f2002435c8d5919de44b47f05191a16e2d446588d41192a465c6588cb50b4635048738a0516ae2d846008e83232232c465a85a31a82) (ReplayFast.packedGroup 6 0x2c7c3f08db0a2eb28147dc88410de232745468b09160e2aec55b8c6f1a1a33246fd8c2b166e309c518907194ce41c26cbceaf167242f465c8d131b2e168a703d1751c0d365e6c08cf9208a22c44c18db1199629a47834eaf984a327459c90bd1972344c2d18eaf1b723a0c2da8a55192632d46528a0116fe365c64e8a8d15b62b6455d8ab716ae2d747ed8cc502ce248461f8a991931365e61290bd194a43947b290e7140a3ee47468bfd217a2ce465c8d130b4632d45008fb915be2b7456c85830dd63c8c61e8ca7198a3f5467d8db096ff2b6c56c8e2c9d5f30946c08c9d217a32948728f6521ce281459c8cb9208a3ee43788a8d15762adc6828e8d16b22cdc6648c6f1d5e332a682d0bd167232e468985a3196a280456f8add15b22ff428f83691b6233146828cfa9d5f28147dc89890de232745468abb156e3a345b78b59166e332488389a1202d42f66c08cf916122c1c85e8d811402327474190451f72054454685b51672325464b8abb156e3abc5fe8b6b19262f84642911916fe2e142858f85182e00c42ad8ccb063e2be480b8d171ab63d746508c751b7232a47ed866f02ce376a85ed0bd207d45d65158817201d2dae52d8a5d16d53abe6c08f65193a3a0c8228fb902a22a342da8a5519263abc5068a051416439c8ba8c372266320c2d18db91996345c6cb8db09d5f3abc7dc8b6f1d193abe7dc8151190932ee5ea8add15b22e8c65d916e9c0f2be47b14c7d95ba2b645af8b5d1c6633125f1cfb9193a16d45f18be1198a324c5ae81c71d1928066c08cf916122c1c500903f18fa381c5c58eaf0ab632745468abb156e360c2528db89b07168c6898ca105ea3f6a757cfb902a2142c7c24e079b02309463e8b6f16122c1c67c8a01207e2ce465c8ca51a26168c8728f6521ce281465a8fb91d1a381c1b484a51b71381e36e8cc498fb31f46128fb902a232146524c7d967231f47dc8151190931f665c8d1318fa168a5e0cbc11b7128066128f65193a2a3455d8ab71402344c2d18e07171a2e3c6528fdb21ca3e1c8734e07984a280468985a31c0e3ee40a88d749c0f329463e50bd971a3ee40a88c8498fb3d9487290e7181e3ee41118c9d151a2aec55b8f871fb62d5c6758e129f0f281465a8fb90f9e081c6dc9109198933ae7dc86f1193a2a3455d8ab70c3e45247f74e69940a3ee43788dfa9adb28147dc86f1193a2a3455d8ab7100e35b47348dfa9fb332d47dc8fd91f7232745468abb156e41647ea8fdb040e33127eccdb9078e40c46624a019f72054459c8cb9171a32127b2cd8119f23ee40a88b3916122c1c7b28a01207e3f646c0904519d6332c7c38c7d08ae08f4628800f165931f66c08c9d1d0641146758ccb1f9e42027eccd7519713e1e6c08c9d1d0641146758ccb1f9e08f47c38ad118a2003c3b08b2e9f9f16d41a08fce9f0f360464e8e83208a33ac66585b51f0e2be452a8c929f0f327474185b51f0e36048228ceb199631746c08c9d16122c1c67c8a01207e2adc5468f6519422aec7ed8b8f1fb2303c7dc837518fa2dec6108a5e98fb36047b28ca121023144007823d193a41146758ccb19120bac63e86cb156e2a3455d8fdb16ae2c245838cf9140240fc7ec8c0f1f7236a47af8bfd217a3ee406a8da9075e381a85ecdc1141a3a327c3ca55192528065008c9d1f0e29847b28ca11fb23ee40a88a8d16722aec55b8cb905ea42f47ed4f879fb20bd47b28ca11672280465c8c9d1f7205445468abb156e3f6c2858f869403360464e8e83208a33ac66585b514aa324c27f823d17a631c4628800f1402115c5964a019b023274741904519d6332c2da8a55192613fc5e98c7118ba1b2c5f08af91fb21b748ce4e07a0b23d44703859f16413e465ab8e8c96d72d840a88f791f0a2dc45b581f11f2228047504ceb9b0233ac7ec8c0f19f23ee41ba8b09160e3abc5338c271856302c6c1903e9d5f33ac7dc8841135630846fa4c819f7221044d58dd699d736047b28cf916722c245838ceb154a19ac81f8031197208f45e98ccc9b07241c7ec4ceb9b02263c60d8fd919f23ee46d48b09160e464481f84a50dba37046578fd519893d966c08fd919f241145848b071a26168c7b28ccb19d6263c6dc9191094a40fa675cf651a26168c6758c2118a546466c090450cd6332a629cd81208a332c6d88a691f7221044d58df499d736048228f6519963ee44208ceb18a6360464e8d130b4646446dc8e830b6a29546498b01060a2a948228f65199632d456f8adb15b21cb43d38567164209e432580931886312c6a38a951ccd314e61089ab1bad2f7e7dc837516122c1c83f8c271856302e2e982e9165141fe4208a671afd46466c08ceb1d0632742da8a5519262c0418290451eca332c68985a3196a32c47ec8c0f19f23ee41ba8b09160e182c8c880b120fe40fc26d8c0b196d41fe2548be11ec133ae6c08e83193a16d452a8c9316020c148228f651996344c2d18cf916122c1c60b866b131e40fc6dc8be10c1633aa605c0b316523c2e34f8f0a99d743f48c84f658ff236047ec8c0f19f23ee41ba898916122c1c81f8c211342405c5c48c6d1856309c5ca8a5e98f72c24583903f171231ec0ca8c2b1ec931ee5c88fb913122c245838c6d1eea30ac08b8c7b184d3a6e0338e9a9fb33f643b08ceaa33b3ae48ce4ceb98423f644d08d811f72)) (q (ReplayFast.packedGroup 6 0x220c2478cef195238bc54b9112945730846c08c9d0b6a3a0c85e8c7b1b6228ac6dc8b09160e33e48228fcf19963c2c81f8e9b1b023d945848b0719f23c2c81f90e721ca328433f90172216263c7dc88411d1a29144d58df49d372ff435e8c93160242d2885cfaf1f72262455d8ab716de2d647ba8c6510ea3d62785cd81131e33e47dc837516122c1c7858c811e0e29145338c271856302c174839f1b3a3a327e7cd811f5e32745158db91eca31ec85e85cd21ce43946508e8319f23ee44c4822316122c1c55d8ab71f9e442c6c08c9d1b622bf474190bd1f9e28ac7b28c7b21ce43946508cf9151a2c245838adf15b21b2c6448c4f05d61f8467d8ddd089a30844d087f91d8a3a6c81f510b98e2444c7f08b79179640ec81f901716ae10046df910b1c2542d65e98be1216928ae6c090bd0b9a32746d88cb519620f447419045099e28ac6c090bd1eca31ec2678db121ce32d467c8b09160e22c46108ad1207e19ac69e8faf1f720dd456d8ad915762adc8988e2d20760f1c6d08cc49457332c7e78c790d96313c5158adf15b2052c67d860b201d341650283331bf53c2e5848b071e1531ee6c08c7b1a0a328467c8fb913122c245838fd913421fe47e590169fb33604610904519963f646c090451996308463d8d05194233e47dc898916122c1c5bb866b207e19fc80b8b9120a63dec5b681071856309c5338f9896ef36048228ccb184234146508cb5196233e45848b071902301c0c380951b622c845bb80090b060bc47c38c211f720dd45848b07183e339c5d68b7e9f0f2b4481f4fd99b72263c1998c809f333ee408b8a051d4131ee6c08d05194242f48228c7b1f5e34146508adb15b22aec55b8f991fb23e1c7d78c9d1d0642f47e78abb156e33bc63889a117a22f7a7c3c5831c5a3e1c4d08bde9fb336048228ccb1f3234146508cb51fb236e46c08e83208a332c6588cf91f720dd45848b07184237fc04a8b2115a240fc3358b770012160c1788b7f175a339a6ffcd81140a327467c8fb910821bc42da8b09160e2b6c56c8ded09f2375c6ff8c170cd6299481f8c93094a2f8c7168ee9115931ee63d858319de173488990af1f5e2aec55b8fb2a15f405c8c58db91fb242ba63dcd81140a2d846828ca1196a41147dc86f118f646446828ca116c2281463d8c2118a5464666589830dde36e486f8b2098a7301c6d88cb51f722104640904f131e2c844de8db898f736046d88cf916122c1c56d8ad91c5a241c610903f18f6405c4d0919118a52f7e80b8fb38b5e11bc1fd8fb29a7b360467c8b09160e34f460784a5207e19ac5ef4d3d993a2a342c18cc10dd642f469e8d071d892eb660784db210e2ca465b874b16892dde56f8adb1b9e2dda568d0bd193a2a3456d8ad917a612947168d570b053f664c78333184232027ccca05196a3ee437888b1100636e486f8b209a0b360485e8c9d1d0641145468adb15b22aec55b8d0519963f3c7cc8fd91fde3f6c4678ad119de160c7c387e11c593f666c08f99208a34146658cb51fb239a46038a051f721bc464e8a8d15be2b6455d8ab7175a391c3258beb11ee312c6678b209fb33f646c08c9d1d0642f48228d0519963f3c7dc8a8d15762adc8188d8119120bac3658c9d1d0641146828ccb1f322bf485e8fcf196a3ee454687e11bba3f54662844d1c5140c6638903117a2133c5e050319b023e6464e8e83217a41146828ccb1f9e281465a8fb9151a2aec55b8ad118f23f6c54d90591e3240c46dc8bfd198a052c61f4f999b02327474190bd208a34146658fcf140a32d47dc86f1151a36c42e68f99217a173464e8db1151a2aec55b8fef1fb6233c62b8cef0ffa3f6485e8ab7193a2a3455d8fef1fb62f444678cb51f72387c5d18fd519893e667348f991be2301c6dc8b21099e04747ec906318f134166c08a05193a32d485e8cf91f72210422d8a8d16122c1c55d8ab71a0a32d485e8adf15b62b645008a05196a3ee43788c991162200c6dc90df1641326655b8c9d151a2aec7f78fdb1f0e42f45e888cf15b62b647168c990b062a5c6778f6e940328046038333030e02546dc8b21099e17345bb81850e5609846448c4f187528065028fb90de237ea682cdb10b9a061c5348e691fde3f6c4678bd118ae33bc3fe910f198a308400590d31bfe309c1e58c2a9fdf32745468abb156e14f430f8feea17b30947b28b39217a32e46528d1321ca168c8738cb51a0a28046c08c251a0a3d9485e8ca521ca439c64e90451b2e332c5028b391972344c2d18cb51f721bc45468abb156e31bc6648b37163e36c486f8803164128066dc8c07140a3ee43788ded137a3abe3e08b209a0b30946c08c9d208a365c66590bd194a43947b290e7140a2ce465c8d130b463ee43788a8d15762adc6828c25167242f465c8d130b4632d465883d1194a43947b290e7140a3ee4515900f1d5e2ff44908e8d16ba3312757cc251b022c245838e8319f23abc81f8b39217a32e468985a3196a32c41e88a2b140232947b290e521ce403c3518a0517c63ee456e8ad91aee0be40608c3d1dd2329c8ba8db09a0b36e46828c6f1d1a33245ac8b36a2eb3f546624d979b022c245838cf91d5e1fe481f4eaf984a360464e904519f242f46528f6521ca439c7578c07167232e468985a31b2e36e48ba8ccb140a3ee43788a8d15762adc51a8cc9166e) (ReplayFast.packedGroup 6 0x2cb2616cc2d14aa3242820d0e71512410253dcd81164a30b46945029a0523a0a53cca791a5e33e2595c15109e233e45958d890fb2325c6ac8a79048e34ba89ecba1227a3eda595cb2b02a233e415e8d0097e72fcc69c4b7196e229ec7ba4b2b82a23f144578d2519f236243ec84f11e2605245c891051ab240645c48b95165637cc7ba8a3722d228b45188ed914863aca8b4c1511f8a27ec45789fd144940a665e902894132c146808cf8a06f29c4539903695430b6c5c68f78a19316ac8644ff391060a8c7f94fb596463ed465f4aad902e182c7b14a1582e62d228a9ca0522a5286e5ac8a1aa0c312148304f5b8e163d6a59fcbfb18362cfa7e9ca711fa5371612c8dc496971c2c5a54f3b900e20bc79d4ccd847a33325a1cc1b1685432e5e890ca9be728546f94b65955a2d9250bcaa1142d2b565508ad4964b2c942da4cbd997a16d2891c3a122453f365518fcca1cb263c8725089860a422274ac4b91d2942765d0909ca0132a9c8044ec7956e3b1a895cbc7225543ae24290eaa2432adc890514783d2451a605c66b181539a62d78e68a1b7282486d50c38a16430a867cb8b19093c665028f189fbf2a247ef4e2fa19e38ba820d04118652cce6948b330b692af655e90f31a2632e255eca191a2632e46a04d7f94ce35fa741ca8b1d05325e5c4819518d9408e5e29022a1cb1e9c2cf8e08a03f2a9480f4f6583022a9431991409f732e247ba4dfd830e37f255dcb1d1df532967ba809d1af9332e2858f84997f2adc65f4c91956e32426c0cccb1b013f167e28d809cef2adc73b4abf956e2afa612cc2519492c2e55b8b0a9d0f2adc7434e8b956e3a2a744cab71d113bf655b8efc96932adc7634e79956e39e275fcab71d7d34a655b8d289b5b2d246d64cf999f236027d7cab709cd40ae506902a951b2e147bc4c9d9b0233e482f8ccb20862c8a85dcb8d21752ade5458ab7193a2a347d785a31a26328455d8fb91eca43948738c97157a356c8b48c811cd23f6c50290bd0de22ce464a8adf15b237ec603904516de2df47468c7517fa27940c58cfb04f2322488950459eca3ebc2d18d13194243948738c97157a356c55d8ab7193a2a348b48a0520da3ee2734ca05170e41b2640cf651f5e168c6898ca121ca439c64b8abd1ab62aec55b8c9d151a45a45028fb91902360459c8c951f5e168c7dc8989192e2af46ad8f651a26328487290e715762adc64e8a8d22d2440c63a8e69217a173482286f11b5219bc67f8d81193a33e45838abb1f5e168c6898ca1156e3d9487290e7151a325c55e8d5b22d22c247dc89891f9642f42e6911319de1ff41b98c4b167232548818c750cde233c7348c071b52333c75c86531bb533fe6658d05030e02546e08f5119fe2c82640cfdb170e41b255ecd81157a301c82289a11902332a55ecd81157a2adc64e8a8d1f5e168c6898ca1157631247ed8bbb1eca43948738a051f723c645fe8fef217a2f2c82286f11b522b7c56d8ad9216639a47238cfb13422fac47b85cd04f2192c6658c89189634147b78caf152a399c5904bbb9eca3ebc2d18d13194243948738fef140a3ee478c8b5716c21bc464e8a8d1b522aec55b91491c8e33243d88b3714962eec74b8ea11b8229745418d6d1a0a0da47864c499b0241146248d81157a42f45e58faf0b46344c65090e51eca439c8228da915be2b6c4d08ccb066602546578b210b9a0974889837319de312c0048c5b0f1e32ca624c9a11902332a75cceb9021e0b2c6e04eb9964232bc1318f509903360467c8b09160e19fc81f8c210cd6320255ecc9d151a42f45e58abd1f5e168c6898ca121ca355c3fe8f6521ce28145d48b0715762adc8c58c8918a2112c75c8c071cd23fbc7ed88b11cae312275cd0bd1f5e168c6898ca121ca462c36585cd1d72133c5e58f6521ce2fd47dc8223193a2a3459c8c9515762adc66e8ec5003a33a4607918f193a2a3485e8bcb1aae160c56d8ad91571463e7ed918f16ae33ac5c08e129d73327454690bd17963ebc2d18d13194243946ab85831eca439c5028fb915b62b6455d8ab717fa3c647ed8ab9156e32745468faf0b46344c6508abb1eca43948738abd140a3ee45fe8f191fb642f45e58d570ffa133c5d4824d117e31c43658c511d7234d46248aeb17b5333e12e8cce94572c0463dc60b1ebd3ebe6c08faf1eca31ec5158a0d21ce327465a90bd1d0633e47dc85b516122c1c55d8ab71faa33145f1903f21ae32d47dc8a2b1faa33141e38d811f5e42f47b28c7b099e2c245838cf917c640fc65a8fb91456283487390e5194232c43318abb156e2d7c6c08b09160e32747418cf917c640fc65a8fb914563f546628cb107a242f482285b515ba2b645fe8381194e324c441801d17d23d8c7038a491e0e332a5afce8d16be2d9c5b78b5716b240ec6328bd11eb2361485e8c9d151a355a6c2c7fd1c5e2fbc3378993168a32dc3a58d84a1af36e428f9059205640ec5ba8b5f17a2233c10390d719262fa46548c7c9b0b1e7c6c24be39f5e327465a8fb914563d9463d8fd5198a283487390bd1d062a3456e8ad915762adc5e98be31e163ebc5e98a0d1f722b7456c8abb156e4164815903b16be233c09a8ca91c653c2e6dc85711e1621bc2b884cf17a62b7456c8ba3197645bc54b8fcf11053c2e81d8b571d1a2ff46538d5711053f3e6778f6c9953))) (q (q (ReplayFast.packedGroup 6 0x188c4998a251416363258accf9162a2a2c34e8c19194a337c7cb8bd3167231c41b98c9f19fa328c6c0910119f2334c628800f19de1ff469b8ba9082645a41e88cb117b2282474081071d363d445cf8cf7047a2ab41808f4b1486301c72d4b15962a34ba556cc5f192a28a480c8f7b191642ac8084e9b9516284467e8cf9194a328c6c08cd322d20f446588aa51d3632bc5564e9b9d0633f467c8cd319be28a44fe8cbd13f63f1474d8a2f066638ac7488b591d1d28be5458cfd19be340c8b483d1196232d42d18d131942439c7f38b5919f2334c59c8bd318e233bc3fe8a2f151627f467e8d0322d20f446588cb50b46344c6508c8d1262403489c8ec8945f3dec5a98300a273131c89c5101951633e466985cd1722104c5148b6113fa45a41e88cb113f63f142788a4915922b2c88085b7183237d431189330b62289478a8a0b1b1a045c7bd83fb145e33348748c2716063d42880ca8b159645a41e88cb119f201446978ccd16063d44556cff721d13e5e545916907a232c467e8cf909e23e5c64a8c5f19ee32bc4c78d81075e328c6ac4f97a2d20f446588cfd19f23e5c657898f212e36027cbca8b194a33f460b8cdf1f2e263c6c08aad151633dc6528a2919fa340c6638d3919be3fdc1fd910120d6440c5c38c8b200e3642556d0e9210208f4628800f14b53e5e5458cfd1a0634e4619916907a232c47a98f970826420411e8aa518a2003c72c4f97a1ce30847fb4ca3994633e271dc9371f2e38ea52dc7611659337e5458cdf14b62ab467e916907a232c4657898f148e3602556ccf7155a2eba52dca8b19fa45a41e88cb1196a168c6898d0314b630cc69c8a8d1971296e5458cdf14b628a467e916907a232c465a85a31a26340c5698cf7195e2a3465c8c311a72331c505909b16f22e1c5be8d9118ea401487383fb22e6281c4da8e4711d630847bd509b945233f46818cc716b234e484d906b21ce2a948758cf91fe22a2c209916907a232c465a85a319f213c4552870b1cb21b040078d37168e42ac6108c7520320bd40a187d91ab23d0476e4ff1a1ce0fec8b98f7d05ea441284dcd912022426c3ec8f391fe22a045aa4ad396562ebc5c28f78948f425c67c5005866e0cbc2638aa50e16401480f4f05954a43aa84dcc211ef941ae50583fb22e6281c7b989b520d542ae19790e3176244aa546cb2b151940167ad86c11762401252dca8b165645a41e88cb11ea233dc5d78a8d970a3de266fccdf1519430626390c0969728a45a54a8d95162cac5148cfd22d20f446588cb50b46344c6818a8d197230c469c8cc718be30cc67b8e6f1ea22d2c6108a0b1866300467e8cf909e2296c8b483d119fa301c0a584b91b02439c52190ab21b9296e52d8c3319f213c484d8e831e0a282c6008b9116c233f465e8cf909e2391c3d888eb1ef60c0485e8a47184e29946498ad317ca3564351908ca137439c2d58aa51cd627bc627909b16b2282c67c84f1060212cc85e8b531b32309c5fe8c1116061b4284dcf7d20ba2e246c88d590ca643aa52dcd8114b635648148a5715a52d2e1fd901121ce131c5a54a5b99f21e4c38c8d2ea11b12946b94f0594163c1266fca8b145233f48b483d1196232d42d18d1319f2340c5568cb9186234e46638c5f1866282c67b8e6f1ea2337c0a584b91b02439c66983fb1e0a437266fcc17145233f467c84f119be3a0c5ac8a0b182e27e467e8cbd170e24c48468c9314b63b5425987370dee440c8b24cdf9b22059c26390291602182c7288d590cd6360466f87fd21813c163748f0521352b4e5c48b5914163df418084b30fb23d345a98d991e823e04363883d14bd42366008a570c16423463d82f9184241746bb87d9181e2b4a846ccf909e23564882905d06021f647a68b531e7242347c050459d0633f40188d8102962bf465e8cf909e229540fa8c931ab2182c7284aad9656320a66fc14b15fa33f467c8c7f1bba40a41448cdf155932965458a87150a33f48b483d1196232d42d18cf91a063f447ef8e771cf23d4464a8c7f232e32948228a8b194a2a145438cfd1cee33bc7ef8c9522d20f446588cb50b46344c6508d030b9a42048118c792226410463a84cf1fb628146af9142a08b2af482280311b022bf42ad8caf02963774814828919be3ba2652ca8b150a2a1c67e8e7719de45a41e88cb11a063f4465a85a31a2632844fe8cf913f63f142788c17194a1f6479c9045157a173459c9033222635646578fdb171210045ab8ff11ac224c47d74ca595162cac8b483d1196233f46818c21196a168c6528a8b19fa45a41e88cb1196a168c7ef8c951a062a145438e771842406463a833719de344c6508bc5222631547ed90410b5e4172652cabd170a3292822cb2b170a3de256cc69f1b012b7e5c58f7898f72c045f08c7a967333f44e490289dbb3b745c18fc5005210ec70c8b69172a369c6924b7194ca2e5c6fa8e191e8201f2851cf291e46080c36885f115a93dfe5808be91eb940ce67e913b803a40a2769c3412051281e5ac83fb140e33e476991292276366484d8a7f20663dfa84dc9b50d1e2e447e28f7d1ef6428c84d5173860235ec89d84b2945f2e445188a2f18e62dcc8b98b70a17b0c047a58cf919a6299c4d58df4990337cc76c4eb3a12e33e2521c9ab1bad328e38c8ca2a24b131c892516999fa3f1465f4c918b56) (ReplayFast.packedGroup 6 0x45ee65785ab097245ec36089ef1de2447c627902915aa2c043058896a00b2f1c8024e739d0628a467e8d03192a331c5ac8a0b22d20f446588f511cde32f47398caf1c6a4604263916907a232c46578f511cde104c67e8cf90b9a233c88983731df22ffc7a290e721d600a42e6911319de1ff44678bd117e245a41e8833313563aac8948dd117462cc2755c98f19f20ca4499867d1d5637dc7048d710876068c1b48e4ea1d7425c6c05181986246148c08bfd0d7a0da46498dd117d245fc8738aa5040e43aa71accfd1a0640048148b81145233f46818c95198e38d46318ae916022eac5148cfd1a0632546638cad154a2d64505841322d20f448c083691ba20c144ff853915b132b65da8c3098c728a467e8d03192a331c5ac8a0b082645a41e88c63170228a467e8d03198e104c6568d811c06439c8408c51001e27fa631cc31218a46048738bfd06d237447bf8c4313fd38d687390c51c0630c46568d80a2ff2e8c505916907a2437c68a917f024e081c29c8c631c693c4e67e90289e8b2a948784acd994635625dacaa508260c144ff86c113de072c6668ef11896313c5da8897159a2b5427a869d024e3bec54c8e6495b327bc62786d09c072d645058cfd1a060ccc6768e031dbe37ea656cb5919fa33e468184f1194631746ac90e7080233b48ac8e129ce728a467e8d03192a331c67c8e73200232b456c90331862368c4578d891e8a01f44598f1295b32b645df8a8b1ce632b43058b01145233f46818c95198e2d64505916907a233e42788ad9186217342678d09216a31e48bd8d590d9632248738d3f1efe33b46138dd11afe0a046cc8932977f30c46c085cd099e31e43658c891a7e0bac57e8d2e95b3182c5808cf9218a439c2d584b9154a45ec36089ef001e3bc46258c4f1a7e335444b8d2f1bbe2b541a6825d023a224c7324cad99fa40a28bdc5ab1cd539ce67e8e73182e40cc618917b115e36247a2807d11663c4c8144e7382ce33f47398a9b0b9a40a4618904522f622bc7a288b31162182c580816719fa33e42788ddf1ca20be40608d591a7e32b476e8d2f184e2bf456c4e7399fa40a42638167082645a41e88e730052182c58084c702ce104c8b483d119f213c469f8c7b1ebe34bc6138d5916f62ee45df8be9170610ec6e8911502ce45a41e88cfd1df2447c5ff87b71a2a36ec45084f71c1a059c1ee8eeb208a400c6184e0d94be383434f90451b023bfc618511591be2cc2739c6cb1ce62ffc08e87b71a2a36ec45081a3222a00a40b38da3208a3ab288ad11518613c4e60b8cfd19f23f1427886a3102e35646c08edd1afe174c6924ead9e263ab2640c9211ebd42f66528cdf1f2e40cc2e684cf18f2322417586cb19fa42f46408d3f205132066108a2919fa33e42788d2f184e2bf46c08a67162a320463d9028990333e42788d5919023ee285eca8b194a337c7cb8a2919fa340c8b483d1196233e42788f5119ee363c62f8c95198e2d2c85e8cdf206617342678c7919de1ff41b98d3719fa33e468184f116f22e1c5c48b7d2002356464584c70ca60cbc71750bda17a33f467c8b97220a334c38c8d80972f2a2c67e8d0322d20f446588f511b1e28a467b8c5f192a331c5a58a091b921f647a083011e962d6425981431ad640cc2e684cf18f2314400786cb17222d8467c84f11fee43a471d8d590e3236045218c07165942f66138c211efa42f46c08ca319012fce545916907a232c465a85a319fa340c5c38b7d17e6364269fcb030c1634fa57ec14b15fa0a246ee4e3b9d0633f4504916907a232f471d8b7b17322e5c6e88c9312422ce657f8f5e9f2f32945148cdf1f2e2ce45ba8cf91ff232945148cdf1f2e13c467c8b391ab244145ba910119de1ff464b87d91e820ba45948c0f1e9a233c2638dda9e9b3e5c2788cf91672356464b8143220a1f647a089fb194a28a44fe8fc5144a3b7479c8cdf16ea3d341978aba9e9b2a2c8b483d1196232d42d18cfd1a063d327fccd0100a22aea5baca8b09e233f467c8d59220a27f48b483d1196232d42d18d0313f63f145e28bd11436050c3ec8a251e723d0476e8f4d98ea322c64a8cf71a7232bc5aa8d9094372a2c2788cf91ab22e24882916907a232c465a85a320323df463a8c95202132062788cf91ab2309c5ca8b89220a2e446404e3b9db238644b38df2957728a466f84f119f23564882910119de1ff41b984131576233c2638ddb02123bea55dc4f119f235648828a8b1a6e2e2466f85cd1722104c514916907a232c465a85a319f213c455d8a8b1712104c51489fd22d20f446588cb50b4633f468189fb1f8a041c64b82e90aee050c25987d9144a37ac7a08b591826386476e8efb17320ecc63a8c8b192a33dc69c9011195e364471d8a1a957728246808c27172a320480c8f7d2022325463a83b31576390a880cc711d062e245c88cfd197a33e42788a5519260d046c0910114aa2e245c88107192e2cfc18084b30fb232045228f4b1e9a3d045ba8b991daa290c7fc8c0aa20328246138b951afe299c6408c19022e3dd258acb91022e064c60c8df499032d844fe89fb1f8a050c25987d9144a3d045ac8edd19012ce67cb8ca519be17345c88cfd19f22f4c59c8c7106e6328c6c08cd3162a091c64f8413145233e42788d2f184e014453385b7148230644d58df498332d844fe89fb1f8a)) (q (ReplayFast.packedGroup 6 0x43c45458b5d06d233f46818ca51562444467b8c5f192a35046bc8a051dbe3692878d0e721e233347268bc5228e322a669ca8b1abe35ac6528ab1222233dc6bc8a8d175e33f46818c5f192a350469c8d8f22d20f4467c8cd316ae36fc81283010f2235ec6e89149174a439c3d0823d1f99334e84e8ff7220a334c6518d809abf2a2c6528ab1222233dc6bc8a8d175e1734553877f2162357c5fbc23d21112a362ad8a8ca2232a2c652916907a232c465a8e6f1ea244446ad8bf719fa46646a48cfd233243f46c09033182e1dfc54584f119fa33e46ac8b89220a2cac558916907a232c465a85a31a26340c7e29029160226ac6ba8cb91a8221d47ba918502861f645338f41184e349473982e91ba22e6470c4bf7995e33f467c8bf7212e36025fbccf909e2263c5fb89ab19f2334c4c78fc509e2050c1808f4b1bea290c5228a67184e349458a87d91e820c0467c8cd3131e337c174839f1b3a2d4a58ac2471ab12fde5fb8b891ab2091c15e8d2e97ef33e466984f11eea31b443a8a0917ee2c526a4c6a3205143f667e88172051466667e8cf9233222c43bf8aa71562289c67e8cf91a0613c466990fd1a9234e46a08c3310ea26ac8c28d59094a3a8c1808d7b210636448a490e71d2a40a28ccd0971b01420e252816717aa420a751c8751b7e3dd46c88b7902ce420a6a4c8b121fa35245458c9519fa33e46698b9116c227f48b483d1196232d42d18d131942340c4fd8fc5022e0ea443a8c75144a3e9458a83371d4600c45028cb92332439a6a4c9ab151633e4669916907a232c465a85a31a2613c48c28d591a923f848a686ca9a9332e45c280311a9143f67418cfd197a33e42788a4914ce299461390fd1925453667e8c7b2051461667c8cd3171219ac6a4cf751a9237d287ec60b17ca43f43684e73954e2e941538be721463fca84ecc3321ce1e8484e4cdf8fb23d040a18fc517122ca471f8b9505d2349284ecc331b2242748735111a2d20f446588f510efe2ac4888916907a232c466f8caf19fa340c88d8e7321ce2ac462f8c951a8233e48c28c6f212e3602888cbaf0b9a45a41e88cb11ea239cc6af911319de2e845538f8a9abf2a2c67e8d032236439c5028c5f192a35048b483d11f8a40046af9110a1632e8485891129ce745a41e88cb119be32bc67e8d031562317c64a8d411ea22a9c73787a11ce61dfc182909d167640044f78f95229a2edc6e88eb3199a1e446c08c311716431c85f4cdfa2d20f446588f51154e337c30590b70f4216ac25c8d4713de1dfc55a50b7a2d20f446588f5119be182c5808aa7156233f468190b720022e843bf90a31f15337e67e9028a16f2a2c67e8d032236439c5028c5f192a35048b483d11f8a2fc46af90b6a3332a2c2678cfd1a061e848cc4e73a2d20f4467e8d0316ae2d748008dd1125a4272652ca8b19fa340c8b483d1196232d46528a291ce6329466f85cd1f2e40cc2678c7919de1ff485e8bf3151640cc2e684cf18f231440078c8905d60dcc77b8ef5193e34dc365841319fa340c19783b3178a43fc7218ef9223e43e45d987b7205241d45458cfd20520cbc209916907a232c467c84f11836334c3358d59022231ec6978f711ea22bfc2db8ff71ebe2b1c874886b219141d66c08af91ebe21ac83a8ca31f112fce5f984c717a234aa5f9d0bd194a337c7cb90330b9a133c63c8cef0b061b2c67e8cf909e22fcc5a58a8b194a337c7cb90330b9a133c63c8c51001e32241758373193e104c8b483d1196233e457e8a8b17e62a1c66f90330b9a133c63c83731f36336c3658ba9145245a41e88cb119fa33e468184f114f22f6457d902917ca3d7c69f89211ea235ac5d38dd119ee3b0c8008bd31ab2441450d8b9905761f647a08a5e95fb34040288c2115fa0a247a885b71fee2b1c874845721912d2e6c0866b1ab22d2c1238a78969745a41e88cb119fa2d2c7a88c7b20512d2e5458cfd19f234046698a291a0633dc6c78ff718be40048748c9516ae331c5a58a0b1d32304425280d1093238b2739cd79232e356c6918e6f1ea232546638a4b14162d647398c8b065e0ecc8bd90e713f228ac5148cfd1a0632546638f13208a2d64505916907a2461461b81491daa44a45fe8dd117d245fa822d007186128ae6578a2b1862411481449f99d0639cc67e8c8b22f6439c1d9832f1452340c64a8cc716b2282c8b483d119623d4473789f9197a33e4278900119da43146188a2b195e45648b28e8313f233f452b8acd178a2d64505916907a233f467c84f10d960dcc69b90ff176645c45fe80671daa3d0c6e889b51d3a0a046828c2711aa36028b8ce831602295c4fc91711ebe341471a4acda0462ba41a091711a0a36028b2cc930d7a3b544da86f71a0a45946c08b8f159941160b38b6122d20f4467c84f114ae2c04305850b208a3e1445781491b1237cc7658ed5009e3e0486e8e511ab22e645c68ed89ffb233c7fe4e3586823602515cbc5066e33f481991510d960dcc69b90ff20522ecc515517b87660cdc8b483d119623d447378cfd1a062a94802900122f62a945148cfd1a0632546638e35145233f46818c95198e2d64505841322d20f445db8bb916f22f14618855b0a1635f40a48ed5225227fc5fe8dd10a722b5a71ace350766282c8b483d11716156c2858d7d029244a46e88539156e45da71acccd1861) (ReplayFast.packedGroup 6 0x331459e8cbf16463e6c53b907f207a24e453d4f9b998a32c41e88c0f19f22cf465f8d291a9e41dc8b48375207a29dc53d8cf9167a32fc6728b23181630aa59ecb5d1679449e5d28ba3166937665fe8067198a11ec6ec5121848e0af481eccf9206e32fc599903d1a6530b661690289edf1a8c6169028a20733f44c49102952f2a1c5428fb71bb643cc2638a9719723afc3658f6ea2eb33f46ad919722ea36c2858caa70efe42c2884ca891a722ac46a08fbb140a1bc469483d12292369451a8d91221235e467b8ab3175d44265d08cb1140a32bc1318f5122124482559cbcd17422acc5eb8ba90b9a233c88991270d960dcc6778f9b00123b0c7f58b0d1d8d44863bf8aa7196232d47ca817b224239bc6e88207227a2f445e68d5b175d44866bc8cf722422eba67eccfd19f2444484b8d809da3019c7bf4ecf9d9e3b446fb4b2f8ec22cba888ccf9222213c453490ad1266309c5048d2f1ab219ac68f4c2799f213c46138d230d3e19ac8824d239a5e3562882d0ad1266444453489ab1be942b68568c21182a4444534910522d20f446588cf909e2465c5b08a0d1a5e35643358d231b1213c467c8d2f1ab219ac8889105141a2d848b483d1196232d46ad8c2114d2340c5bc8bc5194a322c6138b931b1a2d0c311807d1e823b72681d1051af245a41e88cb11a4632bc2788cfd19f234bc6ac866b1a06465c64a8d39222228345b08e6f196a356c6108a6918e640cc2678cfd1a062e3c5c19001191619bc0c58f6d19de1ff46954c73994a309c5c98d8d1686188c03e8f4122d20f448888b9518e6304422185eb1ba22cdc5d29033099e33f4814892117d23b747f98c8b19de3f126c4cc31171a32946138b93172a36346398443168601f46c48f3f1e822b7c70c8e3f0c6e392a5a1ca6905a637d27e2c18b1ed9348e2788cfd19f234bc6ac866b1a0644148b483d11962465c64a8d391a4632d46ad8c21222229a47e2872d16863d3c5218edb1166188c03e85b1172a3b747878d8918e6322c8738ccb0bd630c459b8bc5154633326bec50b1af938e65898e38a20b33e469791051a9937de0058b5d1fa5353667e8d4d1b02425c67c4d4d9a9a33e488889fb1f8a13c45348df70b623d2c78a8d2f1ab2340464b88751db62e5475885eb13fa3b5a6fbccf909e237dc3358d2f1ab137de8888a69135637d2697ccf9057a091c6974d0199f213c46ac91051f7135366108933096633e42788d4d18da28246808c271bee33f467c8d7f212e36026fbc2bd1ab1353667c84f1171235646a684f119f22e241238d589a9b0af46974f478d82003c69b8b4721553d2638587a1154639627a7c3af222213c467c8b431412309c536851f1e9e3d247a38a0d1a9a444428f83af1e963d1c6fb84f119fa33e45a18a09184e29fc1d78a631bae29e46c04d4d89a235342cf8df69b6b1a7c6da4a79a12e33e25a1c3af222233f45a18d8114d2347c03e8f41181629e41d78c0122d20f446588eb7171a2e245c18a3b186242b48cb4b43a12e33e275bccfd194a360484b8cf8967f2e847e84ca5941244448b483d1196232d42d18cf909e229a41e58ca5167e091c6ac85d31bea01f47a08eb7168628248888a69167e414467e8a0909e233e41238d59197a444453483cb0ba637d403e8f411266188c59f8ca522d20f446588e8f14960ba45b88e191b3a3a0c5bd8b991ba22dcc856919696e7248442d8aff14122dcc61890331c763d8c26786cb1fe62edc7c94e8f941213c467c82471ab23a3c8888a690796174c6fa862313f63f144fe8a2512920ba479c50519cde42b46bc4b439816303c51d8c311686465c63a866f20a128ee8888a6919fa28241e585d31bea16c4311916907a232c465a8d03147642b46bc8d5b1a4632bc6458f0f080211ec5e290e7200237443f9910f0ffa33bc0c58d649e1f44444fe851f1e1d28ee73790ad1af13ade8888a690796174c6fa807d1e823b743114f39980228242e9911114d237d403e8f411e7e3ce47a58b291c32367475b8b9907e228ec51c8e631c953a3e8888a6914120f2c2788cf9048e35642e98df50c4627ec7e28e8f141213c467c82471ab244444b58a0f1432292c53483cb0ba637d403e8f410c4624cc5ac8c191b320ba460582df022e37aa747c9fd144a252430982e91bd52dce5b982e91c312d0e8888a6919fa45a41e88cb1196a168c6898d03197230c469c8c5f141a364467b8b57195e1cb428f8b431e123a3a787cf0f222228344fd8fc51b0e34145128a2d1e2d2cfe0838b3e9a132a2c6844fd195163f42691ca8b1a45465e5459196a25b2a2c8964d8f9516363a685ca8b1a15355e5458d56a0af2a2c82b5135951644d2870ca8b21c136c65458db0996b2a2c65a4e8595163a126a9ca8b1aa53b165458ec49e5f2a2c7974ae795162b9a741cc931d0536e65458db899ef2a2c67b4d79951635e2652c4f119f2282465282471ab132961e5911114d2174c6fa807d1b123de2888d111215b42b467c5111951644446528c211fed32965458cfd1a0644446c790e7151644446bc8cf7194a2ebc5958c829f9b2e940758fcc994b2a2c67e916907a232c46818ca515622b8c3d08a8d0b9a08f48448e591ea6003c8198c5121012a365458ca51562444467b8d79151a2ebc67e8d0318be32546a08d8f22d20f446af8d6b19a603ac5608dd116ba)))) (q (q (q (ReplayFast.packedGroup 6 0x363c3d08cf7154a3eb46ac8a891b1e2a943d08cf71eee35647d38baf22322a247d38baf001235a480f870b1b4e40027bbcfd122d62ebc7bb80090d7227ac68c8d691b863d2472c900115262a445c58da31ef2322c60b8bc304b2390c6e38bb317623e5438883f70c422d247b1894d1d093dde6ac8cf71b1e45ac5d790871b46322a7d6cfad1ab22a943d0916b175e39740e58c47210e368c6454fad9fa23e9c72e8baf0396368c6239087191544668438da31915363e67b8d8f22322eba6c7ca891412356467e8d8f21ce3eb45028dfb1c8e1cd43d88f7715523e147f490a51af2278c64e511995123eb467b9119167e322c8818d791a762acc7e84b3f9512446488b8cef0ffa233c8038b3f21c53eb65448d8f19ee44647d68d79159e2f347d48d5914122a2467e8d8f21ce446467b8fad1af2368c64583370cde371484380090d7209644f58dc322562dac5028c5f192a2ecc5e6916716c2290c60b8b651ab22a2488c8d8f19ee439c7d68d791b46322c19b866f1b8a421c00486b904b23c944f58b471b8644ac5d890e3151e2ecc1b28d59140a290c60b8a4113c641bc7a74a41948232125b2ca351bda331c39a87b114962d645548ea11d1a29245fe8f631d060bd471f4fa9975e2ea488b88cf1a761b2c6778c511f523f440048b6517423fac7618b0d1d152dae5448cfd1ab2281452b8b6b15423cbc746894d0f522dbc50a8b23158a3602520ccfd151242945b78a411d1a16dc5fe8b1b15e63bf459c8ec4948735646654f4f934236027d6ca8921ce0fec2378cc718be325288cccf718be32545778a891412348c67b90011b1e439c62f8c95224644645d785cd140a104c72388eb213235e40c08faca2bb34bc67e8e4516ae28145b08b8f22a6384c15d915d226d3eb65e58cb300121ae41b28cef1f5a2a4477d849909b22d2288ccd59151233dc88c90009c972a245ea8bd3184a3ef28becd0319622c841e88d29149e294c8be4e3f964632f26fcd1050a3e37e27c9ca89143e288c7d24a9b98f22a6c6ef4a97919e2f4454b8f9295bf2e4c6a74f3f9412061c51a4cf1954e2e946784c5999fa31647a84fc59a062c844508e00966f2c7c67e4ee997c21a8c7744f6d9dba34ca6b1cb931ac540ce65282811a6131ce67e89ab131e3aa2594cd8d1a66305c1a08b29164a174c34f8edd9bee30aa59ecc5f0b462f2c5e28d5b167a31d27a0c6270b723a1a88eca4b22392d0e5448d291a26328480e511b951233f488d90011e32439a6a3caa50f420c146a34d8d86ea33f25c9c84119f9329614d8cfc9a071d9c67e4d8988b633f2882c0d519f9348e4c48cfc9ab3054467e4d2f844633f2504c6f119f93f2e25c8fca984f2a2469c8c331676439a7e5caa52191354e5748ab4a087410c5448d530d96189c2dc8b489aa73f844e488f31aa5410e1b98fe11392410c81450a9970a321279dc5cd21113dae5418f6aa26f292c3788dfb1c8e3a5c3d88ea11e7644da891ca890a7a187c66350fb96ba281487d500982ce2a9c5d08f1120121dfc8549122a1572f347db8ddb098e3f7a6feca691bf9436642086f1066643627c6caa71f19432e63a9197167b0fec8814c05956241e47a3ca8916c233f437890f31a72292c5058c3321ce33b475087b11c8d40d60ad8e089d3f0f4465891969ef73dec1ff4b3194d221f41ff4a7f99fa26246998b23192e30aa7bdc5790e2940e65448a0d19fa40e47bd8875198e2d642f58e969ef72a2481c91031a72283467e89891ef642647b98a7f1b222de45b78b851d2e43cc66380a70e162e845588f49212e003c6188b471662438c5f7899318ea3a7c2d18073196a32dc6585039a0722a2481a9103141a33f44c48a1916b2416c6a08e971e8e2a2469c8c051f762de45c48b85170e2cf46c84f479ee63a345c88a0d16c233f407981171d4140e65448cc719fa26246109038967b1c2c2638485167a1c2c2638f46967b2cb472c8ac7167a1ff40bd832b19de3c947958f31219630c485583d1196232d42d18c75066e0cbc7218e1b0b6e2c6c57b8b4911aa3dc2855cfb5048e2cca59ec70b098e12146ca8b3117462cf4263832f2156370c43b8e7c967b322c67b8e6f1ba20f4417a8fb49e8f003c7a38b4718a22cc48658ba31862331463a90ad996a168a81aca0d19fa40d48568b591d2e20bc7465035982e40d467e8b3d12723f2a856ca8919fa26246638c21207137de5828c2e9f9726243fc88d51f952cf667e89891b0234cc6178b051856041c6108f7aa06b33f4420903499f32cf467c5037a06e33e28b0ccf916f245827e5cfcb19f1424e8498cf8a07f40fc67c4d119a2233e2572cae519f1411e5c48f7c972b17ac5ca904695df33f43788a891a7235046198aef1b2128863d08e5898cf28846334cf1925a3e2a54bccf1152d425e88b8fed19de39da888ccef18e128de7be8a371ee92bbe8a490e69c3f2e843858e1e95e32bc45778ef8a2cf19bc12c9167210d3b1e67e89891b7d3e6e360893911aa3bf26a7cd2919ca353c6868c2a9c6f33f40a88f76a0f3325467e81511a2641e2554ccfd02a22e347bb505f99fa054467c8d7520bd2da667e8989170e24c474b8a7f1ef9369e67e8151219d2e0e17483750cc600a45c18da716d238627dacfb519f139de5428a871ced2abe5578aa91c6d45a665883d119f245a460787fb0492) (ReplayFast.packedGroup 6 0x303c5a04a9ba2a22a6c5e98e3f1d052a0e2678bd1222e131c67787fd1a55292e5028b591d2e292c5b08e470f623a845418a5d14921f0427c87351bf6301c5fe8c11143e32fc6948c2d201a2ccc7b68be522ba0ba464b8d8f03c6175c7544d8fa0de363c7b38a9a9b1f28646df8db91642356c62f9001192a445c6a086cb19de049c7af85831c5a303c5944f6b96b23a345258b611b7e465c35e8b9307f644dc74b8e471a0a0e243d88f6b1d41403661690b51f6927f62678db90b46344c6508c8d119e08f44fe911b201a133c6df8cb107a208f46dc85a31a2632844678d8f20de32fa806cd5b16de2814505900d1f4b439c7638fa496df323446789fd1d1a2dbc5ab8b59201a28247de511d9722356c88e4d89899e43e281acfb51ab329fc00c8df6a0bb32347648ec720ba24c47d24d8f9f823e4c78c90e6968b405c80c8b4498b331646c74fb7899e33bc3fe8bd11f6d42a66ac90a8a26f44dc67e4b93a1f633f26fecb931bf942ee6ac90baa1b3436467e5105a20a40d27bdcd891ef52cc66c48b30a0972e4c8254d239a46411a6eccca51bb128de6918a369f73348c7dc4db5972636d25cecb9d19f92e0e5c18cfca29f44146588c0f0ff61b7465b8cc502b6453a68fcb931a3d353e5c98d4e957b2a2455e50199a4640626ddcdbb1cdd439688290e4a0e341c467e4cc79512331a665cd591995325e6918c969fa732947e94f919f2233f283fd07f19f92c7e58f8cfc9a132a246844c679512319a8c9ca891516464a605cd8d181540b6544902ca2c3348c8b04d7f972635fa504cd231412441a606cc0d19f934165048d049cd339a467e500195124002896ca892259413e5c9904e9b4735646d14c379ab230da5aacd2f16a933b65448cec9a172a246854cab9956363a815d02b19f9355e5448d569e5b348c7964da5941236928a4ca092291361e5048d86a1bf282486f50db9412436a86ece6f1412437282bca8920ad3f6e5448fda9e333c6467e4e459c8a33f27d2ca891f49454e8a98cfca0db41b467e4fe9a0da33f2899cd59226542666919098947f28fc67e50bf9ab242fa869cd8921a5430e6ac90c2a1a3434467e5059a0b233f280dcd23203540868108cfca0b7416c67e501d95124072867cd59219d4176691905ca093412467e4a7d9ab2368a746ce8d19f93f567ea8cfc9b9732946e54e979d2e33f26e8cdd11cdd31b66918c6c9b93348c6e44f519ea2363a6e0cdc11b1d35065448d409d8b2a247624ae795122b9a754cea919f93ad675a8cfc9aeb35646ba4fc397263f0c6c74d159a2a39ba6dfccaf1b1d33265448cc89a732a2469c4c8d951232326f2ca891fcd3ef65448fbc9faf2e4c7eb4da19b1a36826b0cd2f1ac13a867508cfc9fc73f8c6c74fe59b1e3f9467e4a35941228d2642cd591909297e6c68a5e9b3b36346ce4d939b12364a686cb931a1934c66528d30990f35646434f7d9a463df2723ca091c8d3de66ac8f789c8334bc7204f759a463dd2681cd890e2938666c68e18968334bc5a04e139a5e384a707cca51c1d382e6c68e0a9c1344147044e019a0638026fdca091bf5294e6c483fe9baf2e4c6eb4df5972637d2647cb93191d37b65048dec9bd3340c6f44c6f941231ba527c98f0b3e1e9c5c98d03191e299c5998a4f14a637926becd59006235f257fcaff18592e5667e8c1f14fe37dc00c8b9495f32a2457c8ec49d170a247454dad96ae2d646d64e75898e233c73a4afb95f640525dcc23d16592a6e00e8a9b18e20be45dc8f5e9537133c54d4b7d8d4631ea67bcd5b175d35e66068cfc9cdf39bc6c7cd8f1af233dc5be8dbe9f5b2f1462a4b7d96fa3eb46454dab977236aa6dfcd231b7e35e461090189edb3db465e4dbf99ee35e46df8a891a463564645809d10ea29f462f8c9518423df480890071fd22eba6dfcd23151235e467b8c8b1b1e317c64a8dbf1a462a2467b8c5f192a35e47b98c8b143244d48089007175e35647bc8a611c6d36fe66390f31b7e40043858f4917423a4c0074fad95122e1c5c29001175e401c84b4d79951235646c78cf71af23eb47e88fa720be2eba7e8cfd1154645ac5d78f711ab22a248b58baf15461c2c2d58a931522368c8008c8b17162f0c12c90871b8a3de400486b913d60d9468c8c171ad2370c59d8dc70cc22ecc5d88f95142a3a1457c919d00ee020477e4f71a10a368c6454fad9ab235e46c78cf71f5a3e9c5d78f7119ee3eb46c78fa7175e44644f58dc300123cac7928c4703022d443d0833707662f0c7218e7f163a3d6c56380cb0b6e2bd470d4f5b95120cdc7d683b31786060467b8d8f1f4e2ebc88c89eb1b86371c5d88f5b1b4e40027b8cda3191545063859140942b253450a4af595ea23fc7b84fad9ab22a245a88fad1b1e1e8467b8fd1154645ac5d78a1100121ae44f583651ad23c946e18f491cb2400424d8a9315222e2c6d18f791916305c5e182591c86371c5d98bb11f2a2bcc4a68b1b1d8a16dc56480eb23392bce1588efc942335648b58baf210e368c6454b519ab22a246c787a119ee2d447e88aa322d639745d781cb188e421c6d18c8a96a333f46ac8a890f423e9c0c08baf2232002435c89eb1ad23c946e18b5116762cb48008ac7159628445498a911716368c2db8f911ef2322c5fe8c171786390c6e38af317663d8c76251199ab244627d6ca891ab2)) (q (ReplayFast.packedGroup 6 0x133c2a28c7919de32243fe844b1c8a36443e78bd11c422a646954d879b0e439c11e904b1a7230cc6c390e70f4208f42e68f51222e425c7db8c5119b6423c73a8dbf001e303c17a8bff14b637e471f895b1649412e6c88c5901a22cb40078c512102305c2a28b251356412a6c3cf511a7239146c88fb71b7e2cdc6c38cc69f6f445c67787fd119e2f443e78fb7098e34aa7dbd1171f6e3f7a722d1491c8a331a6a0c23d0b9a34247e54ec781662ca265ecd391b2232f47638d40a0f30fec2378cc69ab3356471f4c7f98fe41e42098f2d098e431445881670f9e430419588df1e623ccc87c8da3178e0cbc19b8efb1c8645e424c8f891a3a2b9a6d1cd39186641e47968c7f218a1f3c78290e721821ff4660816711622ac48798b59141632d42d190cb1862368c51f8c8b170a356a862ccb50b4636fc8628d5b215230c47c88cb520f22ac48798a0b181a36fc63f8f2d218a356c8548c311a7230cc8028f6b21cd3e4663a8c21203139ae0288efaa18b30dc5d74f2d981a41e465a8d391b223cb469c8c33181a364486290e718fe16ac7358d39186630346c890c521ce41e455890f314163e444f78c7f1162300469c8d91181a41e455890f316b2282c65a911d14523eec5c58c31232e404465e8b872132384c6948bf920c232aa796cdbf16aa356c6d38bae96ab34e46c88ab121e628a45aa901107524262862d079156243cc73490c51e592e2e55285ab17fa003c66a89ef189e1b047788b8b1ef2434460b8a491bbe225c08e8ad4981b32d469c8c0d1ab62ebc8679079156243cc5ac8cb5181a356c5d7902b1b7e31fc81c8a0b02ce1f3c86087fd02f6330475e8c3d169e3f547468a3f1ba22ff46ce83d11c4a3dbc7da50cfa19e3642606d079156243cc63f90391a7230cc6068ab121e640e469c8c3320922ac458f90f2a09336fc82484a5156243cc5148fbb090a16ac5528e5f164e1b044f7800f1de630f45a38b4f1b2a404482d8dd107a241ec65f50499af2439a606cc0d21ce412458f8dbea0932a942428ab121e62d645058a291a723eec2d58e5f164e1b044f7800f1de630f45a38b4f218236448088e9720b641240eb8dd107a234a47da8adf166623545924c0da0f22ac460690f2a07322c459b8dbe98ff41e455890f31ea231fc58f8dbe98ff3d4483c8ab121e634e46198c7f1b22391487380d11a7230cc83c8ab121e63d4463f8d911c8a439c2d5841314523eec59686c11de2312c50b8d9f1b4e30c48cb9011197a40e469483d11a2932f669c8d91156243cc5ac8a0b14522e1c8088b691b923db263fd07908263d4465a8ab1223a34e461984c702ce43043fe817b11be2d1c6b48c7f1e52373c87c8a17197a436c7a88cb520f22ac488e8d39186603444de898321ce2e548108b24a1b732446cf90e7172a436c8108d15164a0f445e787191d162be46ee4cbd9ea232f460380d1137a260c5ca8b251c7e29a433589ab191d32f683c90c10ffa3ca450b84131b9e35a47a88ab121e632446cf8b951c7e35d46188cbd232d2e5669c8c3321ce3d447dd8d2907a2436c68a4d9f824e367a65ecb95197941e665a8d39186635047ef907920e2439c53e8d39186641c48738d41196a3cfc7f290791fbe22c48044f3f9b7e36946ad8c37175d29f67a88d871b7e34e461990e714fa36946ad4a7d9a7230cc8738a0517422ebc53e8f3f21b6322c5e3866f066e3c9c68a83d11aea3ed43fc8a7a9a4711bc6918dc900323db27f2ccb51a8241c460b8d391866439c6d28d5b19962eba838cfdf20f22fc469c8bed213a41c483c8fdf1e92003c5a38fe517aa0bd470f4fe599ae41e47ef8bf117da34e484e87a10e1632d47f28c14a0e31dfc7a84f7b9cca2b527f2ccd717e22fb469c909d1f7603ac7f283d120ee32fa60aca0d18223eec60a8f7b20e22cc41e880eb1fc53dee5068c111f762c946c08d2907a203ac1588fe3185e29b47bd4c15941a30445f68fbb182a3eec83883d1182227ec6818cd105f612ac79e8fbb20e20f4453480eb056237447f18b5d1fa634445708a749a0729a45068d031f9a3f8a60acb251b0234a459183d1182a03ac1588dd11fc630bc5ae8dcb1d9e12ec72990d295c3325c68f8d5b01422eba838cc111f6a41c41588b329cc339845708c1702013cb68cb8c30a0f3350469c8d9120f230c47639196a0f334e46d38d909b3b2e345c48cf6973b40dc8378cbea06f13642019036948b29146ce8b9c98ab3ed48b5cd29131e35fc7b68d4f1a3e302c2e982e9148a0e7c6ce8e8c9f4f2a1c5428bcb1f4e45ac62a8cdb1cf1309e69c8c3321ce2a946134bcf89fe30b2744ccef0d9232247444e3985ea445c3658cef191244b43648e89848e3a2471c8be1185940865028b61030e29a48104bc9940a2de45ea8bd317922f3c3fc8a7b20f2345c7968c871c9641b283ccc15140a2fb483c8d3915de36445588c0516ae3c648918e1322a643cc5348a6714ca3a5c41e8ee69c970fec2d78e4a9c1f2d745cc8e0e99032fa46404f7d86823b84365817301022d2281acfc1197e3ed45c490351e5a3df41fd8fbca003364469c8c9520022de45e58b3d1ab63cb47de4a83803a30b250cca27143232c465a8a05099e17345f691971ab632546a084131506400488d8f4719da2ff45248a5d1c8e43748ae87c11a2a047454d837319123be42258bef1c46) (ReplayFast.packedGroup 6 0x34a46e78c1108d63a5c81e90791ab62ebc8998939164944be0588517043244bc235903d00a23e8a897ca0b1bda38b4897812715a944be5ac8a0b1d1a37b48974f05a1ce1c2c78289ff181e0bd41039169001e38fc6628cb7168e36745cc8dab2066003c78d8bfd185a2c047cd8e611ec140ce8198f6d0c9a30847054d599ab2356a6f6cc0710063abc6f64dcf9c5a160c25a8f231e52373c7248cfb0f1e3dea84accb107a242545138cc7154e2e847dd8cb107a234a465f8d3918661dfc7ca89ef1e92439c6379077164942567ef90f3141642545c990df198a2c845d18539040e049c40191b1185942562098fbb1a5234e461990e71e0a27fc17a81cb18aa2c9449c88d51615329e63f8cb107a2329c6164d239a46356a70dc4c70826386c84a4a5d9a7230cc8738d9115de3c645588a5d1e8d3f2e25c8aa515b23f2a653cd391866329c5138cc71faa03448738a05180e28d27eacca71f7631fc65883d11a523f5450c91211c7d28667dd8cb107a234a450c8a27198e3eec65883d11a5226ac6bf8f6d1666252417485d318162f9475a8c1320e633f2609cc0f18261c1465b8b210f6e0ac46b9825d1c5a160c7948dcf142e399a50ccb2520ee32fa7eacfd5194e289c6638fbb18fe32c41e88d290d462a0c40b8ae9143238fc59289ab1afe3db4599894905d2174c60583f71d6a303c55a8c130dd638b27eacca71f7631fc65883d11a523f546628de9182e1a8c40b8e3f164a35fc7004de992422e945138cc71bd22ac47f989210b562a8c6ef844b188643227f9caef02ce03ac6ef8cc11fe538065348d1f1ed937a66588bff023a1edc5908cb7014e22840398de90af23802653cfbb18fe32c41e88d2921e634e46198fdf194e35a472d90e7198237ec52b87cf02ce2d645058c7b1aee2ff47464c7b9f7631fc65883d11a5243cc69c8c331fbe329c6b48e5b21ce33046fd8a570f9e059c63d832b1f6e182c7748db49f6f3eec63f8cb107a234a48798d3918663f7c6538d691cb6439c6608dfb14ae1f3c263816718f6237c6e78f29197e34cc50b8fb70826367c50c8b211c421f045ff87b71f8a32dc60989291df601446154d779aee388c40b811d164a02545904db59aee388c71f8c17102e04745928b211b6a353a52bcc7f1416301c4de8b210f8237b272dc5ab090a034472d4ca79f7631fc65883d11a521ff465387fd1fbe43cc52b8fbb18fe32c41e88d291a7230cc8608d91224238fc6768fbb18fe32c41e88d291fbe448471f888305461ff42d580d11922003c66a8ebb182e2a0c40b8a19164a2d3c6d08cc49d770344648800f19aa16ac6278ebb11060a8c8798b5918fe32c41e88fbb17ea2c043058aa51a7e2d3c6bb8ddf16663314607811d050234c456a800b112d2fd67ef8fbb18fe32c41e88d29224238fc69c87fd218236445fa8cbf2102369c6188baf22ea35fc83b8b2499db439c676915d1e31329e4f782f918f73f7c8608dfb0b5612140688e5a9bf734e46c890f31416295c61990e719da3c645fe915d1bf638fc60386a3094a35da5facc7f19620f443658bf521e632c41e88d39186631ec2678c51001e03445964c7ba1ce3edc6c88ced14963c625facbf50ffa3f7c7dd8c7f19620f44694860b18f6305c35188171c7e2c946d08cc51afe34a45928e3f0b06220c1518f6d1a9e2ccc6058c070c32303c6538cd90ac638b263dc60b18a2003c64486cb21e62d645058fdf1f7632c41e88d291a7230cc63d8d3f1efe38fc5998cc520fe0a045928e970296324487390c119d92fd65fa8c7f19620f447dd8d29143232fc6ba8c31175e45d46bf907716492fd67dd8d29224238fa8bacfbb18fe32c41e88d291eda2ccc64b8aff190245d250ccc170d46205c71f8b251aea35fc5d78f6d192e347c6ad8d8794d236c26d0cfbb1a5234e483f8f6d0ba636848608d9098ff34e46198c7f1b0e28647a88bf51b7e133c7db8d911c8a439c88480d116593fce5f489211fe5442626785cd1a112fd65fa8d39186641646c8910918023fb48735109966e43ca600cc01221233f250ccc7f0b9a3eec6c38d2907a234e46198a191b7e2fdc7ef900318fe173450c8dbf17ee43cc5ac8a0b1fbe361c5d48cb517e241645aa8e8d1ab62ff435e9137176a2c0474150039b223d1426390e720062e4c5d18dd097ef2ac48588bf715dd286663f85cd1a82286455890b115dd286663f8d391fbe28646c887cf211d28668798d39186631fc6a090e71f76361c69483d11cd228626c3cc7f1a72361c5948d8718fe2ea465a8bf116ae351c5f88d8718fe34e46198d41197a2bbc8738ab122463c648798a4b07a228626a3cdbf20b2173465e8d5b226e08f45528d470f42422466686c1001e072c7ef90f316f22f4c6288a0b1c7e4204746840117fa39045da8bef16022bc45734b299b222f444678b290f9e3c448478fde965334e46198f4521ce28144678bd11f7636fc5c985cd222e42c43658cef1fbe43cc3fe84c716b2443c6ed8dab1d1a374460782f506422ff41e88e3f196e32fc61680b316022ca47af5137a0b22d5c5f88b611a7230cc8738aef223628148a491231726341455886bd198e3a5c89b8f471ed2073a6c3cc7f1a7230cc7a88d8718fe17347a88d391866301c6958c0718fe173469c823d165a003c62891131b22342462c4d2ba1ce098c0c38dbf164a))) (q (q (ReplayFast.packedGroup 6 0x430c6128c33149e29dc5828fbb173a30dc80b90c3184a344c2d18db1196a31b46158ce51f26308453b8b0518da30ac6728a4d14a211ac4d5898f185a2c046eb8c070666439c5528b3b13de313c36891211bb23ed2527c8d514f530ce81e8c33207a344c2d18db1196a24e453d898f1356293c5908c4b18424362625c25d112620c44018f9321ce34e43608c4b1cca2a647358a231f26439c69c8d691cee3324678877f213a33146528dd298672ccc577893914f52bbe4c789ab15dd34e65528305167531b64098c6c9f772e7461b9017171244847da4aef83c2299c6fa4c379cbe30dc65c50c3970a430a73cca85150e39e2856d0ad191937265c389311b9142b68568ca09f9b325472f50ada15a344a72fce5f1f9a3f7e4d0906f1b01397e72f8fdf15622bbc6108fbb07a232c469c8c331cbe439c7ef8a27198e31bc6df81671f9a2f3478887cf1ea242ac8278dfd0ffa345460b8cc1137a04747104fdf9fbe34e46198e5f21ce28147dd83d119623f346c890f31a7230cc72f90e71f9a2fc48918f1914ba3d1c8ae8a670cfe34426c8cd91179a131c6ea8d4313d62d1c8608dbf1726437c1998dd11a2a2e8c1728e311b76303c4c79104a1833f7c7e68dd513d62d1c8604d1189b2344272fcfbb07a232c472f8f511eca16ac7c58fdf0f42034459686c11de2312c50b8d9f18423d2272fcf650b563f343d08e5f13de2fb626c840316913d967c590f314163f7c69c8f651b222d5c7e68bed18ce3eec1e88cb1196a168c6df8c59217e2a947468c3117fa0da46e8908520b20f446588cb50b46313484383d1196232d42d19059189a2a445528fcd03022d5c3d080090d7227ac1b28d691e463ca46e18efb1cba1a5456a8be715222a4c7e68181178640546e24be798ea2f9c30c8c4097cf2d243238dbb07322f9a842ce59210a072c63a8c471702421e7e6818107a232c465a85a3210e31d4581839920c236ea581cb571c8227a48308dba97cf27a47204c4d95222a4c5528fcd03021e845bc8b81189a31d44f583651b8a370c77d9015a1fe2c745d890150c322f9c581910d17ce2c0c8519156a21b428c151888322193e2e69c8f651b223f345f68c671f760f446588f8b0b562a4c5488dbf18b242fc6188d6107a232c465a85a315463f345bc8b8118ea31dc8438dc50d7227ac5898dc3169243fc5888bb11f2935866b08dd119e235a46134f8b95463f3472c89ef039635a46238f8b154639640e58b0b1f993e2e7c58bb7177a35545a48b0f18d1309e5f68c269e93413c68a4b0b8562100c5854f658f423f345f68d3917e23d945518f49213a45044f78b1116322d227b2c70b1f760f446588fcd1fbe43cc7b28dd5224a3d440048ba314d235a46e88fe314a6416a7ddcfbb197e41bc7e64a53965a301c5068a531cb228c455190f29f9b34e47e68d91194e3eec63f8cb107a234a465e90951b72356c5d78d4f17fa31fc65883d11f7634a45928e3f1a723f346c88c33185a42d48a44baf9b4e2eba85acbd3216a2b2c6664d4f9f7631fc65883d11a523f3465e8ca7212a36e46ad8d4f22362eba6a7cd391f9a369c6c84b259f7631fc65883d11a523f3465e8ca7212a36e46ad8d391b2230cc6d38baf223645247dd8d29197e41dc592866b1afe3db46a785d3180e2e0c6458bb8a293439c8a491231496331a88dcfbb18fe32c41e88d291f9a32f465390951b72356c69c8d9116ae446c74689fd141a282c6e08f3b21e5322e645800f18a23eb284acc7f19620f447dd8d29212a31fc65883d11f7641ec65f50959c7e45ac5928c7f19620f447dd9077197d35865ab879106d235847468a0b198d309e1828c269cb31e8472c4fcd9f9a3eec63f8cb107a234a465f9095164a29a4610907b1fae38fa84acc7f19620f447dd9077197d3f3669c8c331f9a439c63f8cb107a2329c84a8dc1140a443c6d88fbb1a5230dc5d78d5b20f234147f48b251b3a1fe471f4fcd994e42546e08fbb18fe32c41e88d29197e3f347ef8b59040e36543fe8d69165e2c9483d8c5496b331fc65390951b823f348798b59141633141b48e8c9f9b2fb43d0870b17e23eec65883d11a5234e47a4909d1f9a003c60882b1198a2d1c5998b5d06d234c4607847b1c3e2f5471f510f9a7230cc88b8bd1119e33bc3fe910f21ce425c6ca82f51a7230cc5e888cf222e33bc3fe910f21ce31440078b2d19620f447dd8d2918aa1d84592510f9726443c66250959f7631fc65883d11a5232fc69c8c33212a173488b8bd11e8a233c6778c8921ce1ff450290b11c723f7c8798e3f098e2d646ed8dab1d1a303c8b48bfd196e30b45808ec71eb942566538c7f212a36e47dd8cb107a234a469c8c331e0a289c5d08aa7198e1dfc7c68f95168e27bc7a490e71a4638fc17a8bc92279348e7dd8c7f19620f446948d751b3a348c5d74f05a1e62d647ef8413098e329c63f90951b723eec65883d11a5234e46198f05194e31fc84a8db91f7632c41e88d29197e44bc60782f5040e38fc6628d751b3a2e645d78d5914bd44be63f90f31fbe104c2638cb107a244bc7ef90f3098e329c63f90951b7232c41e88b471bb637b424c903d15fe30b463f8cb107a243cc5058b591d1a2ff47ef8499024e40f45908be50f823d847238c1720f2332c67b4ded98fe282c6f68a0b16b23a345fe8a9508263eec63f8cb107a2) (ReplayFast.packedGroup 6 0x2c8c8cb901918ea31c489d8b35222e1b2c8038ebe98e33f8472f85a31842332c8cb901918ea2f142e68f51150e2a1463886cb06e63afc69b832f0766390c589903f200e2cd46d68d3f15552f4672f85a31a2632e259bc5cd199645448cb8a87150a308472f85a320322cdc63a8bd1119e445c33786cb06e633bc75f8d371dee1ff4209832f1ffa38bc7218b1315ee2e6a58ccb131632390a8a8d19722a208f45438a850b9a3f7436583731d7e397c2d18c21203231d41d9904f169241ec6c05151a2a2465a827d04f1a2a1c9c77c811d1ac636fa8a8ca85150e2f4c85691510d963afc67787fd06e634dc2e68c211cbe168c6bc88cf098e417480c8c749af330846bc505d865e390c45a8e2e9af3397c2d18d13194242b46bc905c96931c643c98b48a2a3173488b915120b236fa896ce5f0b46344c65c4fe19842397c66585a3232e3f844378d13215a44b465086cb222e28127f0cc211996397c8cb90191ea22a1c54285a31fc21b2c75f8fe106e634dc64486cb17a631d419783b314aa3b145be8be099b7281466d9116940b281482ed05d21cd36b666591971cbe168c6898ca11b5a32348734b37a15a332c8cb8dad1af2439a59ad0ad1996465c6d68a0521cd2b960f08ae4a0b3416459b8b34991b465c2e68c8d1cbe168c66b8e69140a400459a8fdb22a2432c2098373076636226d6ce5f0b46344c6508c8d1b5a3b246f28dc914162da45724d79941a35e459a8b870b5e41b2502ce69140a3dac59a4be197c22c047688f5f1ba22ff45448b5d14163a32856ccb121593dae6588f6b1f99432e7e68cb121952a266588a8919fa32d42d18d1319422ac48798fe7192a439c87090fb195d44866588c58a32f32c48cb8fcc9ba344846e84f5199623d4272fccb119693f0e6588fc2997332e472f4d15a24234526dfccb11b7d31d663a8fcc9a23344453b8403207d332e6658c170062327260bcccb182e39dc72f8cb11996305c65a85a30302344c65c8bcb18e233bc0048cb29cef32c465a85a31cee2af46778ee094ab1ea402d8e429997332c6588e5f14aa32d42d18c21193a26ac6fa8a671d0619fc71f4e839d06344c65c8d1117963d044e49110996332c4890d12107a1336e8038cdb1cf144868908fb5216240dc65a8d931aba3d426c9cfcd1cbe40dc65a85a31a26364c6df909314f63ed43358c211a522ccc7ba8fb496673d445248b32a06f40dc65f906f1f9a3ed481b8f75197e424c53d866b1b26317c53f8d5b1a2e36e46d890171f9a397c694909314f619ac6108a49212629ec6108fd69667424c53d8c211fad29265248a6716663db46168b0d170635d43058c751bc632e27bad09314f630845348fd694ff29fc7ba8a671bed40de7e68e5f1962424c53d8fb50cd630846c98c5f206e361c7da9037196230846c98d5d1b723e4c6509017168a30848498a7b1f722fe45c4866b1afa3dd46168c251492182c5418265178a378c8118b7b06e6386469b8c1c9f27397c6c98fb51aba36e481b909314f63e4c85d8fb521623e4c6c98d5d1b7240dc5388a731eda293450f8a51212629ec3358c211eea30b4524860b20ee2d1419b917d066e32c43d08fcb1eae14e465b8cc509ee383a8bed0e722fa39a408e90350f9e059c80d8f111c36407283bce5f212629ec7da8b891afa32e483b8e5f212629ec7da8b891afa32e473490350f9e2a5a85dd0172176439c6a08b8d1971361e6c390b11b6237042d18d5b171240647dc8f751afa31d45fc8a49185a32e419b8a8322c228cc6ab86cb04e6320460e8cc5173238626c3c66b1a26405c2d18d871ee92e365c68d7ca177397c4588a7114e63db47da90bb22fa32e408e8a83099e173463c86cb19123af461e844b20ae2d3c6078cf9198941de6a090e6a163424c53d8c2114d23f5a6aecfcd1cbe424c53d90371f6a308462f85a31ab6344c5c49019194231d47c98d7d197245840c58d5d21ce39a481a9007216240726aec3051ab9378e5e2801d04ca378c8a85093a12641dc65f4d939b2632fc83b8c371ac629ea6c9cc371b26424c53d4f75971203fc7ba81931be9307660e80b31c86222c65b4c37986e235461b8939207930de7e68c37173a317c53d89ab16423f3453d89ab131e30dc8a78aef22d632d42d18d13194244847da8c9701fe3db480c8dd71a5231d4603833322c23e4c1328d5d21cd2c866d885a31ab62bbc5908fcd1a2632844c78c9701fe3db480c8dd71a5231d460383331f26439c7d68c3917712c868908fb49abb2a9411e8d5ca2d745ac6588a7b229e2bbc4d5898f185a2e2464b80ff1eea3db46eb8bf9013a34a460387a714a229345908dd914be33146398be90a722c0412483bb1c5a160c37583d7214630f455a8a9d155e2afc12e917898e732dc0ad80b318e545ae8908fb494bf2e6423d8a5ea29f29ec8a7916b22423ed28a7cfcd173a405c6508c8d232e29ec4c78c37185a294450f8a4d229e3ed46ec8e89198a14e45f48fc11f9a30b45ce919714a2293461b8a7b131e453c7da8e89198a2fa429c8dd914e229cc7b68e6d1962345c5808bab16ae10045c790e51c822c845f7880304ba2b5c5d28b43176a049c8738333220a382465b8bff0492373a56bc53915ae34e48738c2121b13f067e09127222e081c77786ca9d1311ec707514f97a627247f0914f1d1130de5ce8c37202e)) (q (ReplayFast.packedGroup 5 0x3fb472f85a31a2632e2513ca2717a208f42e68cd721123d42513cd131971335e66b8bd1144e342472f85a31a26328411e8aa31f7a2f4411e85cd0f422a8c5bc8d669f7b3ef48c9912096f3465c5bc8bd316c228da684ccd717a2289c72f85a31a26328411e85cd154634248cb8bd117f608f45518a21199a27bc0078bb716f22f4c7ca8c51146e0ac48408ae51da63f346c08c2f164629ec00c8e9e9a133ef48908d09196231642d58e5895cb465c07f8ae496c32d84591502da05a397c2d18d1319722f448cb911719de1ff44678ba11cbe168c610901921c631d2816ce5f0b4640b46898ca0a05b289c8cb8e5f0b4640b47348ec91f7a36948734e69a32e289c7348fa497f72fec8cbd1971a2235d464e91331a23465c6888dbf1cbe168c6898cb91796410c5918d7f1fbd2f2e5e590289aff0ebc6bf8edd0ba6347c1748d0d148a302a5e5cbd117963df46c08fc31ac62a9c580877f17da3b846a98ae90d72428c6aa84d91d0d2fb65f686ca9a23344472f85a31a26465c65c906f14b22f5c8c586cb1d8a3df46c08c211fad2f5e5eb8bd123161b2c5d48f51154e3b145808ec109ea342a688ce5f0b46344c8cb8cb920863442513ca2717a12f5e5eb8bd197a235d46654bd197a2362472f85a31a2632e25b0c019032a3b726c4cc211b121e842e68b6117222a94506823d150e2a146658c97183e397c2d18fb9203228cc5c48bf9022e31d46df8ac71ac63a845e28fad14b229b436583731dba3afc69b8c9f1dee36041d98efb1c86349c77c88111f112a9611e8ccb192e3d442e687a1154a2e2407f80191dba360462e90289713397c2d1901918ea2f146b34d899b1236fc6658b891cbe168c66d8a0d0a3e308480c8d13215a31d4650905914be062c5b78dd11746438c3fe8cef2225336e6c48c2117f6397c2d190191a2631d48568ca119b536266108a338b9a133c5438a851996307c72f85a31f7240645fc8c75178a28cc365837318a23afc69b8ef708260ecc7218d891df239f458e87b71f113b7676e8d329faf29a47eb4bd19842397c2d18d13232e328465c8bd11b7e3e9c5e58ccb21b241040c08d6f17da1ae286cc9a1075e43648378d8097a32a1c542918b0d963afc0c08d0a9997332c8548bd09997332c8cb4ae598da2b925e8cbd1225a2cdc3d085cd047a332c8a8919716462a1c5428c211cbe168c66b901918ea2f147d686cb06e630f475f8d371dee0cbc1d9904f1632390c87f8ef91b0240fc57d8af71f122ecc5d88ed316223b143db895511da38cc8ce4bd19842332c72f85a31ea22f447f08aa5232e406463a8bc519993f865438a851842332c72f85a31fc2) (ReplayFast.packedGroup 0 0xb85190a40b25c2d02d170a465a816d02d1cbe168c5138bd1205a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20004040200000000040180010000008000040480000000040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20004040200000000040180010000008000040480000000040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
  exact peel_all [5,8,34,47,48,58,66,103,106,114,135,160,175,176,186,225,234,242,257] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b51,b53,b57,b67,b80,b87,b88,b93,b112,b117,b121,b128]) rfl
