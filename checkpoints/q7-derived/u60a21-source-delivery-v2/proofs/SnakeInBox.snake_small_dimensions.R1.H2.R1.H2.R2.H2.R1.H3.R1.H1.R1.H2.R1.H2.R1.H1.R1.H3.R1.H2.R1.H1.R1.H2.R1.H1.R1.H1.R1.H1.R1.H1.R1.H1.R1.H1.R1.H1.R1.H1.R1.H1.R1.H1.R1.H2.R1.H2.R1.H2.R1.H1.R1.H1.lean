import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 139104933028021)) (leaf 35738356211759)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 117110136348821)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 452503003883) (leaf 1148880900271092483464258715728)) (leaf 69827243532351)) (.fork (leaf 66526426865689) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 66524816023605)) (leaf 127008023044231)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 56515293)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4440571)) (leaf 99513654485013)) (.fork (leaf 4473335) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 911196409186092210184164016176)) (leaf 4309317)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53332555702301)) (leaf 4243821))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 56154801)) (leaf 822024830477183337389646970892)) (.fork (leaf 464449839883) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 123709085573325)) (leaf 70926889607285)) (.fork (.fork (leaf 4473267) (leaf 4407779)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 136904835915945)) (leaf 70926889394241)) (.fork (leaf 4497955) (leaf 130306960662733))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 95115071168557)) (leaf 4342105)) (.fork (.fork (leaf 4587973) (leaf 69823216607263)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4227425) (leaf 85222151577731)) (leaf 4260161)) (.fork (leaf 53823291506) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4391293)) (leaf 68725718556749)) (.fork (.fork (leaf 4334095) (leaf 657)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 136903762043093)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4211023) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 136905775440055)) (leaf 68726792233005)) (.fork (.fork (leaf 4292909) (leaf 4473285)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4227393) (leaf 55630449)) (leaf 66526426882133)) (.fork (leaf 68727597867061) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 99517816152117)) (leaf 66526426865737)) (.fork (leaf 4276565) (leaf 70925010329681))) (.fork (.fork (.fork (leaf 122) (leaf 1109271653573455062323789299776)) (leaf 57731273269289)) (.fork (leaf 138003407855771) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 47782756376)) (leaf 635)) (.fork (.fork (leaf 136901614280873) (leaf 53332287234073)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4506095) (leaf 95110776004621)) (leaf 4530727)) (.fork (leaf 136905775308983) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4292929)) (leaf 4505993)) (.fork (.fork (leaf 461496689413) (leaf 53332287348761)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4325659) (leaf 42334217674757)) (leaf 55056939)) (.fork (leaf 70926621089897) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 62129722662957)) (leaf 35736342732817)) (.fork (.fork (leaf 4489697) (leaf 125909316690019)) (leaf 4506063))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4489645)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 70927023825015) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 70927023743041)) (leaf 139103322218701)) (.fork (.fork (leaf 99515801968661) (leaf 58384767)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 48453926946) (leaf 139104664461493)) (leaf 53331750412365)) (.fork (leaf 4243835) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 116008879808643)) (leaf 4309265)) (.fork (.fork (leaf 140202833862871) (leaf 66528037642313)) (leaf 4391281))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4440477)) (leaf 4309351)) (.fork (leaf 57613155) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 121509793800333)) (leaf 54876693)) (.fork (.fork (leaf 457201197817) (leaf 109410601984131)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 53331750395921)) (leaf 4358453)) (.fork (leaf 4210975) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 66527500738633)) (leaf 4407759)) (.fork (.fork (leaf 4571573) (leaf 4276569)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4243741)) (leaf 4456927)) (.fork (leaf 4260169) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 140203773255855)) (leaf 87420906365063)) (.fork (leaf 99516339658901) (leaf 56711925))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 72018481422339)) (leaf 470758843163)) (.fork (leaf 1163737994057491022556762914902) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 99513654517813)) (leaf 66527500755017)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4505991)) (leaf 54680061))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 58384753)) (leaf 35737953542169)) (.fork (leaf 45636067449) (leaf 66528037642343)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4342045)) (leaf 4456887)) (.fork (.fork (leaf 4210971) (leaf 732911281978543932467369508872)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 57285435) (leaf 4342039)) (leaf 30238650343447)) (.fork (leaf 53332287348809) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 131404458745903)) (leaf 69825364418591)) (.fork (.fork (leaf 56548065) (leaf 464584073995)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4276597) (leaf 443375084243)) (leaf 4358509)) (.fork (leaf 123709085556881) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 478275953455)) (leaf 134705812644067)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 140204577906811)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4440523) (leaf 4374841)) (leaf 871577492225609516479488393296)) (.fork (leaf 4555177) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 124808731320451)) (leaf 4391241)) (.fork (.fork (leaf 55614063) (leaf 4268551)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 139103322218709)) (leaf 58384685)) (.fork (leaf 122609976598687) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 42280214599)) (leaf 132507192058031)) (.fork (.fork (leaf 4391295) (leaf 473711993635)) (leaf 5021748))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 461630923525)) (leaf 452368769771)) (.fork (leaf 583) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 96210421899279)) (leaf 124801482793059)) (.fork (.fork (leaf 47834058006599) (leaf 437468783299)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4358521) (leaf 438945358537)) (leaf 136905372803301)) (.fork (leaf 123709622509721) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 78624276406403)) (leaf 1208304440598833875861399470184)) (.fork (leaf 70926889607261) (leaf 53746059))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325715)) (leaf 123710025162911)) (.fork (leaf 37934560485379) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1247918824308831417896466317432)) (leaf 68727329169461)) (.fork (.fork (leaf 4489613) (leaf 812149115899509319876720754696)) (leaf 4268551))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 124807791796355)) (leaf 120407194820635)) (.fork (leaf 96214716899371) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 132506252353741)) (leaf 66528440279095)) (.fork (.fork (leaf 444985893593) (leaf 136904835899561)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 92919001325703)) (leaf 1049843277800734667185996464168)) (.fork (leaf 136901614297269) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 34638307647519)) (leaf 132507192074449)) (.fork (.fork (leaf 4276601) (leaf 58384705)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 66528037642341)) (leaf 4407799)) (.fork (leaf 95117218521101) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 43891023967)) (leaf 4522397)) (.fork (leaf 1247920940039705221736103870584) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4342099) (leaf 4563499)) (leaf 846815668756404478836625424406)) (.fork (leaf 4506001) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 30239992635415)) (leaf 4227449)) (.fork (.fork (leaf 4424177) (leaf 53762445)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 66526963769429)) (leaf 454248047345)) (.fork (leaf 4432411) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4374811)) (leaf 98)) (.fork (.fork (leaf 69826975162455) (leaf 56924943)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4407775) (leaf 96211495673871)) (leaf 911196409186092209084383756336)) (.fork (leaf 46734143692805) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 455858856691)) (leaf 58186665)) (.fork (.fork (leaf 92918464454791) (leaf 62129856897071)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4588005) (leaf 127008827564131)) (leaf 134705544077493)) (.fork (leaf 35738356228129) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 881482221023039860632889884708)) (leaf 4555181)) (.fork (leaf 53330676293663) (leaf 4374825))) (.fork (.fork (.fork (leaf 4342109) (leaf 48934106112023)) (leaf 69826438291503)) (.fork (leaf 458812007165) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4440499)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 5021876)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4473337)) (leaf 62129454227497)) (.fork (leaf 56187573) (leaf 48932092846103)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 57596769)) (leaf 54494462076)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 140200551833759)) (leaf 56859399))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 121510330671253)) (leaf 4571547)) (.fork (leaf 58399683) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 467671458581)) (leaf 24740152582149)) (.fork (.fork (leaf 130307497500845) (leaf 1168690358751333829216279134296)) (leaf 4506089))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35738356146207)) (leaf 4358529)) (.fork (leaf 4325697) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53331750363153)) (leaf 57731273482279)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 95115071037483)) (leaf 4342113))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 4571575)) (leaf 56138415)) (.fork (leaf 58384761) (leaf 822053845287203942044074016780))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 70926889607277)) (leaf 51129237069845)) (.fork (.fork (leaf 135805190037703) (leaf 140204310323383)) (leaf 55433817))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 40266702889)) (leaf 4276521)) (.fork (leaf 641) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 135805324288227)) (leaf 4497955)) (.fork (.fork (leaf 96214716899367) (leaf 980510172086854270676569718796)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4292973)) (leaf 4596271)) (.fork (leaf 99517816021045) (leaf 886434585716887172541300916262))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 846815668756404478836625522758)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4276503) (leaf 135805726941411)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 54696447) (leaf 66524279136309)) (leaf 70927023743073)) (.fork (leaf 4407711) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 762606125262424593148619816980)) (leaf 123710025179351)) (.fork (leaf 95115071037453) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 46734412161093)) (leaf 1084509830362490931463398277174)) (.fork (leaf 121506572230797) (leaf 4358527))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 132506252353681)) (leaf 123710025162959)) (.fork (.fork (leaf 44964896879) (leaf 86322064891931)) (leaf 4309293))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4358523)) (leaf 4325661)) (.fork (leaf 4235779) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 54712833)) (leaf 29140078370853)) (.fork (.fork (leaf 106115691372719) (leaf 70926889590881)) (leaf 172))) (.fork (.fork (.fork (leaf 4456857) (leaf 767577834835439091427274276902)) (leaf 4391251)) (.fork (leaf 119307280507029) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4292961)) (leaf 4309361)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 137997098901595)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 61027123585067)) (leaf 931005867666333555936184696888)) (.fork (leaf 52212482138) (leaf 4227421)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 55974555)) (leaf 35736342749201)) (.fork (leaf 137997233119323) (leaf 4522493))) (.fork (.fork (.fork (leaf 450892194535) (leaf 861672762837914890463374573596)) (leaf 74225826193411)) (.fork (leaf 55530505150469) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 134702322327605)) (leaf 54532587)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 66524279119897)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4243717)) (leaf 131407277777123)) (.fork (leaf 99509359501333) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 1025081454921766890906921844766)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 55528894341157) (leaf 112705378295877)) (leaf 4227441))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 53332287348821)) (leaf 91819355463811)) (.fork (leaf 4424129) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 48934106505287)) (leaf 135805189939383)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 89619258433539)) (leaf 4522419))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4211019)) (leaf 53942691)) (.fork (leaf 53331750035473) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 47830836387863)) (leaf 53331750412361)) (.fork (leaf 53332689936415) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4538769) (leaf 4587987)) (leaf 4358451)) (.fork (leaf 4506055) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1134023806189564056888371396682)) (leaf 100615985488007)) (.fork (.fork (leaf 57729796874309) (leaf 4260209)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 841863304062557166928214507588)) (leaf 439079592649)) (.fork (leaf 443643552467) (leaf 4325687)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 56695539)) (leaf 645)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 7129)) (leaf 55024167))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4538773)) (leaf 64328209031237)) (.fork (leaf 70927023611969) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 136905775325399)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 47380054034)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 470893077275) (leaf 140204444672215)) (leaf 461765157637)) (.fork (leaf 4588027) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 140204578824415)) (leaf 53332690001951)) (.fork (.fork (leaf 4440475) (leaf 4555257)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 131405666967751)) (leaf 4505997)) (.fork (leaf 140204713140347) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 50467438656)) (leaf 86322065793051)) (.fork (.fork (leaf 42682916941) (leaf 135804250415303)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 475054334761) (leaf 35736342749209)) (leaf 1158785629363639204299945443412)) (.fork (leaf 69827109511271) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4440541)) (leaf 464718308107)) (.fork (.fork (leaf 132506789404841) (leaf 585)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 140200686117047)) (leaf 4391261)) (.fork (leaf 4522457) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 945862961526514563876414799934)) (leaf 96217938911367)) (.fork (.fork (leaf 453979579121) (leaf 4292941)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 58384681) (leaf 67626072694811)) (leaf 101717107974313)) (.fork (leaf 18143888236565) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4506059)) (leaf 4260193)) (.fork (leaf 50601672770) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4391269) (leaf 1049843277800703140339202981928)) (leaf 4260129)) (.fork (leaf 48934106505241) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 226)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 96210421899303) (leaf 106115557138605)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 50064736314)) (leaf 4407743)) (.fork (leaf 693292364427837485998026178580) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4555259)) (leaf 57645927)) (.fork (.fork (leaf 100617059377319) (leaf 106115288703129)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 54352341) (leaf 822053844696854088489839919116)) (leaf 250)) (.fork (leaf 112711552868493) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 54155709)) (leaf 4538839)) (.fork (.fork (leaf 130303739125805) (leaf 1158785629363652716749034913876)) (leaf 4325657))) (.fork (.fork (.fork (leaf 56679153) (leaf 807196750615330164414538596358)) (leaf 4399639)) (.fork (leaf 437334549187) (leaf 70926084186217)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 441898509007)) (leaf 4309253)) (.fork (leaf 58384725) (leaf 4211015))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4522395)) (leaf 34637770743823)) (.fork (leaf 4325725) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4407687)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4325683) (leaf 69827109511223)) (leaf 4260225))) (.fork (.fork (.fork (leaf 455724622579) (leaf 70926621089889)) (leaf 4210999)) (.fork (leaf 4342091) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 673482904471784551806394269704)) (leaf 95111849811981)) (.fork (.fork (leaf 136905641205941) (leaf 4489665)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 53926305) (leaf 4342041)) (leaf 4489727)) (.fork (leaf 935920755438411884356153589818) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1084492905179650891422031331382)) (leaf 4325759)) (.fork (.fork (leaf 121510062301325) (leaf 132507057823917)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4227369)) (leaf 103915996995637)) (.fork (leaf 931005867408065628105368862776) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 990405230067978467210733617168)) (leaf 4440573)) (.fork (leaf 57105189) (leaf 58384695))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4243781)) (leaf 139104127393965)) (.fork (leaf 871577492225609516479488393248) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 472235418401)) (leaf 473846227747)) (.fork (.fork (leaf 57056031) (leaf 4440501)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 51133264076869)) (leaf 693292364427837485998026178568)) (.fork (leaf 68727060930605) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4391285)) (leaf 62129453998121)) (.fork (.fork (leaf 105014032031895) (leaf 4260113)) (leaf 4489627))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 4358445)) (leaf 4596271)) (.fork (leaf 100617059360903) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4538781)) (leaf 55401045)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 99509896421429)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 42817151055) (leaf 45099130993)) (leaf 851768033450251791294591041608)) (.fork (leaf 29138736029701) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 931005867666333557035696324664)) (leaf 124808194449539)) (.fork (.fork (leaf 68725718556701) (leaf 4456849)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 457335431929)) (leaf 85218258313243)) (.fork (leaf 4424105) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4473299)) (leaf 4243763)) (.fork (.fork (leaf 66527500754985) (leaf 443777786579)) (leaf 4506085))) (.fork (.fork (.fork (leaf 673) (leaf 53332690001999)) (leaf 4588001)) (.fork (leaf 53332690018337) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4358503)) (leaf 99509627953173)) (.fork (.fork (leaf 4342103) (leaf 33538661785629)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4292891)) (leaf 4325755)) (.fork (leaf 473577759523) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 475188568873)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4243837) (leaf 62129454243913)) (leaf 4555191))) (.fork (.fork (.fork (leaf 4563499) (leaf 1084509830141125496230477217846)) (leaf 96214716899343)) (.fork (leaf 4227405) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 39058595863)) (leaf 4588031)) (.fork (leaf 140204578660475) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4571561) (leaf 64328745918563)) (leaf 455590388467)) (.fork (leaf 1223161534459014884902752075886) (leaf 96210421866511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 54893079)) (leaf 35737953558581)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4473303)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4489629) (leaf 119311441764563)) (leaf 53332555767885)) (.fork (leaf 58022805) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 127008962797667)) (leaf 53778831)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 1262776220732490710621275799678)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4309357) (leaf 625)) (leaf 1148876064014398190837610709072)) (.fork (leaf 132506789388457) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 460154348287)) (leaf 114912724033613)) (.fork (.fork (leaf 54663675) (leaf 54843921)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1257824460501553204927940493436)) (leaf 445254361817)) (.fork (leaf 4391271) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 85214097530899)) (leaf 965653078595662189055595044870)) (.fork (leaf 48051224604) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4571571)) (leaf 473980461859)) (.fork (leaf 4555201) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 452637237995)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 53565813) (leaf 643)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 4424189) (leaf 57072417)) (leaf 51944013910)) (.fork (leaf 53332555767837) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 53332555735117)) (leaf 48934106603603)) (.fork (.fork (leaf 647) (leaf 62129722695761)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 58219437)) (leaf 123709890928845)) (.fork (leaf 56908557) (leaf 69825364353055))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 53689057392)) (leaf 53331750395977)) (.fork (.fork (leaf 623) (leaf 99517815234611)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4325757) (leaf 61029808201775)) (leaf 111610833232003)) (.fork (leaf 4538777) (leaf 64327672045637)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 466060649233)) (leaf 443509318355)) (.fork (leaf 1079557465668652625655670014100) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4506083) (leaf 4342101)) (leaf 67626341195803)) (.fork (leaf 70926889525345) (leaf 4260153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 17044242358287)) (leaf 52883652708)) (.fork (.fork (leaf 70926889525313) (leaf 35736342732825)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 26)) (leaf 140202833862815)) (.fork (leaf 69823216672815) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4309323)) (leaf 70925010313305)) (.fork (.fork (leaf 4227437) (leaf 931005867666333557036501762104)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4407727) (leaf 4260199)) (leaf 1109271653573455062324326301760)) (.fork (leaf 140204578824383) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 48933972287513)) (leaf 615)) (.fork (.fork (leaf 4374801) (leaf 29139004465157)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4506097) (leaf 62127843434573)) (leaf 4473241)) (.fork (leaf 58384693) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 48934106603545)) (leaf 98416693764227)) (.fork (.fork (leaf 140203907735727) (leaf 841863304062557166928214392852)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4538779) (leaf 30239724216359)) (leaf 671)) (.fork (leaf 841863304062539150880236142612) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 65428391780451)) (leaf 132507057627309)) (.fork (.fork (leaf 53332690051161) (leaf 4211031)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 109411541508227)) (leaf 4522491)) (.fork (leaf 123709890896077) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4260151)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4276505) (leaf 4243805)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 673482905652448238364382052364)) (leaf 103915996749877)) (.fork (leaf 101716972740661) (leaf 4440469))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 122610110881991)) (leaf 5014110)) (.fork (.fork (leaf 4473317) (leaf 66528305913909)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 4489713)) (leaf 55958169)) (.fork (leaf 76425118900227) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 708149458509379421723259224078)) (leaf 56171187)) (.fork (leaf 61029808365639) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4571585) (leaf 1247920940039705221737177874552)) (leaf 53582199)) (.fork (leaf 105015105871919) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 58384719)) (leaf 4342093)) (.fork (.fork (leaf 44535523156041) (leaf 1010224360840251973481320742936)) (leaf 4325655))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 65427989127267)) (leaf 45631544647683)) (.fork (leaf 4211071) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 137997233135739)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 44535388905489) (leaf 458677773053)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 53328528744465)) (leaf 58384743)) (.fork (leaf 655) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 96216999387271)) (leaf 66526426767385)) (.fork (.fork (leaf 58384665) (leaf 34637770743847)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4243787) (leaf 53286355050)) (leaf 58383297)) (.fork (leaf 631) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 95118293082253)) (leaf 57088803)) (.fork (leaf 1049843277800734667185862017064) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4424185) (leaf 34636696870927)) (leaf 139105067180253)) (.fork (leaf 101716973494325) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 123709890863261)) (leaf 72019286728707)) (.fork (.fork (leaf 67626206978075) (leaf 4440525)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1163730740281207899548793618518)) (leaf 629)) (.fork (leaf 4374813) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4522393)) (leaf 4227413)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 47832447000599)) (leaf 4456919))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 70927023808609)) (leaf 53332287332425)) (.fork (leaf 55073325) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 43433863553039)) (leaf 4301323)) (.fork (.fork (leaf 53330676293661) (leaf 4309321)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 55450203) (leaf 4538849)) (leaf 473443525411)) (.fork (leaf 132505178595533) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 55531042054213)) (leaf 846815667870933741150711365654)) (.fork (leaf 4571549) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 40132468775) (leaf 65427854876743)) (leaf 44535523156043)) (.fork (leaf 101716973658265) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 51132995575837)) (leaf 4424149)) (.fork (.fork (leaf 66526426882073) (leaf 121510330736797)) (leaf 4522465))) (.fork (.fork (.fork (leaf 601) (leaf 1049828770395719859609753681960)) (leaf 639)) (.fork (leaf 4325729) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 68725987057749)) (leaf 457066963705)) (.fork (.fork (leaf 123709622509781) (leaf 54499815)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4292989)) (leaf 56892171)) (.fork (leaf 96218744217647) (leaf 51129237069837))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 4342021)) (leaf 4522421)) (.fork (.fork (leaf 120407060602907) (leaf 18144022454287)) (leaf 56351433))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 123710025179345)) (leaf 4342043)) (.fork (leaf 4358441) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 4456951)) (leaf 44535388905541)) (.fork (.fork (leaf 34636696870935) (leaf 4506065)) (leaf 681))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 649)) (leaf 136901614280857)) (.fork (leaf 130) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 688339999733882083300511727622)) (leaf 69826572574767)) (.fork (.fork (leaf 118208171532423) (leaf 58039191)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 4571533) (leaf 4374837)) (leaf 4391289)) (.fork (leaf 31339638497305) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 100615985504407)) (leaf 52229017165851)) (.fork (.fork (leaf 135804653068499) (leaf 53975463)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4424089)) (leaf 61029942616163)) (.fork (leaf 861672762837928402911926845516) (leaf 51272843340))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4465183)) (leaf 139100905971885)) (.fork (.fork (leaf 51407077454) (leaf 118207768879239)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 4260137) (leaf 140202833862863)) (leaf 85214231765019)) (.fork (leaf 4506031) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4473305)) (leaf 70926620958785)) (.fork (leaf 4522451) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 55040553)) (leaf 31339772813337)) (.fork (leaf 57039645) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4211027)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 35738356211743) (leaf 68726792429613)) (leaf 119311307415701))) (.fork (.fork (.fork (leaf 4276485) (leaf 688339999733990172990103502854)) (leaf 4292939)) (.fork (leaf 4489725) (leaf 4260185)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309289)) (leaf 4506061)) (.fork (.fork (leaf 70927023349823) (leaf 85218258296859)) (leaf 4325717))) (.fork (.fork (.fork (leaf 56367819) (leaf 1178586625400023222798062420060)) (leaf 4456953)) (.fork (leaf 458543538941) (leaf 132506252353743))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 679)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 123709085573265) (leaf 836910939368709853920291733522)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4292893) (leaf 4522453)) (leaf 62128917192777)) (.fork (leaf 56630687948871) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 101717107974297)) (leaf 911196408632676376074215096368)) (.fork (leaf 4243795) (leaf 4235779))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 577)) (leaf 4440493)) (.fork (leaf 4473315) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 69825498701903)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 140202699514015)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4538837) (leaf 131403384938543)) (leaf 87421443301511)) (.fork (leaf 136904298930329) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 136904298930391)) (leaf 58384717)) (.fork (.fork (leaf 4587981) (leaf 86322065875085)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 43756789853) (leaf 140204578889967)) (leaf 18144022437905)) (.fork (leaf 48856629288) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1005271996146404661023355322390)) (leaf 99517413531813)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 51129505521691)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 14844950634499)) (leaf 56628003282983)) (.fork (leaf 105015642808479) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 1109252612881106658073752371264)) (leaf 58006419)) (.fork (leaf 139103322218653) (leaf 4358465))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 68727732084829)) (leaf 4227357)) (.fork (leaf 48933703852101) (leaf 4538761))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4407707)) (leaf 455456154355)) (.fork (.fork (leaf 136905372803241) (leaf 57219891)) (leaf 4301323))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 139105067032699)) (leaf 4342049)) (.fork (leaf 44535523123217) (leaf 713101823203226734181224775696)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 29139004497941)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 11545744547843)) (leaf 4276563))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 454113813233)) (leaf 42336097181701)) (.fork (leaf 85214097530891) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 70926084087873)) (leaf 139103053652125)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4374849)) (leaf 54335955))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 57990033)) (leaf 140200686117039)) (.fork (leaf 1158785629363652716749034520660) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 135804653068487)) (leaf 40669405231)) (.fork (.fork (leaf 464852542219) (leaf 4473257)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 827006209981051255601953849414)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4587985) (leaf 901291679798411096616602468428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 128108474425541)) (leaf 56531679)) (.fork (.fork (leaf 31339772813353) (leaf 693292363247137775041065943048)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4506029) (leaf 911196409186092210183895384112)) (leaf 4358525)) (.fork (leaf 4588017) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 92919001391241)) (leaf 46732801122309)) (.fork (.fork (leaf 4473239) (leaf 138003542139035)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4374809) (leaf 445120127705)) (leaf 599)) (.fork (leaf 83022322917507) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 693292364427837482149534138376)) (leaf 54303183)) (.fork (.fork (leaf 42334217707533) (leaf 4489631)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4489723) (leaf 4374835)) (leaf 653)) (.fork (leaf 69826572574823) (leaf 4456913)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 51132727140421)) (leaf 45501833335)) (.fork (leaf 51132995575877) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 49796268086) (leaf 58384737)) (leaf 4456945)) (.fork (leaf 4432411) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4243797)) (leaf 4538783)) (.fork (.fork (leaf 4440533) (leaf 4366867)) (leaf 4211047))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4588003)) (leaf 46843117578)) (.fork (leaf 66527500738601) (leaf 62129856897103)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1158785629216065251710269030484)) (leaf 4407731)) (.fork (.fork (leaf 58203051) (leaf 871577492225609516479219892256)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 851768033450251791294591041560)) (leaf 841863303177095435342177665044)) (.fork (leaf 53959077) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 62127843434569)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 70927023824991)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 118209782145159)) (leaf 105015105904687)) (.fork (leaf 121509793800269) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1238016210762704572061983604852)) (leaf 105015105675311)) (.fork (leaf 44) (leaf 55777923))) (.fork (.fork (.fork (leaf 58384741) (leaf 56875785)) (leaf 4473301)) (.fork (leaf 4276533) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 53328528793617)) (leaf 4210967)) (.fork (.fork (leaf 123709622493337) (leaf 57629541)) (leaf 4243739))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 57730333745221)) (leaf 53330676293649)) (.fork (leaf 120406926319643) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 140200686117023)) (leaf 4440531)) (.fork (.fork (leaf 57662313) (leaf 55531042086981)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 48933166964805)) (leaf 4210991)) (.fork (leaf 64327403610181) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 42951385169)) (leaf 4227353)) (.fork (.fork (leaf 4358513) (leaf 87421711769627)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4325753)) (leaf 861672762837928402911926845468)) (.fork (leaf 62127843385361) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 451026428647)) (leaf 4587989)) (.fork (leaf 4374789) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 4407791) (leaf 134705544192197)) (leaf 87421577486363)) (.fork (leaf 665) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c461f4cfb857a30fa67cc801187d33de395861c99eb1cac3d14cf3987e119c34a4cf1987e029c34a4be997d230fa677c5c7187d33b61088c3e99d70fec61f4ce9805230fa673ca9d187d33963a28c3e99c70e6461f4ce191ae30fa66fc56d187d33760da8c3e99b70bcc61f4cd9987e20d46204cd7987e040c6204cd5987e16ac6204cd3987e07dc6204cd1987e0f6c6204ccf987e004c6204ccd987e1d4c6204ccb987e0e946204cc9987e23846204cc7987e15f46204cc5987e1f7c34a4cc3987e11dc34a4cc18e56021a65fca01187d32f63518c3e99770bc461f4cb98e562a9265bc72b009132d63be8c40996710646204cb1809a3102657ca6b188132b63888c4099570d846204ca9988200bc16f4b3f967e3102653cc410e960b7a652ca351881328e3728c4099430c9c6204c9f9102310264ec5091881326e0a28c40993325946204c978bce310264ac22f1881324e2098c40992330fc3ac8c40991f30fc1d58c40991b23946204c8b9882160461f4c899882071461f4c879882202461f4c85987e128c6204c839882035c61f4c819882290c61f4c7f98821bb461f4c7d98820cd461f4c7b988229cc61f4c7998820ad416f4c7798821fec16f4b299652310263acc4105a230fa639c4af188131c606f8c4098df292c6204c6d8de63102635c343188131a64478c4098cf1cac1024c6594661b8c0754c638faa250446a84870101318643c82ec98bf004462ec3c10a9530e661c85d3064131664278c41167e310a5e4cc4d189615d446e8a39019217ac5348bc898b7256c378858718ae17c424e8c5b18722ff46278355095a0c841d985d3057e05340c48c5898b70c4c201832098b31adc6284c5797fa18dc6294c558c6e2ffc629c84518a32d242054c4f986a2a345bc8b77053e069439c8c3a989b1ba4625c23318932b5c56a8b95172e147c52686af06ba1ef2623c31308061272622c68b15ee0b4a621c27b00cd30fe5028c3e98831aa461fc7d708d52f265e48af715fe0b4c5e18a4c97931a2c5e08bc905a62be45264c3d890a2dd43f54c3b890a308c3f54c39944e30de4d98c35951a0e12619c38b0b3930c6466859c985f06a42ce4c2d936e1672615c5db0b3930a612f859c984f167417181e0984b167448781e0984716741e681e0984317f434a4c1f848a1a5260ec78d0d29306e21586949833017434a4c1794fa1a5260ac2251039304e020881c9823299440e4c0f914a2072606c5351039302e4ff881c98131a8440e4c07905e2072602c4c91039300e07e881c98031d9c40e4bff903a038c25c4bfd903a294425c4bfb903a224c25c4bf98b3a07f40784bf78b3a0f840784bf58b3a005c0784bf38b3a2abc0784bf1903a20a41e34bef903a130c1e34bed903a03dc1e34beb903a24641e34be9943a1a525f3c4050d292f9634a803905bd2f8e34a86ff05bd2f8634a825d05bd2f7e34a879d05bd2f7634a807305bd2f6e1e380af10392f661e386cf10392f5e31a80f097ab0a0c0784bd387ca03c25e8cab701e12f3e25580f0979b03c419f890a979703c428c890a979303c42ff890a978f03c4123890a978b03c4216890a978703c402f890a978303c453f890a977f03c441883c6977b03c426583c6977703c407f83c6977303c449083c6976f1d3434a4bb5873a1a525d9c8db0d292ec61e3857301e12ebe1e381bb01e12eb61e3866901e12eae49583c6975316d41e34ba780320f1a5d2cab1078d2e8e3ad83c697430ebc1e34b9f91d20f1a5cec3c702aa00025cdc3c700b200025ccc3c714ea00025cbc3c70e3600025cac3c706d600025c9c50103c12e4652f81e0971f1c0c0f04b8d86a207825c5c07b03c12e264fb81e0970f1a6c0f04b8585d207825c1c82503c12e0626081e096ff0784564859c96fb07843b8859c96f70ef40f04b7983c20b542ce4b7783c229542ce4b7583c2226c2ce4b7388c20b7a5b8c09f05bd2dbe50b82de96db1afc16f4b6b86060b7a5b4c85105bd2d9e03f84b896cb27ec25c4b638d3e12e25b0c2eb09712d7e41584b896bb131425c4b5b81f212e25acc91b09712d5e2d384b896ab163425c4b53839e12e25a8c9e309712d3e34484b8969b12e44bc881c969712e4301881c969312e4234881c968f07840a7890a968b07844b6890a968707842f9890a9683078411d890a967f2a8c16f4b3d85be01dc34a4b3b8d320b7a59cc2df05ca1a5259bc2df10421a5259ac2df097a1a52599c2df01e61a52598c2df12221a52597c2df158a1a52596c2df0eda1a52595c2df01d21a52594c49505bd2c9e0e3890a964b276c4854b238cfa242a590c2c712152c7e405890a963b129c4854b1b81b6242a58cca4712152c5e377890a962b1e1c4854b13884a242a588ca7712152c3e38e890a961b0db44854b0b92161f340784b09921602740784b07921628540784b058d7a242a581c90b023a03c2580c90b0b8603c257fc90b004a03c257ec90b152e03c257dc90b071e03c257cc90b11a603c257bc90b0ace03c257ac90b0a360002579c90b02be0002578c90b12ee0002577c2df06b21a52576c17d05bd2bae4c882de95d3189c16f4ae784de0b7a572c7af05bd2b8e22282de95c30004044890a95bf0fa40004add803a000256dca8f00012b6600085d5078d2b5e000843b078d2b560008071078d2b4e00089f1078d) (q (ReplayFast.packedGroup 6 0xecc06e8249032e0c14013866112c221e43f682ed0e86315c629c4eb0b0e191c378842e9a7b34f47268d3e97ff2e745ff8c5105da0ecc09e87ed0e8613ac323842f0de212b42c383551b56314a741c7c308613a062f1826c9cff2d2c6868c771512059c51489350ec6319c64588f898770e7c5e58bc714721fe43a78c44989f13dc5a08b4516ee2de46278c3b0da20b7405e8caf03c936be6d7864e9b2334345948d909cfb343459482231946095273dcb6b07e6043273ccbe91a2623da6a0cc4f1a820c8273bcbe91a26278261ec06b190e230a61acc27184a0a7c61a8d39187939d6682813f107e22f26d3c1011b4d39ce6ce891c9ce314441ec4e6f989615d42798b9903a135366a689069cdb22bc6b14e6b80ca23c431c4c43967e344c64f84e7188539a625a8cd313d5398e6898ca71cc5399e3ed84d69ccb21bc34e81389aaf346c6ab4e63925a32743024e61931e20b272fc29f0da139765f486869cb70ac44e18743027a13ac176864718b610ba72cc3391582300272bc1471c2139565f488bf0399394e68388769ca306745114e4f9a262fa447b4dc187822412630c3551b8e09240cb8305004e19844b08c610fda316c6e04e4d9846311e2428c470641392e56a8dde9c9310c4723c7c3068936266c489049c8b0fbc1b24e4383363882720cd87001538fe2798d370d1538f662e8abc9c77066c7108abd094a2b3c32a8d629c73183c1704dab92b617c46d5849c9b9712c46e583b69c6f1fb409e4e3587de030a6d5cc271b562dd43f583211a7238ce201829f062538c66598aca9c5f13dc23c8657119230f2716cd19048538ae3ea811e9c5309b42f18b9b05d9389e16586389c4b0c540048b7a9c4724cc2c34e2197d2344c47b4e1f9c0212742f8895a9c3b34841e54c5197fe36846284e1b9a422b2a70ccaa901a1385e2c181ea9c2b14e44164e099a621c247044e139a661f72708c64710a6099a6e7cdcf12b5383e48e88330b21383605e8485186a1b42705c7b119b5382632d892e9c0f31542c34e0589ee1fac701c8c908f138062ad829f0626100c1904df389b637cc31b4df19a7a18dc26d83b30de212b42c38355126637c43e34d9d8b5236726cdc1d51b3537166e2801a987330e43394d45853235126e3cdc7059d36866d086b69877156c61d4deb9bd6253a6ffca3f15520c826b5cd6b0f5a178c5cd82ec9bfb0bb42f187ac9bf70f042ef4df999d61b044838df7917637d628880029b771d0c6dd4df38642256c2018dce9be33094242832112b6195c3c084f7155228fa6f7c8d5090d37b62a688529bd71fac6f4c8c90fc1379e0b183c89bcb32f468180a3069e299c5f8cd1f17e135ae6b58d449bc7133c325822c9bc313dc61dc4790cae232461d4ddf9a321e2a6eec3c1142532e65d68cb89a7b34f41904ddb9a7a0c826ecc80310e5375e186874e9bab05d4040854d056213ac3a14dab9b560c826e9c54d09d535b63a18dba9aeb35146ba8c491ada20426e8c7810f8d373e24e85f09ad335a44f34dcd99e6254a6b6cd631ada0eda6b1ccc31ac5372e0b28069135d31066878c409b93348c0984c3f94922a02620c44d0f6e31040a88c3e9b8f2ae46e2c2fd1b4306246d08c39057d370e3a187ec9b6336c43274dc18e8636fe2178dbd8c8e13aa6ddc2b1010136e62018c37017936de2c187229b6b297466c87009b67204c44a4db180d224740b288330b2212c26d7c4b102ca01a26d6c3ef031536ae6128485188f256c61a8c470be135ae6b5829897e32efc5f88bf703cd36a608a89de9b4f279c6d2c7d901ce18245434da3908a161a6d0c14d12b5367e69884d69b3b1a346cdca5304a61cc42378d449b3305d404089a9090e250446a4d979a4a20ec503867a9b2b160c0f14d9398ee343464d8d9195122d743054d8f9a1a15dc64d860a9b1b353c3b04d8b8b1e18843e84d7d881235f26c4c3c112d5361e288814a9b0b330c0ee4d83852a360648e81ef106623fa6bfcb7d087935f61e280ef00d62d940504d7b8b322e8c16d4d7995c634141bf8d7783322c641494d75947215d42798d738fb2247454381010c12279c0734bc995aa247408089e701ce182454387d909e62f2431586af1ae32e5428f4d6f8bd61fe41694d6d853235ae543860901ce279c6b4c101123935366a68ace9acf35744b54d6587a6058c4bd4d6399d6241a6b0cca705f2213c2194d599a2635626afc655120d35761e08ace9ab7219c51d4d59833623da6abc2f50ffd35561f784709aa727641e94d51984208d26a7c867043d35361e080109a972b3c6a4c3c11579351e51c85ea989b312c2ba84f3173207426a2cd45129206f46264d4597320742629c63718a5350e2428321186a350618984029a7f34e43f54d3d853e0c4c201849d0be2256a69dc4f70cae121269cca8d0e7130d661a81a4986f30dc0584d3791ba3132625c0c9189531264b48c489a6b1b1c1844d3390ae13ba698c123128534be2e582149a5b0ffc0164d2b95421d22694c39b11b1349e2b781b69a4b271c3324d2385661fc2690c48d0189347e51986e29a3b0c9443f4d1b8a0e050a68cc4110089345e1ad88a89a2b14ec0bf4d13932618a2688c2730f69343e225808c9a1b041c4924d0b8b5e07ea684caad0ead341e1d488e29a0b275c33c4d038af230fa680c1c1187d33fe4e88c3e99fb) (ReplayFast.packedGroup 6 0x35da73dcd311cf538c66908e309eeb348c27d4f739a4621927b8cd230bb13dbe69080049edb349406c4f6b9a6210727b4cd09145d3d9e69282c49ecb34945224f639a5a13a27b0cd0511f93d7e68e81d69ebb323c0634f5b9a4a150a7accd250c753d5e692899e9eab34941424f539a4a06327a8cb0911693d3e68288bc9e9b343c4b14f4b9a1e17927a4cd0910dd3d1e69a85549e8b34842964f4399e208027a0cd3510313cfe690889e9e7b34840b84f3b9a420d3a79ccd2b0e5d3cde68484649e6b34240514f339a4624ea798cd2307e13cbe68486c09e5b2b642694f2b9a6a2a2a794cb4d0f492f6e5ed80d29e4f343c13a4f259a1e0602791cd350d213c8669a80ec9e3f349433d4f1d9a562a7a78dcd0902713c66684831c9e2f34ac1094f159a561722789cd2b07f93c4669081e49e1f34d41be4f0d9a6a1cd2785cc9111bd346e68d849a9e1334c40864f079a6216e2782cd2b0e8d3c0e695802a9e0334141494eff9a3a164a77ecd3110813bee5a588f89df334144d54ef7961223aa77acd050c913bce68281989de32dfc4364eef9a3a2402776cd1b019d3b8668d866e9dd7346c4e74e5b9a360aea6cdcd1b0ffd316e66280849c532dfc5494e6f994e39ba722cbf31a4e265a721cb090a6e339c236819b1c8622d472283b49d632fa47584c5597ea34a43fa4c459a263112750cb3f1d41313e6908c4e9d1334347444e2199ce388272ecd131cb938261b78e089ac734346b14c599a2631626dacd211b6939a669a8e689be7342474f4cc197723302633cc7718cd35fe6548d7e987b34d461e4e879a123a1a773cd21121a322c2cf4c579a6224ba6accbe91ab139f62bb8e7c9877339c7214c378aae298c0504ebd9a422d045a283b918e6167a774cbe919ce3ac25e4c175135225026b5c5110ca12c7e5b689e50fb6115a61acd2113ca13845654e6f9a26019c14b86049db3343c43e4ebf9b4e1eb42f18ebe9abf330c68682791abd3b5e580825b00de31ac76b8ed91cca232c180884b1cde30d458f816d1b8a12b4217864709d61d0c04082b11ad609e46c883b6963f2c7c5e487ad1dd23714256842f0c8e13ac3a182b101013ba62f18ebe986b30d41aa875f1b4e1bc43d6842f1dd2191c275874305620202737cd7114b23b7456b8e6f163e18ac5e487ad1d7a074461b8bcd123a3ba45268a690bd630ec186864f00d2059425885911066189462b8080986f296476e8e6f163e2f2475e8b0106aa2e6c61b8ee7010130de4c7882d17921eb417685e3186e33a45f48ba31d620f4c00581630a221fdc00181f3196e330c686859913822a646004c37817a30dc6f983b3095a10bc32384eb0e860ac40404d499a92241275ec7ad16023af42f18c51085e191c275874305620202628cc5107661bc4256858706aa36ac62a4bc997922e640e84e6f807e2bdc737816d1c522c045e38355123a33c462d8349007d316e3d380811da63b046e383f9090e0ac454d84eb0c8e10bc3008c5b095a14cc17683b30bc637cc3d68c371ad6040405e8d9b174209e45d18ce9076e3ac475b8abd03de0f0414a83110fde1792714c82d1b3a3b54714891d16022f1c1aa80810562396c3a1898f09d6040432389e7085e039c256860907662a1c13c84db0c6e256c2f8849d1c0205b46a28d91076d39be1698e6f0fb22a1c30480e713ce3bac7708ee89dd71eb4080891c9dd3178c5cd82ec9dcf3b5472d82289dcb2af4771c3c10fdd315e76a82b10e8613ac323842f0de2161c4e18e5b027a0bb46d58c569dc33b4c1a480810f4e3b7e1fc82b09dbb25147314edb8a6625043c787d49db331dc575800d18cd3b5e085811902712c7e12d8c6b0dea16dc5178b1f0f361bd457188bc9ae31abc56a8d709ca3204c44a84351ca13b560138ed3860a3b460cb8ec78492371e6e380dd076630d66f98313186a136c76386369b3b367448e4ecf876612b26d3c91d1b4e3132761cec30e2a256a761ca0f1d853b363928ecb814a3b262e28c618ad639ce36f8ec19d82110c7394e8582f63b167628e851a7a3182763cd3d06a93b166d58e849d870f9c342815d0e4a02942e2856b0dbe3afc48e8d9d081e110a760c40f17360bb275fcb9b05d93af65ce82ec9d77343c18589949d73197415088971d6f343459489cb192a182a75acd3505b13ace65783010aa93ac668986869d5f346c2e74ead90b619546a6cd0d198634146a688fc9d571a941dd4ea9967205b40378c771b2232146334d3d96f22ddc69e4ea795ae2b54393831505122c126edcd0f1329312e62582d29a7334241474e99969631dc6438e98988b329c092824e9a6f34d42aa8b590e6935d65cd82ed0bc61eb46848b9903a235ac6ba8999076d31365cc81d117962f1c2798c4d1a6e3112747c42709ad314e65388d1084e21041278e479c8e11525ffcb9d05da2ffc09e8b7716f21fb46298c551d1e1fac69c8dda98a7314c3a14ea58202366a751cd35191632145454ea1960e0902733ca631ccd3a7e3e98cd114353a765a38b4116da163c2a04e9b94d218aa74cc8f9190a07b4633855d05fd3a5e514879f16753a564be8525062a11ec1448891049e019c58d8b0f16093a4e30785249d23149430788909d1f393462a4e8d911a2a02745c7d512813a2659482549b7336e41904e878a06321436c4e6d9a1a39b2742c63709b6))) (q (ReplayFast.packedGroup 6 0x13647a14e9f9a121eec29b8e9e9d6732947594e9d8fb62bac74e4e559a2639526c7cb291b1d394e5dd8e52a1c734cc0d04bed9a2e2fb40d850e19652343421b50df965234343ca4d619a26358286ecd1712b9436e68a80fa9bbf2d1c6ef4e2d968e38b286ccb411a4e15fa86bcb411a4e070a86acb411a4e2752869cb411a4e0e9a578cd0715e2245a868cd0715e2209a867cca71a26019a866cca71a2610ca865cb291a1a2a22864cb291a1a182a863cca71a26093a862cca71a26181268fcd1f17ee1682861cd1317d2162a860cd1317d2278285fcd11049942f66898be9039942ee69783e2a17334a45fa8666a16f34a45fa848ea16b330c68689069b0b34346c250b3998634344f64d7b9a1a330c6bd50b19a1a330c16d50af9a1a330c2cc50ad9a4e2fcc13b50ab9a4e2fcc0c14d1997e6349c3dc4bef97de34645fc880ca1532fbc68c8bf90591429e68f8af514ad32e657785110b9a32e2852caef0b4a049c65c4cc198ea219c3d58cc0a14731d44c68cc097d72bbc10c8cb898cb2bd46324cf59a2a2fac67a4cf79a2a2fac67b4e4b968e392a850cb3d0f86064c3e7509f967a287c2a487cea13b2cf430c86410f9d426e59e89a50f9d426659e828b0f9d425e648860f029208da84acc91110608da62dcb4b0a22188c62d509396960f041358c5aa1232d2c43387a918b5423e5a5817918b53a1648e81ef1d0a1a943b54ea5923a3a940f74eab923a3a147554db3876e36cc21a85529a8b0edc6a280e70c11375e0e88dd70d1538fe71f81d09ca339440e8508d83a20c341cf508b83a213cc2ba4ec385a62044335850c98930b4c40887f9189137a61908485017a1fac6f48ec3025a15ea761c8851d8538661908e1910e538ce71983209b3b0c841d183309d9f102c01f884511e5368620583551b423b3a71bc40b007e36843af4da39b46102a6d4cda908153b2e1aa85331d9629240304dc586aa00fc6e284ac9c570d5426d8ece987f30fc1aa4ecd9d9a0d041aa4ded82ea099c7638dec9d933b2414881749ba705d47638dd29da33b44361826698c3099c7158c609da70bb43d38ed307f238da76ac2ed01023b544e1813c9d030bb44168e811b39370e1768dc302794226019868aa10f121405e865710c537ae6f584849c0702f43f58e0310c5397e72f80bc9b8f371c3008532a10b1e3c2994edf8f4e02047698edea1071e9c0408ec11536121a840c7a7153602fa739ce73072e1e9a6f7c0811bde3b0261cc95b10e630e42f84dd19ba2256a83fc95b00a2026283ec03f09b61d7a762c03f126623ca70acec51c292cee3e186151675319e3e184dd18cd41ee3e1888aa0f31f0c22050778f86115283ac7c3009d41ce3e18a7aa0e31f0c44b4c8d8c1e0f7c646506f8c1e045c633506d8c1e0962835c60f14e141a6307868ea0cf183c39050658c1e020a831c60f0555418630782649853058c44e8c289c17058c7054be782c613e45f3505f82c62b3282ec1630cc5300628881f31801416e288812f17cd3cb62888a091e5941662888110a0af144432250558a222b1a829c51111d9414628883f4a09f144401d504d8a220d9a825c511092141262888496a08f0f041eb8c0099b70f040458cdaa08b0f041c050438782239a820c3c1104540fe1e08a60a07b0f04157503b81c227247ae503981c2249c6464b0581c222e45824ea181c20cec750503781c20bfc633503581c2293a819c0e10df140c607081aea05f03841254ef1943e1f947784b7b943e24545bd502d943e228c794502b943e16c46465029943e260c59d4d7f943e14bc6bf5027943e1512812ca1f04fd408e50f8168a043287c37b501f943e0d1a80ec5a504e2336a5e7c5a50b0a2f3a80dc5a5138938a61f780211c5140661f7861318513d461f783651ea1405e1f7880f179d40561f7883d1e59404e1f78558a0230fbc0ff500f87de06e2806c3ef0e81402e1f7851ca0131b5c18d8ef0a00f1b5c30f8f289def1b5c1d88ef6a00b1b5c1448b04a0071b5c51550018dae0e827ffc6d712e93ff636b86dc9ff71b5c21f4ff98dae205a7fbc6d70a793fd636b85be9fe718641e88b7a9fe3186400a8c8c9fdf186431f8b049fdb18641318d7e9fd718644b88ea09fd3186449a8c669fcf18645554fe58c32207a7f1c61905ad3f8630c87129fbf18640ad4fdd8c3227f27edc8110926143274dc811147231226b8ca4d0dea3a6c6b84fd990ce26046144fd790ce003c6004fd590ce280c66d4fd390ce175c5f34fd190ce0b345e74fcf90ce22b27e6c867097d3f2e43381c89f93219c3834fc785523bc27e2c47d1de13f0e5688ef09f8322846bf4fbf930e35fa7dec1731afd3eee3bc8d7e9f7303d45bd4fb783d22dea7dac5a316f53ece1a98f289f63262c7944faf8b363ca27d6c34b19193eae1308b3a9f5314a459d4fa782ae3a827d2c5151d413e8e4448ea09f4317dc7504f9f8c223a827cec9a316093e6e0c88b049f33151c5824f97908e319a7cac06f18cd3e4e2de8e289f23138c7144f8f82de30a27c6c34d18513e2e2958c289f13247c6004f87888e336a7c2c95117cd3e0e20f8f509f0329bc7a84f7f83962f3a7bec683179d3dee4ee8bce9ef302447964f778406277a74cc8d5017d35165438d449cff3a6473f4d8b8436362a61accaf186939966848e649d6734d47594d779a0a) (q (ReplayFast.packedGroup 6 0x3732928cf510769493e6ef90a7249b41a428b524b9aa643a27ddc6eb16e62a547dd524985ea346a7ddccab1f7548ee655923aa48f3a64922c23f1791490e68090eea483489c6c0521795da485a91fd177016a431291eccaf16da128491dc73f1f7548e6484816d1b3e0a9486f52378336430277ace991a3a2304708887b1de948d670b8f4319a23ac2919cca51e3548c6862922f93723d3a916cae705363c02915cce51d6148a675890c119ca360c913ceb71b95489609f8f4ea447385c758522181aa2dac7dd521f8aca0fcc8f0521d82c240843628f1d1e0a1a9c3758e24a437327486752198ec2430a90bcc71100e3e7a90ac5131c35484e5a18b411e2d484670884f51ad9483e63491e8a41b0b2c7b5520ba186352c8e24ee59dca3d2a904cc6b240f2bac8e75205841e4712901c8d104164782900cc851f2947fe2b283f3127a44928fec7891e1147ee5b68d9ea3f3226484051f7894232cc7dd51f596e63eea8f3ca59184e30948f191e6a3e7309c6128e3323da350a8f8cdd715ee45ca8f7ce0d1cbe47b65ba8d3ea3d72a9c7618fdb15ee42228f4caed14823e7a8f3d0cd23c6296409290cf1a7e321c6428d3b01aa3e7c59c8fbaa3cb251486651e38b820e348f0cd3f1a75477e0b68e9323b6224486751dd96da1e246cf51db8ab617041c68de0a3b3165c79051d798d6473a8ead08d1c1e36ba8e9c2f50f12346a8e8c13f1df1473e2c78f94a39b31ec87f4bfda1f22b0c7b0514b97fa452a8e5cb491b4547267b491c7a0c622428e2c29d215d470e60f807d18b5470665090e09c9b393431b51bf9a7a18da8ded1a91b9546ee67690aea3731e6c7d488691de546de88f8dcaa36b37f46b451b38d963d828d8c54f218546be31b8dcf1c02242460b9141187146b657e8b011bae312a8d5c401218d46a670a8e0ea34f2f2c80c4bdb98f60f041608bdaa34b30947bd51a39732422c71f8e9b1782282c62551a18de22d246d08da31b5618da8cfc32d1a7d467613c89991fb635c28becdef1d161bc461f842f1d7e36f46b64d999bae312a6ead08b1c7e2f046254ec79d8e07c43b28dd49d833b04006858f1b31318e6318ec0a337303c0b58a2d21c5465e38581a3133233ac8c98377232d46666fe8e8115ae2e648cc8d691b4946665718dfd211646648458ae31bfa466c845913515c631dc6538af708a231bc71f917d0f222a0c8108feb219a049409a902917162dea8bec46d18de114432a8d0d15c631dc6538f4f1e0226e42b187e310d243340b083450a42224481a8c6716763f9c7f5906316a62e2c85087371566434c481877322fe3a6c67589991aea14dc8be83c31a2e38d48ce91071c4a19b47d9519d9fe2324c75283771e9634cc7d9519b98962f0471f84d5128a04fc86683451d063d3a8ccd19915c613544a2813f219a46141a251999c7e2f0462584511ad2351464d90cf068a41c48c451979ac6332c1e191959c6a3b628c9c65519d6266485a8df71a7144de8469136a323418c78d8c8d077e462a8c7cc9b219145ee8bd8d62a31b37fc6e8518b87ee436a8c4ce83230f43243f18f4ea30b3a0c7a751839966454a8c0cbc91bdd3c4e3538f12a2ff327478d517d9aea14dc8bdd015078545e67a787e322ef326c8645175976e43e28b9d08d1add45c65b68fa8a2df36f474c908122da45645e4516d9b7a3a64840800d179145968469164a2d733b46bd51699c7e422c57b8c4aa2cb31248b28e9aa2cf33b46af516595ee375a766ce8d1d9a3a2c74c8ebea2c7256487b516194f21c2477e515f94b22dcc375853f1f76321c867515d8cee35fa8adccb521ed45665758c731f29455e4038aed08ad31463788c511a7a381a717c55b1c5d45565a48e36a2a73dbc71884b3214d45466b48da4a29737448a5514f94b2156c81a8d3b1cbe008c6558fc0a29b2d246d1514b969236a28a4d0250835451e6e89145a21a37fa8a1d081228329e4733513f973242345808afd226d44f6681807d0b663cf289dcb471682445c840513996822d0c78b877b1e2944de74d8c491782375a89acb01226a2bf45e08c4b1732422a89acb991c7d44ce5cd8dfca26332ec797512f97362e647eb5123a246350a896cafd18962c045cd8b991b86375c895c6251b6144a65808e9b1bae2e6c6d78dc3223d449e5bc8b77224b397c7069123984634fa888d1111bad35c65cb8d70a24342246244bff97fe447e3128e0ea23b3b9c6e9511b89e214dc7b08c5f1a71446667290b4a22f061c59c899ca22b339414e8295222742d46a58e78a22342345e08d6ea21f1ae45a08b431e2a1b14183902320e630f45b28642a21b2de45bb855b1bc12c0e5808b031ae2351c5cc8dd69bcb34846848de49bf334346618df8a21718b46828e631c9222f271dcd0d19ca38ea884cca71a2610043024e679a622db4733510798f6183c3c18718a20b31ec070896f0e31440e63d8a1f0bea1c62880c5a513a62f6a7a1cb070b4a0bec7a150ff87de127c5ed4efb98f61b5c02a871898f331e430c87631df543f663d861908461c626e6cb7d10ce13f46e64f0b90ce1d4478550fb90ce20145ed50f9960e219c4988f42a1ef31e40ef8efaa1eb31ec11e8718a1e72df40998dcca1e32df418b8dcca1df2df40598dcca1db2df436a8dcca1d719d45ed50e9960e210c7a150e7960e044c7a150e5960e) (ReplayFast.packedGroup 6 0x41948a892f9176e4b043dd885b1ec207d46a98ee8a0cb37f495e8e811d7e4afc8a892f9187e32ec5db92c10f76216c9638bfd1ec24bcc6938a0700223b2462e906522a2326c56a8ad7257e4c846708ea50802272c75b897d02ce407c7498ff7200a224497090c70ef62c5c7928c4118fe10847f28a071d9231cc7aa5321940e3b246398c9b19764afc69c8d070e163a9420089cb1d6e25f40b3901f1d263fdc7f2842111223c9462092e1218e31fc3bd8f54a6374c6c7b0531f99363adc7489108a63b2e64987531b9ce2339c0058e78a2a734ec0118e5ea4b34964005506598e6326c56a8ad722a24afc65383b920ca3384752840113963adc4be81671d263fdc7fc90051fca3fa44488e9525c22c5c7928c4118fe2e348a98e24a0cb326c65d91311a723494683870b1d4a10044e58eb712fa059c7fb8fe51e4a31fc70d53019bfa2e6497bd2f71d354bf696b92fd17324c3a97ed2d7173237f497e92bd1d7e4afc8be915125fe4bcc5718cbb257e30fc67393011ad2369471f8b1d16362c5c8328ae3176e32ec87c8a071d9231cc9748a831a3a35da832c1950ec239e414a8ea51d6e272c64a897d02ce407c7fb8ff920061e447928d7718fa4ba47f48ec918ca0fdc32f8f751d96063c5338f36a6032b8c8a88bb715aa2b5c95f930121f21d8473c82951d4a3adc4be901f200a1e44912509b96a62e2c199873721b6419484d531997423cda98bcae51e9e3c0443488c5262b31bc63b8b3f1fce3fac9748e9726272e2c86953119b5a18e2987caf71bfa4b92986c577007a437a985cbb7089e30845f390e8a6131c2c96e530798e64ba27aacff91a4e281c76481bf09323d548538f10a60b339c14a870b1cf24c0e71e8d38a6032b8c5038ec918e60ee49748c67150648947cd52ff99ce195497a8d5d157a397297ed2fd1bfa4afc8be50fb98f643ea8a8d15125994bf66fe8ebf257a4afc61f8e811bfa4bf45718b99231e135497252fda5e6266432a8d631bea19546758ebf172e2e5445d8f7b176e26646b18de719762b8c68e90e92262281c6928ec918e60ee4974837114322d6c14652fb9ae64b3297ccd4725ef454484552eb93324b9e32a8d62a5eb26646b152e59ae638fa979cd691a894b5663992f187723e5296bcdfd25ae4bc46b48da525aa37f497992e51bfa4af497a8c3b157a31746738ae51d7e4afc61f853718de4b9c1c18ba31d4a34e475b8cbd02ce4ba476452e7833630ec67383b5157a31747718e431c2e31bc29b8ae5257e30fc97387911506407c7f48eb707723a9476492dd1e96333461791a718424baa973cc6f15ca30fc68e8ef310f61f8c63083291d96178497352f5a5ca37f46b48e3b1a894bce95f917ca5e32f0496692bb1b494bbe65e823f1e5d4bb65f88f44a5d71ab487752e987723fa2973d0df02ce407c7f4805b07723b2465e81771e6e349405052b790f64ada972cdfd257e45f4740845115ca463c8cc8e811bfa35a46a2845125be4b848cb8ea4a31f45e44dc80b51e9e463c7498062a5c706b470252e19926442296fcc6f15ca0d142908e8318ce3f9c7f58f0107722e1446290d2a5bb0e0c76c4e3b933238ea8bccae3193643141a290711d0645e26fbc9990a6e19546fb8df2a5a331cc96852db86563ce296ccc3f1a52051c2f48c611d9621ec18782691dc14b5e6fe92c325ae35a46d292d51bfa4af45da86cb1d7e4afc3dd8f6103ea354c61d8e8122fa1b2c3dd8f61002231746b492c71a8a317c29b8ae918de326c69292bf187e4b447648cbd031e34e47658ce11d4a3adc80f805b02ee178468e80a0a5af2f0496692bb1b494b5674d8b9921154b4e70082dd1c3632bc6dc4f0b9e163f52968c3b91fd2059c6c852cf973244da966cc4b1732422a93acceb24e94b2e86292c98ef6431a963c7bb19d63ab2962cc8f1936357c6e54c5f8f763a7c62f8f60a58737f49608d471ad236945cc908aa5832b5c6b852bf9ae644d295ec6f1085e36f473990811d163afc61f91351b4a37f46b452bb9bfa35a295cc04719b232f472290eea56f0c3c779523982da1e6c91c90df16724ad63f18ef2a2b300348ac52b39a3a1e5c958ce11255f21ec77952ad8ac63bca955c87116e243da954cb730942115a953c3331f3d4a962ad8e7b18ae34ec2b28c231c094a8e3f18faea54341b47a3529f915e42c294ed0251e114a6e3758cab152a3fb294ccee704d2429a94bca211ded4a562f08e889cff1b6c73f52939942120c865525b99ba496a948caeb1f514a3e65090c8a51b03043d981591a354a2e65187e921954a2604d8f1aa50f284478d528598ce3e92941d0f90eed4a062b283f31c4949fe2b284271e1148a69148da4a4fb492c774527b990632047d4527999663fb293bcc83024a04d474b8b8b1c4949d64578d4c9b3721ec3c48d9aa4e713b478252059b4a323c64f8c931936397c6c092051b9549c657690cf219a321c64281251d423e84712926f96e63f02935c791150640849358feaa4db40847d1526b990a433a8aec67715da321c642915d1f4549a664e90c49bc3156c10588d11bc1499e2ad90cf1cde082c6f052658416234471252639122418c78c4df79bee358a930cb73229d497e6758f2ea24738cc1c685c12245497664d8e6ea4b70a5473c52119b7a484474c52599ce23d8292bcc5d2261495660c925399f2)))) (q (q (ReplayFast.packedGroup 6 0x89c2f48f50a31311b42068f510a163f629a7ce99226a36942178dbd269e066c6c1912d1d6e2f0c80f8b030f222b8c68e8f00a69f3284580934f178245cc9608ae308da46245718ca118d62b4c745842f1ed23c6c68389f9210a461480f87911e9e21ec7088329268d4d3e6508b01085e36f48968bc316062b8c8c48ae3194231ac5698f691e3627e48c2901f0f223474780534d95c63c041fb8fe8a69717a49a3524b976e3a2c7468a1110963b145e4883b1c9e32fc9255349994205b46c85347a4a2393a8c4c9bd0cba407c8c4532d98d610bc6de8bc7179631346258e0f1b5e372c6eb9173258240b457187911506018c80f8fe920c64cb46b64ecba57e30fc6b98c4c98c309e45da8eaca1732af473c51d38d9a474a816cae3027e16dc7a7533f95c6489296bd2d7267e2e648164afb94224b6298acd4f1e79331e5698a0b193a31a457b917f1ed227e44258a1115e24d0c3d05333993a47247b480b5137a407c864523f8f36096c7ca931d9e020fdc78d502da57a37f46b48da52116351c81692c1176a4c742368ae918ee31a459f8afd247e195413c93331d023274505917d198e28448bf89bd0cba1f9c8108c671fd63164862876501aa42747944cc79416327496c8ea5081a09e432a8cc3176a11b45748ad318d22bdc752837719be357c3bb83c31c6a403480a92dd1e9630546638733225e2fb460f8d231fa62cac98a87e70f422bc47b4523f9bfa35a45748c6915fa3514650923f1bfa35a46a28ca11b4a422c6a38afb205a4b04574931d1d7e2bf461f8c6915ee4af485c8eb712fa407c7ff9001137a38b48be8c611a0e089c7658f4898c3066c860846d076a3d446948d1d0e66318431089731dd542e60cd8d691a8a328495e846d15a630fc752840d0706337492d800b0ec22af41da90571dc6403c7a892dd1e961bec1a48733199a30bc8be90b91fb2348c23a831118423f5c7b19091238634547648fe910961f9c3d08af11e9148fe7408a0b263e45f49a292e9268628448bf89bd203e408491f4f29826a3a5a96ccc69141632745748c77167e100497091c9068a14844488c671fce3fac974931520c6434c18c821d1e362e244df893f25b21f0c2988f28a5b31aac7f8534582ce148491f534395d231dc57c8b3f1fce3fac8698b8921fa3fc2942cd151a4e4a12765c3ed1d9540b66fe931d15d231dc6b48ebf15fa31a459f92bd0d624a646a2902d191e327464b8ca51d023a949a1879b1f3e3e547a78f0110d245f47d488c506fe0ee43b290b6a6871ac45749343081a066c2368afd187e2bec3938fff200238b49a28e4f25b20ed29a2cc6915d22a0c3588feb15ee2bf49a2833301aa018c83187271ff62b4c8be8a111d0e2bc48018ff918ca38940bb810505723dca9a2cfe91a2a156c7668ec522fa4ba43b28ec91c3e18dc7678c1f1a0637446ff8f311cbd4d0e68e8f00a16f2e2c85083dd21a53cc654c8d7b250f365484753418f224c9c81092e0a05b1ac45748c7718d22cfc57e902d10d245f49a08ae918d22a0c031928726294d067809317118a1f9c78d83f710963e5c633902907ba4c4c7d2502da05a1ac45748c69167e2bf47a787911506018c7f58fe920c63da478d89f91eb628448be502d8d622b4c6348af715fa4c9c8be93170fce1e8499b5287a0c64a1a7adcc77120641ac7f38fdd2046434c5c48b851716323474b86ab10720c647ad893f137e40b27add0db1eb62d3c79552998d622ba463b8c69167e328494c8eb702ce407c7ee8feb1fd21e444de8f4f262e3c6c434890326823a5a94ccca10d622ba45698c6915ee4c9c7a787e3219225f480f8ffb137a4cda9a0cb5321b54c9e6348af70e4e018c7fd9063266d4cfe6fe8b99267d359e6b390aea67f4cfc5e08c4b21164aec6d2533fa5ae454497c933f257a454495f8ebf264e216c63592bd22a24d0494c8c9d1dba0d148388d90a53338fc6b48da4a6834bcc32a8279176e353466f8ea50802419471f8d691b494c9e740932704f22e945d092f322fa4d046508bb718d64afc61f9299194231ac61f89cb1d6e3ae42c4885912fa39947fb8d2510960fb46208ec91d9634cc7aa87610d7615c479883490e6642da94ccea5052a337492d8761157a354c7aa8ee31d924b7468e873310960ee46658c611cca43a423f865d0fce349c7fc90731fca4a6414653419c7e35a46d25327a2a2216c95e8bb71d7e3d840088d5d264e4afc8a88bb710b63d840fa8d5324b63a946358ad515ae3adc4be9005176e216c7b081f51aa6496c7528eb7203e26f465092bf187e2b0c7aa8ec91cca212c8be5327a5e6195488c533fa5824cfc9938e8115c631ac95e8ebf0b6e489454180631fd2418c63593291d4a4afc61f925b0ec23d5476483b922f94cfe71f8d691b494cf66838d1720294cee6e5933984f2339475653379e363da44fc8af0a66b046c863533399ca3532998d01f137a3c6a96ccf5125b245f2997c8c51e01461675b90c915e21f8c8c2861aa657255c995532d9942432c49f8e64a6573cf44898f44a653325c2c48f68a64f2b8c9928e3f1ad23692992c13f128a442a85bd0b70a9e4302991c3b908c53d565db8cbf140e43e2990cca11d6e162480f89bd1ed1419649685892391471e64e8edd238e39928e4cc9d2392431297ed1c722fd4b5e96b931d26024bf45cc8dfd257a) (q (ReplayFast.packedGroup 6 0x3a647458ecb1d1a3ddc6f48e61193a421c6148c9d18d62f1c5e58c4d189636947078daf1bae3b744a2834520ca41c46c08d9118c130a661f8c291c1e44d46d28b01176a3a2c74683ed14224c2c64e8c6b15a64c7c9998af126422622985cdcb261609e466f8eaca61736049708a59228e0d247624c29a2fe096c4de910d228e408486786fb20fe38641a4884f1d89421e378842f1b7a35b496b4e038ab62de45bb8e031846421a77acef50a1d2f0e2178dbd1b8618947078c4d176a4ce46e58c27184a3a2c7468d2507da212c1a4908517923b1482e8eb702da38bc8c65349a69230fc5808e0f1b5e44429a4cbc71b6245ca99dd1271bfd31866e58cdf18c14c8680f8d909bd34af45ed8bb50de210bc6de8dc30c4a4b5c74c8de9226a383c6b69321226a2ed47458e8d14220d24762914726924cea990d29d1b96339413c8eac9bd34af45ed8bb50de210bc6de8dc30c4a4b5c74c8e8b187e2f1c5e58c4d1896383c6d78dd71bd210bc6de8dc30c4a383c6268bb518d63a647458d2526820fb44259085179241749908dcb19ca09e47564de99bd231ac6508e65137a407c6c84de99b96339413c8eaca53b31ac6508f1b137a3bd680f8d909bbb4ca47438d811a0e0c447a5505d989a36945fb8bf51b02360c1c18cdd20ba4d2c3b08e4ea6972fdc5f98d4f1fae01f46da505d92be120423a8f331e96417422e5341885e36f46b64bdb8de210bc6de8dc30c4a2b4c96b8e991d163b2c5ed8afd15ee2ba47078c3f1b5e2f2c6eb8d4725821ac49a086f1085e36f46e1862517b6383c96b8e991d162bf461f8c4d15ee36bc5e58dd71a8e4b0494c8dcb0caa1ac46d28c27184a2fdc5fa8bf315d231ac56992bd19ca45f49a58ce50caa1ac45748c6b1d323a2c2178d2507da212c50890851bba42e49968d8307ba3e9464b90d3170a2e2c91f8e991d163a347bb907f1c5e37fc6e88ec51132230470c8d1d1dea38443c4929d0f214d2e9a78f1b1d0e325c6838d811b0642e46ae8ee31bf641146bd92dd1e9633346658c0f208e301c54c8f4521c62f2469192e926954d067308c9d26823d3c4dc9269265a0d129a5c7a115e14d3e32e87e71d064c5a6eecd5d1bba44645d28ba11e654cb67418d1d1e012f6e378842f1b7a370c3128c6b18ee2b4c96b8e991d163b2c5ed86f1085e36f46e1862518d64b5c74c8e8b1d1a3ddc95e932d198633949a98b011c1e36bc88892c115c64d3c4cd8d6d269631ac6f48f9507722f247aa87611cb937a65db8b7916ee2c2c5f48c6b1d163a348a38ec5107637a42a782950abe2f0c9aa8bc9197e43a49858c28a69746b40cd8e7900160ed470b846d0caa37d488c8d7b174241fc7a8934b0f3603bc40d8f950eca4ac47628dd11a5a34f431b8b4716863a2c746842f1d9e0e4c54c8d411bfe3764893837f08b6366c0508e1102ee0ca4842534b96f22ddc6358e8b1d1a10bc8a38ec52696367428593551bd62f2461084d124854d3e571842f1b7a370c3128e0f1b5e44d46d28b7719ca31ac63b8e99269e2b8c6728cc31b7a35b4925879b1a3a3c02925cae3226a36945bc8b7716822d0c6de8dc30c4a31ac74c8e8b1d1a451c925854f052a157c6c18c9717864d6478d8ec50cba3a0c77a524b95c631ac92593551792393c7aa8760a69f46b40cd86551ada4d3c3cd923f1f2a3c047a78c81192e1d94106865f06fe158c3f188691f52360484e840d1f6234cc7a58e35076a393a9a7c65508da066c5718b7916ee2d045a18ce518d63a2c7468f77085e451c9a5935526b22f247628e4f0b66002c1da8e171bea44645d0907f1ea236742858deb1842490a996c6f1085e36f46e1862525ae3a647458e8d257a4cb461f8b01226a383c6d28daf1b964d3c66e8d811d6e05b480f91470f2244449608ae31606266c9588ec4960710bc5818bc122e64b045718d1d1e014d3e2178dbd1b8618947078daf226a372c9968e99269e066c6b693510ec23ac29a7c42f1b7a370c3128e0f1b5e4d3c6508c6b1d3239e43b08ffd26a22f048b992c115c6266c7ba879b02da3e5486490cb0fc608347794f7588da39e41da8ca1226a36945a28b4318d63a2c746842f228e3b148c2908507da4b445e485b31eea39e455e8ee31c2e0ed43b08d071576360496e9189199a30848774f759e9211fc4de865d2006407c6338f750366432a7fec42f1b7a35b25edce61194e32745ed8bc71796312c7078daf22e6375c9608ae326492f6e61f8b0116ee383c6d79111258218b45718bdb1e363da44fc935b1e023d3c4dc85630fc621a4934887b02c20d1429088911ff63ff483c8c6716764d3457890dd16a642748c88ab30d56401a9adc7270f223fec810910915e148c63cd8a5924612f6e4de865d20423a0c9184de998d639e4925876126aa3d545e4534b9d1a0fb450890851d8a089c9a54bc3976e2f0c5f4845b10962f2465f8a072616439c8748de917b633f47055359918a3c0478b9357a05e02a29aac3b91d7a40dc03a535399ca31ac74586f1085e30fc5e38bcb17e62fdc6268c4b1b4a383c6d791731bae4b048168ae30b6e2a0c0318fe90caa418c68a93291b02360c85c8d5d1dc637ec88c8ba122fa4b749748ccd19963d145e452b19a3a23049585111a222351a581cdbd225a2f0c5818ae31a3a3c029a8cca11b7a44b45e18f5516062f2457192d0a30b) (ReplayFast.packedGroup 6 0x4b142178dbd1b8618947078daf227e44d45a08b431d323a2c7468f7715c63bd49a28ae3085e36f46e186251c1e36bc89f91351a4a2f0c730934b0a7e421c578842f1b7a383c6d7913f1a4a421c57191351b4a3a2c74689991742372c75c8bc9197a31848a38ec526163cdc6708d811d6e407c3c892b0a69710bc6de8dc30c4a2b8c6928bc31cc2383c6d791351d163a348c78dcb19d6266432a90b51bea22ec7b1934b1d8a451c3cd93411e0232146145345a68a4c845e4818f02a6421499d88c526b214fc73092ff1b9641fc69e8e030f3605b477987e30bc2437a99dcdbd1b8618947078daf227e2b8c9908bc902a608fc5a28b431d163a3476291470d2605dc7b98dd1019a4cea9a2cae316822d0c2178dbd1b8618945e18e61268a2b8c70791351b4a3a2c746842f13322e846e58c9b231e3ae4630853f1792451c65e8ec526163cdc6708d811d6e407c3c892b0a68b4d1489a8da51c1e323c6428c9b19264d546e58d811792195485a870b197a4cca9a2d3450a7e4d629a2c42f1b7a370c3128e0f15e244d277ac42f1b7a35b2962d2c1176a1eec42d8f61258e35b43b480111b9638d462e8d5d1d9e34949628bb51ec207d46a98ac3226a36946de931b1876360c8968eb71eaa059c5e48fe51d794b1673092c51dea4d140258d9b1b0233843858d39199632ec984837723594d1689a8da5268a4c7c7f28d811d7a33843859242a21310049649108a49732f45e45243979232f469c4d9ba63e1dec748c4011d6e3a448634ecf8f7644d46d286251d1a3ddc2178dbd1d3e44b48988df319ce33bc6708d0714ce39846c0908520fe100475b89cb02da25f47018ff70ffa3102701ce031b3934f694587e9203e016c0bb80a0a64331cc9aa53339bea22ec79a4af195e22b8c7458e8d085e36f475c8c611792451c65e8ec526163cbc2d98df319a6299c29b912d176e439c8208dfb26652bc66e58ceb0caa42d46fb8df5225a22ec898533397e23cea985c1951a9e3a2c746842f1d8a44f46d486db2196407c3c892b098c305b46c84c2987ee3e529a5c99919d64d2c6fb91ac9ec73494745842f071216ec8428bc914ce415e65e8f349787383c6d7913516822d145e189991742372c82b8ce7197a3cdc0ca83731eaa354c61d91aca0af2f241dc8c731d72319c64386971edd3ae698381671b21421e89a8da51c1e326c6498dcb1b0237dc385912d1976464a9a5cbb71076495a5e1cdbd19ce3db4896913106e6354c72e52e98caa42d27b6c537187638f46f952579976495c87353419b86189470791350f3605b49188f4f1cc21f8c86492ff1b9537a66e1862497b71bc42178dbd1b86189468492d71d323a2c7658e8d257a2f6c5da8de915fa2ba47078c3f17e62fdc6128c27189a36949a08a0b0126398499c8dcb194245f49688bc91eda3adc0b68e2f1bfe37441a48ec49edb216c5da8d811b060e0c66e925b00161d8455e8e711a9e3b8c8218f6106922e8476c8f4b199a332c79d8f4500fa44bc23a88611ed94d0637892bd25ae3a647458ecb17b637a457e8c3f268210bc6de8dc30c4a383c6268da522fa4ba46478c9d1942325c7308dcb1b06357c6ae8abd21854ba66268bf917ee2fcc5748bb518d63a2c7468f1b04b626f432e87e7203e319c9748d150eca2f245e18da9183e340c11a82b7019636546fd90931e8a34b46688d5f2196372a99ecd4726922bf457b8e0f187e36bc5e58dd6a0bb38d47a5831125b12f0e6128c271c5e37fc6e852d9a01a38d480a8f4b182a2fb29a0c42f1b7a370c74c8e8b1d1a34949a083ed109628448428bc925b2282c5e18e60a5b3189463592d91c1e31346138c2515d2417464b933d10b62fdc5f98c6b19ca195413c8d5f0eee379c6a7934b1b6a120468a8f791fd2341c3f38f68a67b372c99e8eb71ba205b47178dfea67b0d2476252d99cc2327496c8cc726861f9a6f4d2bd17b62ed4378842f1b7a370c3128c6b25ae3a647458ecb1d1a37a499e8bb5085e36f46e1862518d63a645e38bcb189a312c7078daf1bae24b40858e61210e4ce46e58ca1178639944de901f1b21421e2178dbd1ad94cf661f91351c1e216c99e885b085e36f46e186251c1e36bc89a8b01176a34146358e991d16344c99c8dcb194235b477a870f016e421c75c8eb71e9205b40b3901f1a0e2aec7f286c5210a3af45e4910d1d323a2c7468f7720fe367482b8ce91c062d045a18d1d0df63c5449e8e18a0af415c7aa91ad033635641da8f510dce40646108d010d5a373282bc7611d61421e2178dbd1b8618947079135176a4ce46e5885b1b4a2d145a18e8b1d1a3ddc6c08d830706337492d800b0ec22af41da8e711dc63d845d086fb0e6641fc96e8f4b1c223334699908720ae02b4188847520323d8c6008c2118b61acc6e65087a10a09a47b986930546443480f92931c314cf67308c9d030a4cf442d842f1b7a370c3128e0f1b5e44d45da8e991d163a34692908707da116c4259085179230a464e8d9102da451c1a48ec49853372c32a82791d5a3d846688ced0ed22b0c8938d4f1eaa46b41139015090237fc7eb8dd1227a3b12843c42f1b7a35b299ecd6d267a3a2c746816d228e0d24762533d9b22372c32a82791ec21da40088d5d1b0a34b468e83491d8a451c12d80ef1e924cf40504de9a57a2f6c378842f1b7a370c3128c6b25ae))) (q (ReplayFast.packedGroup 6 0x44b45808e991b8618947078daf1bae4dd474d8cbb226a36948a38b7916ee2d1c5a092d715d64dec14d858f1cfe372c6d488ab15063bcc6f1913b13721f8c8c98a6d1a0e1c2c8378d8118fa3214792537b8de210bc6de8d6ca6a74d7474c8e8b0de210bc6de8dc30c4a4b5c61f8bc71896383c6d78dd726a63a6474586f1085e36f46e18625267a4b0496b8aeb26f63a6474586f1085e36f46e18625187e383c62692d71506018c9b48bc91bf21e4480f806315d64db42c78ea71b2137e66e58e8b187e1bc42178dbd1b86189499e906725824b5c8be858f053626646758e8b0de2195497a8df91bea4d1445d8f6314322d6c146537b9a3a35da9a9ce991d1630fc5e38c4b0c4a383c6d78dd722ca3a647458625267a4b0461f8e0f189a2bac7659325205a39843c8901f25ee4d4c6e55321a6422f226d4c58f168e2d045758fe11bc6267273fc58f053632ec7458e8d15d63ddc73f8da920fe15dc2f08d9d21be37ac0b3901f19fe3f84983805b133a2f2450c8bb700fa113c6928f4309fe3cf29bcd36902ce363a9bbccbb26094dd663586f1085e36f496b8aeb1ada0a6c2c7906f14da378c89d5373a5c24cda9b8ceb7266d4dbe1c685c11c493a9e642906ea6db36f46b652f7994236429aed35d25ee37f496092d726d63a0495f917d26da163c5758791150640847f48c8526c23a9a9b6d3631c7e35a46d24e7f8b1e2bac5b88e7e964b2c94972536995d600346398fe8a55f04a4957536b99ce4dac95f8aeb22fa163c9b48e471c7e35a46d2536ba5e6266432a90b51aba2af477453698f222a0c80f8fe9190a36429b3cad715aa3adc4be901f200a1e4499f5365994e2bac63b8b6d109e3a5c29090cca6c7135499f5361928a1354862535f9936251426a90c51c924cfa9aecdfd25f14bde6fe92f723224b049ae8da51bfa35a29aecdfd257e31ac96b8aeb1c7e40b45418fe90b1e45f2803c58f18cd46466fe92f8975714dc032846d19d64b1c32a8d5f17be0f0c6d68f51186330c431c4d558f362bb46aa50dd8f3631bc57686b11f2a35567cf88ef1e01391e573829b1aed4b1667092c4a08f339c72e4cd79e9e2c948624ba7974e34e28bcc1ad269b008c8f052c58e1634e295ec4d523a12f6e6728d7aa5af2e6496b8e991d162f6c76592bd0de210bc6de92c5178e2f2c6268da51b86189499e8e0f1b5e4d346478ceb19ce33846e58e611b0210048bc92c119ae05b475b4cd78df62c2c6138c251d323a2c7468f771c5e41fc70c8eb71d2249944be4f759c5e242490f85571ee94ab67838c5716724ab2913ce2f12121cdc90f8f7594f2315a5e1cc95178539ae3268e6aa2f33ff48bc4bc393963a229a6d2c525ae3a6474586f1085e36f46e186251c1e31346d28bdb1d964af49a68bb5178605b47ba87bb1c1e3134756922726653dd67308f7510b61eec5da8eb722ee3604685870b1ec21da456180111c6a405462e8d3919ae335466593091e9a157c60a8fd3183e411a7bad2c71b952f0e74586251c1e36bc5e58bc71d962f0c3dd885b176a3d840fa8d531d612f0e7308bc316760d249a24bc3976a31345e18e8b1d1a30946138e2f0df63ddc83f8e1919362c2c7458349268a213c8678e471ee92f0e9638dcaa69b4b1496b8e991d162f1c5e586f1085e36f46e18625267a383c6d78bdb1d964b049a692d71d323a2c378842f1b7a4b145e38bcb1b86189499e92c11c1e36bc5858bf917ea2f6c95e8bc3133219546b183c31aba37d46aa8abd1176437473c84df10921e6c57186f1085e34746bb8ef322fa375c43d8c4b1c2231bc7578f9517560ee492150dd9d32266432a8d631bea22ec5718e0f1b5e43748c88ae315ae2b545858e991d161bc42178dbd16064d149778bc9260e35b28c8ca83259143765718b0b22fa43747458e8d184a309c7178dff1ba2266432a8d631bea22ec3bb8d4f15c62fdc5f986f1085e2a0c031930720ce2f2465e8df9268a3d8c8c88d150eca3d146818da8a323231450c8b5b0519437668e8f0097874b1462692d71d323a2c378842f1b7a370c312933d1c1e4b046e58ae3258a4b5c378842f1b7a370c3128b0b257a2f0c3cd816d22fa347477987e30bc2437a5e1cbc31d322c2c5718e0f1b5e45f49aa92c8a69b39847fe92c115c6383c6268da516161bc4217918f1b96266432a8d631bea22ec8be934d0f222a0c810930725c22f246c08cbd0e1634e29a6cd1d1e012cee13d82f91b3146268128a6318ad3dd6378842f1a3a1ccc708917d0f12120c62b4ffd89aa11446cc53519a2a3e52581c83f0f7e3fba84ecd0714ce3bdc26690849bf332f4684823f1bf14b265e58bc71d161bc42178d1d256235dc5789344a66731346d28d811b06496c9828abd19963b8c9844bc38de210bc6de8d6d15c62c2c9aa8f4f17861f8c0b385e121bd4d563c8901f1a7b15dc2f090dea6771e4480f8d90a68320fc578c7bf1b312f6e5cc86f1085e36f45ed92c51b862f1c5e58af0a61742245058d6e98c3329475ccf1b13f23da2578c6251b624592843cce71b02360c92d934b957a31747718f3719964c225e1cae315ae2b5491293171fdd4d166138c251c5e3bd67468ec51bfe37428c3c1671506461a962d2d71d323a2c378842f1b7a370c312933d17b63b2c95e8c3f085e36f46e186251c1e36bc89f91351b4a2c0457e8e991d16) (q (ReplayFast.packedGroup 6 0x4d749b586f1085e36f46e18625267a3b2c6fe92d715d64dc40b68d6d26ee44b461f8c4d1c1e372c8e78c851b214dde3dd8ecb0c4a05b45e38c3f226a383c6d28dcb1d6e36049bb8d8f1cc136a664d894521892c966258db11bad4cf6378842f1b7a370c312936b267a4b047658dfd25ae2bac9b884b70f36378c6b6829b0b1e391c89d8f95187e31bc5e38c4b1c1e36bc6eb4df99b0236929aed36b1d961bc42178dbd26e24d74378842f1b7a4dac7658dfd25ae4dc45e38dc30c4a383c6d79165241235b29aecc3f22521bc42178dbd1bfa4b5c9048d6ca3fb2db48fe536ba6d63a2c74c935d26024c3c6fe915126e237e47408b251b524bca999cfef0bd92c960b68d8ea5cb2514972536b9d163a649879191258237f48a8935d260232ec95f92d715d64dc437e816d0f364dac740917d05363bcc8e78c7d190a363c9798b250fc6464c683870b1e4a3a9270cc29b1e01367664290c4a6bb3a2c74c8dfd257e4b5c9b8920922f94bde64d90cea6e34dc497b86f1085e36f46e192d726ba4c3c57e8e991d1630fc6128e2f15ee38fc6d28d690c4a383c378842f1b3a45f470c8e0f0f7631bc67393331bd6372c6af8d5d157a3ba270cce610b1e378c57e8ecd1eee41fc3dd8aeb1a3a095c40a8e111c324e0c6e58ceb1abe37d445d92ef1792201c58f914924ca0d8a6cecafd1d323a2c61f8ecd1eee41fc6ce8c250c4a383c6d78af71c7e36946b48c6f160e2bac9a28a4127023a647458c3f1c1e1eec378842f19ce4ccc9c88dbd1bd635b29c8cdcb1abe357455e8ee8a703398459d93811fd6148493852739fd649ca6f5caeb0b1e46329b8d2f70de210bc6de8dc30c4a2c1c57b8e3f26ba4dc49878e0f1b5e4594378842f1b7a4b5c57e8ecd187e370c3128f7720fe36746128ecb18de2bac63b8ad71bd61bc42178dbd1c1e4e449c98dbd26ea35b29c9cdcb0caa339488c8d5d272537ae7308a0b1bd60d148038d6ca6e34bdc7458e99261d4186749906320c22b4c6509370a22709e432a8ce5222537ae64e8b3f1cde486c9708deb0cee2e047d3910719194bde9ae92f71d323a2c378842f1b7a370c9ca8e8d1eee4b5c9b28b7716f244b483f8d9d1bd632ec5d991351b4a189470787bb1d322bac2178de310b64b1c7b08bfd1b9600440478c5d179245b49628c73231a36029b2d39525ee3a64378842f1b7a370c96b935d26ca3a2c61f86251c1e31346128ecb0de210bc9be8e8b187e383c6128c4d0f76339c999917d19ce3a2c7468f7720fe38bc40a8e192732372c6af8d5d157a3ba29bece6122fa3a2c7468f7720fe367471787bb1a3a095c40a8e111c324e0c6e58ceb1abe37d445d92ef17924df4468939aa6fb31cc3c4858f15d646247cb5365a5ee3a647458c3f178e312c378842f1b7a370c3128e0f1b5e375c7468f7720fe36746128e2f26ba4e5476592d7268a4d9497b8e991d1630fc378842f1b7a370c3128e0f189a4d749ca937d26ba4bdc74c8e8b187e4d145e38c4b0de210bc6de8dc30c4a383c6d78dd7272a4b5c6738e991d1630fc3dd8aeb266621644e58c9522fa163c2398eb7231a25f480f8c7d1fee016c6ed85e127194df66e58ce71abe357455e8ee8a6cb398459d938123ca0d1483b8161128a3a2c61f8e8d1eee41fc62686f1085e4d9470c8d1d0c1a48748be8e110b764df40608bc91b9642749cb539b841637aa9c1cc9b27054e6664a9382a72f32f48c9538f99ee42429c6cb650fa145265b6878908ae4524784518da6a63ada886c97d20664a043188f08a72b4bdc74c8e8b0de210bc6de8dc30c4a3b2c96b935d272a4bdc74c8e8b0de210bc6de8dc30c4a3b2c7468f7726ba4b5c5bb8b79226a443489691291c1e41fc6ce8deb231a1bc4217938d25ad46368c682f7271e2ecc7078dbd2672372c9ba8d6ca71f39849c8938ea72b30fc5e38c4b1c1e36bc6eb9165272a1bc42178dbd25ae3a647458c3f189a370c3128e0f272e4dd46b653979b9633949c98d5d1abd4e567308edd068a401c6b65393957a3ac29c8c2791b964dd46b6538f90b62ecc74c8bfd19a232fc7568bc926f2372a9c6cc6b15d636f46f18d6d0b1e11cc9c553758b1e31ac5758ca11fd24dd29c5d13b206e1dfa9c4cb7320514d965b6865326ca0c6478453879f721bac937500798d62bac8035385994226f480f8d90a53b284494e52c999b243e28c6d18d1d894bde9ae92f725914e0e24190cb206618c48a05381871a17046f5537f96da194c784537d993643141a290711b214bde6fe91511d7e4afc61f92d717661eec42d8f61258e4bdc979536d981e438a6fccbb30f76216c7b081f51aa63ba26d4cbb3258d4bde65d87691586004487c8c5d258a3a9475b816726d23b2404790189def030417a8ef6a5934c046358dfd257e4b5c575935d22a22ecc8be858f1fd2148473f8e81259231ac575858f1fd2059c97b52c9a6724bca73fcedd1ae638fa9bdc34520e2364292cc85b24b2496a9aed35d26f63a6474586f1085e36f46e18625267a4b0457e8e991d1630fc378842f1b7a370c3128e0f1b5e31bc96b8aed1cfe0a6c2c78fe920de2a0c5368517256e3c047258b112592445a73fc6f1085e36f46b6537ba61e4d72916c58f245a451e8378062a6eb059c6c853539fd2059a9aed35d1d323a2c378842f1b7a370c312933d25824d4c378842f1b7a) (ReplayFast.packedGroup 6 0x44a45f18e0f1d322bac89a8e8d1bc63a9c6e5899919d6195497a8df5117635b414d858f2276466c25b8a6d228a41bc7628c7325de2f22753cde31b7a326c60a4be3984e30fc3128ecb0de210bc7308ce71c1e44d42a78e79001637d45f18de315d636f46b6829b0b1e44ec5368ea722f12f8e9758dcaa7171bc42178dbd26d6309c9168c3f15fa370c312934925821bc42178dbd26d6309c9168c3f18d63b2c6fe92d715d6378c9c5522d9d163a649b59191245a2f8c9608dfd25ae2bac8088d731d163a643dd85371bfa22fc6739047157a31747718d39222631d46658e7f18c64c240b38eb71d4935ce7408bab1cfe35cc6378def0b1e3fa40b38d8ea0233a2c74c922d1bfa4afc96b8b091e1631ac8088e811ad23694845937322f935ce5e08d73259940467458e9923222f8c9608dfd25ae48b48088def22922c7a808ce9917824b3495d8da4963f444c73f4be39d163a646fe92bf25ae2f8c7408b1f08a2404470c917c963f3a2c74c922d17824b3495d8da497c748b47458e9917c637f458f937c97c73a2c74c922d17822f8c96692bb1b493e0662e8f809cff35a46a2537d97824b3495d8da49e173c2c74d522d9d163a649878dfd22a2464491692c126fa4bcc9cc9301257e4b5c8be8e8b1d324c3c6fe915126723a0480383451cfd4e665d992c6a6fb3a2c74c9191245a4b0442d930f1bfa45445d992d726fa4e647458e99232248b4960937d261e37f48a892d719424e6c6358bb324b237bc6f58ea4a7373a049bd8edd1c7e35a46d25399a60232ec7b0801103ea31746a992c5208e3a9474084011396325495f8ad715aa4c7c75b897d1fee401458b8f2518fa37ac8be537d9d324b5c57587bb260237bc6358ca10b1e3fa40b38d909dcb496c66e8ee4a6cb31749624d4b8942460a6cecbb30f762ff299ccbb3267148b67458e991bfa4b5c6f7922d1d024b946ce84d51c7e35a46d24d9d8b1e2bac70c8791150640846ce8fe8a45b3a2c6f78e99261e37f495f92d7245a4b5c7458def1d3237f46a5858f15d61e44541901f1fd232146c84d4b9c8e38fc6b48da4a45b4bcc32a922d2602411c6a592f4a45b2b5c56a8c6b200e48b42db8f9aa72b336469c5371a226372a9b5d2d71bc64dac378842f1b7a370c31293711d323a2c5e58c3f1c1e36bc89a8afd16124e5496b8de326d61bc42178dbd26e23a647458bcb187e2bac6358d6d0b1e40dc3bf8d1d22754e5696785371ada163c9ca8c75190a464c6e591791a3a44ea9cac58f15d636f481b877f1a3a44ea981c19b1c42339c981539393624e4629f8f00a70314dc6f18aeb1b7a35b414d858f227629b48378c7523253b86094887b255e3b849a2d0010e4d4d6e64e806320c63ae49ad8f68982b35b414d858f227645e620d901f1b21466e4d8853f22763c04817877ea4eb3b148a2816d1b1d4e2e6b6829b0b1e4e2a9b9cad31d36468c64e9372a4db49b4862514998de2bac2c78f97203e34f29b8d37125ae378c9b58dfd229235a46d2908b09e23b2c5e08bcb24ea37f495f92d7233631bc95f819b22f23a6c29b87bb19ce30ec55e8c5d1dc634e466593091d4a37ac8be519b9d02466c8be52759a8a19548898e8124ea31bc7458ad31612327450593731bdd49d674d853724ea464c6fb8d7517ca336465e8777078636546ae8c150d9243bc8d34c159f9e39146e68f8ea6e7401c30d865d068a4dca889c19b2225466e64d8c6f15d6163c7f481671b21497664d8c6f15d6282c9bd906124ba43147d380b50cee4a3c712897ca2f33b2c7458c6f19422bac6f7858f1fd2059c6c84ef5812629047d34ec59ba23b128a4d36b1bfa2f049668d691b493c2e6b9908a9e9b31ac7ca5371a6d64b0c6fe92bf25ae4dc45f18b1f1d0211448088e1922f94dc69b58dfd17824b346b48da4a02331bc5758a831fd2163c8be4b1f9ad231bc7658e8b25ae38ec6a28b1f1bdd318e5758fe90b1e318a5f1cdfd1ad2369463792bf25ae2f04896917d245b2bac9164b1f95d6163c7cb901f1a7944b684592cd0d623a6a9bbcb73170a115a70ccaeb1c314cf652d8e88a6bb16ec70d536ba6d62e5c9ae933d0f764ddc6618ceb225a2fcc5fa8c25163e216c32a8d5f258e1ddc1e18d951bea379c5ef8be517c63f246d68e3520164044809852311764dc49778257102a33dc7a690fb1e1633ac6af8d5d157a3ba2785d0bf0c7242ec5fd8c131e72405419b8f0aa6e34cf49bb936b0de210bc6de8dc30c4a4d746758ecb163e357c6fa88bb0786404c71a87771f924b1c5f28de70caa216c8968e0f1b5e31346d28bc70f764dc452c91491cc23bd459d92e11b024b147a68cbd19ed3bd696b86f1085e36f49b58ecb1bfa4dc49ae933d26ee370c312912d163e45247308d6d0b1e2bac6758d5f1bea22ec1e19013201638d46d692c717ca2f7c6f387770caa31346d28c250f763a6474684b714b23bd476291f31ba245e43dd8d1d1f92216c69092a919ee34ec69f8f4d1b0242fc6498639188a23440d68dd923de1164254919b1fad45e65e48cbd258a3cbc6c081530802324c8f79179218d3c2e1ca8f0aa33733ec8484f4d8e164b146f98f7919b2332c7a6919b182a42447eb514999d6357c6ae8abd1dd12c7e6f192d6a25b33ac3dd86f1085e36f461f912d17663ab29a6d1ef193e433c737934ca7072a644e08fd6a6ef))))) (q (q (q (ReplayFast.packedGroup 6 0x47f26adcce91d614a1e39f91609f9733ec3c291c322671dd47905041a08237ec5f88db49d9b351c60a8da521153a2e7158dcf0c6d35c671f908b1a8e2b5c8898d7095ff2bdc57f908b259a351c99c8d709c4731ac9944dd1976a2ecc8409151a61e37f48a8514b99ca43e43b08e5c9d1b3a348a5936b1ba2388a728caa717ff21746d78bff1d563942746ce8d1d163a6476692bfa2664afa703cdcf173b2e74703936a978b307c5db8bc51f96356c9434fa5983e281c5db8bc51f96356c943c2350cfe2fba70fc47f1fee096c70f855b006a4a1c24c8c40a1734bcc7928dbd1c7e369460a8dbd258242e471f8ad515ae2c1c6de8dc30c4a36945718c6b1f3a35a4707906f1bfa372c74c8d6d19ca0ee45e48f550ec23ac285ccf5b1b7a370c3128e3f1b4a2b8c6358c7726d635a47078d811b0637f46d78dcb19ba0a7485c8d6d1bae35747718c4b2232471459f86b1174234b47a58d331f4a1ac45718ad31a2a1d9499393171e9e3c043f185630cbe3ec27d2cfe91f2e319c5418fa51e9e3c045a4886906fe427c8144f5b992e370c3128e3f1b4a2b8c6358c771ad2383c6fe8daf1ada375c6258b3f0d624d3c78d8a1110964c747f48f9718ce2a0c1ee8fa51e9e434c4348b8b20514c766358c970d624d3c78d8a111d723da459f8ae3263a1e4454180631eb63faa84fcb8b213d4c9e3cd93270ab6387c6529286a63b2b8c635931c97c7401439352f3a5823c946de936b18d62b8c8168dc30f362a0c031855b1c3e3fa48318d1525e64b0463585b7205a018c831932915c62a0c7f48d151b7a370c3128e0f0f36387c2ad8af726d62f8c63593291fd2345431b8fdd1b7a4dac5e38e2b1bba44a468a8ca516924a1a894ce6522520a5432a8c6b26d63da47328eb91a0e3ddc6f78e8b210a2d2414a8e2321b60c046e88dff1cbe0c4477251299d4a37f46b6876508b64a1a6eecc6b26523fa468a86371b7a370c312936b1c4639fc6a28dfd1b02360c74c8d6d19ba0e0c74593070eca2f246d18cbf140e340c6e88dff1bba349479e84ff1c2e393a6eece651d0e329447a8e5f210a26846ee8f3d1a9e12225f1d151259a37f46d28dcb1ada360c3b28f7717c64a1a979ce611d024bcc6b68765250e329422d8e6497c7329473252878c6e388c6d18c1f1ba237fc72f8cfb15324a1c8b54f7799ca4dac711845b1c9e37446ff800b0ec2397c6fa938322d5380e86d907907b94e2e84990f0a70342442cb4f259b7a3c946de93811a8e4e2c6a38dbd26d646448458dc31d3235b46d2862523aa380c7bb538b982a36948454f259d364c046b68dc30c4a47547ed92c11bd22b8c69e901f0f2234746bb4e0398d6328457b8d6f176e380c0b6897d02ce407c70f8ff7137a18dc7328d25109628445e4907d197e281c87390f91bf61d8489e925b1b46360436d87650b12272c792918d18fe2ce463c4e03994236429c0cad525822b5c94c8ca1270236428ebccc5183e416a9adc791203e364260acd691b8639826f4cde91eed3b867308d689eef375c7078dae9e4b2164792538192fa407c3c8902d20094c8697c8e3f0b6e4b029b5cb9926d5388665e8fd4a66b44d46d28cdf19da36048938401266945e619b8df2a5af32f47974e2780ca389a971caed18de473a8fbcb7323ed454e2ad91531cbe308c9714ecb9cbe32bc69d9153094249ba83fccb324dd2b667f4934986e22862592ccfd129a3ad261fd2811e0d46ae64991aaa45b327c73790cf0046389294bc6a7252d35565758c6f08a2355266bc4d519ad35566aa8f94a6d71bc42178dbd26d6309c9168c3f1b8618947078daf164a2bf49a48ad9258244d483f8dcb175644fc6358ecb1bfa4b5c57591791ada163c8378a6d1a3a44ea8bccde325ad41fe96b936b184e48b461f86f1085e36f483f8c9b1d9637f46b6858f22f2378c68e913aa0ff48b49b586f1085e36f46138c3f15fa370c312934915b24b045928e0f226a3b2c730907f245a4dac378842f1b7a309c61f8afd1b8618949a48ad925823b2c7308b25117e383c6d78dfd1d324b5c5758e21245a1bc42178dbd1d9637f496b93751ad9388689f85370f76339c7108abd18ba3a7c69c8d25197a4c846b6507fa226372a56ccb2526d6309c9168c3f0de210bc6de8dc30c4a383c6d78ecb1bfa4b5c575913516022b6483f93810de210bc96b936b245a3b2c6138c3f1b7a370c6fe86251c1e36bc5928e9915d644d45a38b431eee372c7708dbd26ea35b2770d13f1c861b9c51b8d6d210a38441348ee0a70339849c08dbd193630529c0cdcb270244fc635862d26b63474780507f9bc64b5a7bbcb2526d6309c9168c3f0de210bc6de8dc30c4a383c6d78ecb1bfa3a6496b8aeb1d1a3ddc83f8ce51ada397414d800b0ec22af46fa8c5d1af634b49c191d7227e14dc4cc8d391be632f46929320a3af163c5758c6b23ae3fa4701837108b62862884cc9322112c9691686f1085e36f49b58c27187e370c3128b0115fa2c949c58ecb1bfa3a6496b8be3225232ec3dd8bb30c4a383c89a8da51d1a10bc42d93991ec2372c00881f518ba354c9628ecf208e36047308c951b364de4922927497c71bc42178dbd25ae4dac9168ecb184e30fc6fe8c6b15d6378c6b6858f20de29b468e913aa7174b5c9b5922d0de210bc6de8c27187e370c7658dfd0c4a2bf49a492c12716) (q (ReplayFast.packedGroup 6 0x33546928ecf0d26054c4d08ec51b8e19548b389230786379c7b8900d1a0e2fb47bc51bd87aa31cc2898cb51c353a9e5858569234133566d5936b0c6e3354753881520f93a9e7468ea719aa46f46d5936b1bfe18dc6d38c4d1692368c60b939b1da61894707934d1d9e05b46268c27184a0e4c2b4917d1b954d369a68cfb18c633ec60b9379271e1dda631cdcb25ee39846748f21271e165a9a6ce8d1b563a9c9cd8ed30c4a383c9b586371692368c66a8dff1d9e05b46268c27184a47bc9a68e7d1b96339463152f79c1e36bc7678a591b562e746138c2517962f1c8f18b3b25ed4e6e37d8cd49d4f3a348de8cd526d636ac31b881520fa1bec7538dff184e30945a48da3182e4e6c8f78cfb271e165c92f8e8d19aa1bec8de936b1b5618dc40a907d1d4e309c6128dff273647bc5a48da319f6305c9c7877726f22b842f08e8d1d4e305c6138c251bfe47bc67d938f0b2e479c7624ae1a37a33549b58dab0c6e205483e86fb0b1e183468e8ecf01de3afc74c8ae10b7637b431087d095c33b3c16e84b701de3afc74c8b0b0c8605dc3108ded0a26445c7738ae1249d497e76a86251c1e36bc8f3925ea71f3f249c7539ba6d636ac31b8cd5102a41f43068d1d237a3b3c16e80ef1d7e3a6490a8dd31bda35b4310858f0d7210243214ea79d1a36ac9b58dff1d9e0f140b68637189a309c6128d2d1692368c1c9856923de3a9c7dd8e7d1a76372c69f8e0f065a189461e86b91da9497e7678dab173a3afc5e58bc722ca456490492759ba635b2858cceb21614856639800d24293a9e7678c27184a26ec7dd91e0a6fb48246b65215995e24e490a4cd59d1a47cc6ec8cd526fa3a9a9a8c03d1df94df67468bb51b564dac6ff86371d7e309c61283490e6641f49be8d6d14c63dd29bece8d184a309c6ff921f1d9e24246268ed11bba00f45318ed50c4a383c6e58ced04f23ab2753ce8d1b564dac8f98dd91bfe18dc7538e8d23e637649be8a6326a2347493a4ea79d4e41f29a8ce8d19aa47cc6ec8dff1b4e4d449018ed51cc1480e6138c2524054df67468dab26d647cc6ec8a7919aa37fc76789090c6e369c6138c251a3a315c90f907d26a2367c5b68b6b1da634ec73088d11a7d4d465fa8bf31ab635966b28f3899ab3a348f98dd91bfe3b3c4848c27184a47bc9b98b6b1a7634fc68e8e08a1ff196c2138efca6e71c247678909184e309453c92871dfa363669d865b1a7d417e6bd8dca963f141486551bd969246f26dacdc31daa404627a8ed097f33a346ff8ecf078a309c6128d35269a3b5476984090d723eec69d8d3f065a26ec61e534d9b562e746d38bcb178e1894730934d1c1e36bc59d4ec59d5636ac5ce8bcb178e36cc76291649d4f3afc75386530aae3b7a8dece8d26d636ac31b91bd20fa368c6818dff23e63b3c4848c27184a2fe45fb8bf31a3a40445da807d183e1bec6da8dd912ae487c82491c3046a34b45b68f06a0233474808519fa33e34ea808ce8d1b564dac8f98dff0c6e46f483e8ea71bb2368c6818ecf096e2e746d38c27184a2fdc5f98bcb178e40448f18b1f1cc246a476a8ed31b5e48242c78aeb22ca4ddc65e8d3b1e7634fc09b89bb20be479c8f750119d1a36ac9b591f31bfe18dc8de907d1d4e37646d18d03202236349b990ff18c6335476250119d1a36ac9b591f31bfe18dc8de907d1d4e37646d18d031d9e05b46268c27184a2fdc5f9901126d636ac31b91bd1b46340c65e8c7519a2305c9b58dab0c6e41f4767885b19aa4d441c982791abe1ddc6ae9091002234547b08aef1f294d467558ecf14b236ac5ce8c4d17962f1c6e58db32352459459d921aa0233cec4ab84ff026e37d46db905f20224d443dd91e723de39f49be8eab1b562e745e58bc7269a2cec92f8db2a6fb46a46e58ceb07264a7a58fd36b1b5618dc6d18d8d163e3b3c0b68ca11b212c7e7628ce518c7305c1c98c62a293430c1f590ae9d8b3b3c6268dcb1c1e3b1431253739d9e0f1437e816d189a309c6128c8f19ca33a466e91ef1cfa026c6e58d371d0a31fc655803509323aec8f04d8d9d1a3aac9b58dab0c6e368c6818d8d1bfe3b3c0b68b9d184e30945e58bc722ca4dcc6728ce922fa36ca9b9ceab17962f1c9b58dab0c6e368c6818d8d173a459460b90ff19aa36cc1c98c62a2fb39f48f74c639abe37d46ca800b065e35ce86188491ed543fe5f48d03198a2fdc5f98bcd1e7613fc2038e17203a430c63d829521fd36365fb8bf319ce32f47588d8d1e75479e2b48cef1e414d465ff8ecf14b236ac5ce8bcb178e45946d791a926a2479c8f29120a6a32ffc5e58bc704f64d42808cecf14b2369c8cd8e611d8b3b549048ed2a337061490d535185f2448266ace8d1bfe3b3c0b68c27184a39f48f7856918ea33546688c17198a3c843ba85971b0e3dac39d8fd315de4d4462d4ea7984e309490f9274a37b3a349b58dab0c6e368c6818dff23e63b3c0b68c4d184e30945fb8bf517e634741a488151bb249d479c86070a461e4c1288df51c2e353c6e08db51e7633446038d5f1e423ac48f78e7d023646f293aca791d9e242475f8c571e12298c5b68edea48b2dac69d534d9d9e29646138c2526994de613c86551b09411e6a38dab173a2f2c5e391f09d9f3a346138c251c5e37fa8b1cb69195a458a7bbc73d2253033461e4ddd8d9a1c7c62b51fd9296) (ReplayFast.packedGroup 6 0x374a578cecf1b5618dc67e8cfb1ba6368c63981f11f293b167628f7125824dac767816d15e23a345718dab23e63b3c31b8d2d007a37648088c8f190a3e5468a8b4f2382368a808cecf02da3642578c57721bd470667d8c1727034e047904ec5a08e36bc70786251d8a3b52913ce8d1bfe309c6129226a4073a346ff8c27184a480c8f791c1190a2bc465090110bc23dc49b58ecf0f3636ac5ce86371d7e2f2c5e38ed50c4a383c6d7904722ca4b046b6833702a62b8c83e8dd3179a487c62550119d9e05b42bb90de95e33a3475591c1190a309c6128dff240647bc6268dcb1b66383c31290471ee24b045718dab1b864dac76786371f2a2bc41dc8ed495e3374c3c28af120f9487e73a8dd69d8b3b3c0b68d3c9ecb163c50c51c1a3823aac767816d1b2236ca8e0cc4d23823b3c0b68d90a383372c70791c10c49480e7558f7126d636ac5ce863717962f1c9018e0f0c4a3d946518ca51b66459482392c11d8a2bc483e4f659d56480c70786251eca3b3c0b68e7c9ecb36cc8e05115984e30944dd8a9523c12fe66518ecf02da36428e0cf71208e4b04692936b1d9e096c6d58b9d0c6e2f2c5e38af120fa3b148b28c6b23823c6a762cae31b863b3c11f8ed525aa374a8e0cecf0f3636ac5ce8bcb178e1ac48168d9895e3411c7b892c115e23b5266acae31d9e1e6c7804bcd8f7e4a9a578cae31d9e1e6c6d58b9d17962f1c4628e7515e23c029c6cdc31daa3b3c6d58b9d17962f1c904915922ca08fc6e9519f9d9e0f146138c25233d480e767816d189a372c6518d909ee33a346ff8ecf02da31346138c251ee2480c8f7938d1cfa372a8cfcd37187a32ac8cf538d9d1a36ac9b591f3271a37648a68bcd04f2330c6138c251bfe480c8f78cd50c6e47048588ceb0eee37d445d83ad1d8a305c37d881520fa2fe45f4911521f6388478f938f14ce4e52762ce8d1b564dac8f9938d1bb2453413c91c121622e743bb8b4d1fad38866818e20a29b18dc1c9914ca3833a346d5936b23e64e346ec86372382305c5a48da2a38336ac9b5863723823a348f9938d1bb21bec746920323e64e346ec8cd526f237d41d68ec51a0620547b24ec59d1a3dc46d793791b5647cc9c68dd90c1a1ddc5e38b9d179645946358c27184a37fc90191ef19aa34947678ebf212234547628ecf01de3afc204921e9d8b3b7c5758f94a3832d246d152039d1a36ac9b591f3271a37647b88daf19aa349476780ef173a18dc75f8bcb178e2d246d18c170ad233ec9018b5b238233b47628d7b1e621ddc68a86fb271e18343c2815320fa4594904908120220a328e0ce8d1b564dac5a4920316ba18dc6d191f3271a37647b88daf19aa3b3c0b68b9d189a2f2c5e38dcb0bc23b548e08e8d0c4a33ec2b48c171b5637fc31b92f71b4d47069479164a4073a349b58dab0c6e2d246d18cfb23e64e346ec8569182e3dc466a8dff1b4e31349018ec51b963b5431292f71ee236bc62692031d8a372c6d58ecf02da2e745e58bc722ca15dc8e052f7866e054c677907d25ee398475887610df64e3a762ce8d1b564dac8f9938d1bb218dc5a48da30ad233b46bd8279169a1bec3068df50eea1ddc6868cfb182e335475f8d6d271e36f476887851342371c1ab907d1d8a34cc79152039d1a4dac6d586371692368c67d91f3271a37642b48c171ee236bc66a8d251d9e03bc5ce8ebf189a2f2c5e392031d9e05b469e52039b9633b46bd8f310eee345437d938f0c1a054c8b2921fa412420423186211da143de63b816d2196437c6438c81043a43dc56e8fa8a71b31347b8938d1b963b3c0b6930ca71b3a349c68cd51a4a36ac9b58dff1d9e0f1431b8c27184a487c83e9203272e3afc9148e8d272e4dac6d58637243e41f466a8dff1d9e3afc6138c2522fa4e6c8f787850692374c84052299dbe4dac6d58637243e0d2483e52039b46480c59e8b6b1a7634fc57091ef0f0a33ec54c834922c6459a901ce8d272e4dac6d58637243e41f49c68f711bfe3b3c484816d1b4e31346138c2514f24dcc77e91ef24060d248b38ed31bea1894730800b2451458e9c78776a72f3a349b58dab0c6e487c83e938d19aa37fc76789091b4e309c6128b6d14f23bf46cf92030fb64e5c5b68ecf1d7e309c61283d522c6456c8f7878524e94e5e6d1937323de33b454c8ed51af639846fa800b1ab5487e7468c25184e37fc90f938d1a3a493e767890914f2315a9c6ce8d1ee237fc6268c27184a4e345da870923de00f46e5827919da3ab29c6ce8d1b564dac5318d3119aa37fc76786371d7e309c612938d23de493c7468a631bfe3afc76f8b6d1bb9493e83e87851dbe35b48ac8dd29bbb3094613921f18ee3b3c4848aeb0ca64dfc93f83191a7e3ea46548d3a9ee33a348f98e0f0c4a3dc46ec8ddd14c63b526eece8d1b564dac8f98f711bb2383c3128ddd1da62db46e18dff1d9e242431b8c27184a493c90f907d1a3a367c3c482571da14e3674691f30e123762927ce8d23e637647698b6d1d9e242453c8efc95c3196c92fc32d1879318e4848b6b250d45f665a8b6911f64d3609d90f69bbb3a346d5936b23e63dc46ec8e0f0c4a370c6ff8ecf121218dc6138c250e660d24768907d1daa487c5318ddc9b1b1cfc6c6539b8eca458a7b8ce0f0c4a370c66a8d251d9e03bc68e860d0df63b547688ed30b1e18841464ec590b6))) (q (ReplayFast.packedGroup 6 0x311c31b50118ab634ec6ff52ab8ab645146f85115a3d64b347078dcaa3d72bdc7078dcb1c7d4a1e5b5928695e3384c75a536b97364daa612cabd1b823c82613c659215d47ce64f81ad18892ffe17c827b030a3f6c7288bc117fd471666f91c49b330b2c7b84ecfa46a43ba66ac85f0c4202828d9cbb523653ff60cd8bb50d964c6a626cc9f218d346668c8f389cb725cc3108e5a9c7b42f471e8f369b4f144c78a4b9d833e3c1a6eccce11bb1411e6178f509bb33b8c62e88a71e6e332c6ec8ed89b67431c05a8e88a11315dc86f4dd99a16437a8d7ce931122059c6538e951e52431a745cdab1d1538ae6d58e2b235e46826e2cdab0de237148df907c9b4336ac6d04e8d9bb23a328a2d1451d192f3e6d58bce9ef736ac7bd50179b56405a5ffcbff21113aae7558db29efb36ac7be4f8b9b563e2a7c7cdab1f1d3e366d58f8ca03336ac80c4f719b563f627bfcdab1efd3f466d58fd09d8736ac7154e519ca23b0a6ffcdff1d192f1e6d58550a39f2bac8e751218b1e115a6d5cb9b1b552f2e5718c9d246136ae6d58bcb224218947078daf178e3dc482392c1173a369c6268e611ffa347466a4c4d989a339489086251c1e36bc8238f71258236ac5ce8bcb178e3b3c6cc9165133247cc0058df50caa42d2767d1210c4a383c6d790471ee24b0468e8cd4a3e748ac62651219d1a2ffc7b8912123e62bac9608dab1b8631349b58dff1d9e18dc6138c2517962f1c8ac8dd315e247bc76a858f2412473c8f58c8b18ea32146758999222a4aac6d18d03229a404288ace8d1b5637fc31b823f222a41f28e1cd0323852bc66e18ecf23e63dc489091591ba62bac9608c4d26d62bc476a8bff19da2bac7678bf717e62f2c5e39209239e47ac63a899902a63cec8a6c95709fe37d46db8f3517524bd28f9ce8d1b56370c6de8c4d26d637fc8f98ecf01de18dc6138c251da63b548a68dd914c63dd483e8d8d23de4dcc9858b0b116e371c0bb8462a61734543b28da3183e3cc29b9cd2516173a346268c27184a37fc76a91f3229a37646c691ef19da370c6de842f1616468454c8cfb22d6493e6fa91329b1b3a345318dff1d9e0f146138c251b1a493c9b98b3916d634ec69f8ae1065a0fdc7518f94a29b3a345ff8dab1daa3dc48908c4d0caa4b048238daf26d637fc7678a5904b6309c6128bcb178e45349858dab1da64dac31b92271d1a3b4c76a8dc31bfe309c6128bf51b2a0cbc3bb8dab1da6306c9b58c4d229a3b546e18ecf01de2e748f18d151ed612a43408fd71da236d4310807d1ba616ec14651e39b2a0cbc3bb8c1b1b564dac626914d173a3cc47eb84a91ed52fd68f786b91a3a3b3c077837b1bba3b42913c89920f94c2e6bd92f522d6323c67291eb23de46a4635845b1dba4c2c78d4ddd8c421024050524981824922798cced19f63cc2890cdab26d618dc890907d1bba489c5318ed49bbb3a348f98dd91d1a3b3c52c936b1b5618dc890907d1bba36bc5fa91a90a7e30946ff8c2723c6433c64190cd194e1e6c0928d3f1a76457c7698d6313720dec59c8db51df12fd66268ce517ea2af4915519f95c60dfc78051219daa3a348f991211bb2467c767879b06fe3d949a08ae71e014d066e18ed30f1223047684f6594c60dfc76789090f36367c59c8f009b1b309c6128d8ca243467c76a912111323b4a890c29b1d9e1e6c5738f0097eb36ac9b58c4d229a35746bd4d639d9e04d45718fa8a33f37746d78c4d233e358c30385231bea385c32a92f517ea2ffc5e58bc722412fd691591a89ac73a345718dc323e63b3c3cd8d631a3a3b4c76780ef17ea2fcc79c8d251eca298c76a4f659eca3b526b1cdd90f2e3b5495b8ed0a24318b426a84512241467e5718dc31d9e1e6c4608ed5256e3b426eece8d1b564dac8f986371bba37648cf8d632682226483e4d639a3a33529a0cdab173a2f2c5e39340a33f467c62686551b563b4c9b58b9d0c6e2f2c5e38d9922ca26646b18df511763a9c9c68bf89d4f31345e38dab173a2f2c6cc916519d626646e18ecf1e5e32f48ac8dd2a33f347466a4ddd9d1a36ac626936b1bfe2e7431b8bf517e62f2c5e38ddd233e4dac6d58b9d0c6e2f2c5e38bf915c6370c767879b11823b5495b8ed0a33f34745718ecf0f363c026eeced30caa067c5b68cd51bba366483e9165271a26646b18df50c0e3ce25fcd34120f936666d58b9d17962f1c2db86b11b3131366268bf91b96383c3128ed51d1a3aac68e8f7117f236cc82392c11b564dac8f9919f1bb22b8c6268dcb1c1e18946e18ecf0f362e7431b8bcb178e35e47808dd718964b8c3df8ed320fa4adc4608ed0a40721ec768519f9d564dac8cf8bf91b66411c6268dcb1c1e18946e18f712582480c68e8e8d184e30946d58dff23de36f42178ea715c63b3c3cd8b9d17962f1c5788f011ffa46a46748f211a923ac28cfceab1d1a36ac9b591f31bfe2fe46d98f71208e4b0468e8c4d1b96383c3128ed5233e37645718ecf0f362e7431b8bcb178e3c046bb8dd718964b8c3df8ed3113241f28cfcae31d9e24243cd8dab173a309c6128bcb178e35e47048dd71e0234fc6258d3b162248ee5b5923aa51332944cd9288a22b102488a86b9233d2fe67468dff184e30945fc92031d892fe65fc91eea1ef0a548614b4f969e2d4c87b520182da48046c8501197ee2fcc63a8c731e76) (q (ReplayFast.packedGroup 6 0xcdc1658d891692368a8fcd36b173605b49168d9b1c0237fc7028e93112245144be8e2523be36a44a291af1c0e3a449a88e8b085e36f46e186251c1e31a46e781671fca4b848f290c526de321483e91f926d605b47008dcf12fa4514749889123ca4dbc83e922d1bfe381419b82cb1b122d246d151f99d364c048458e991b4a372c6c08d7b025637d43ba8f231cd247e467e8d251d822cca87ace8d1bc22dac7de5183a116351c9604fc19b5e42347ed8e9b18924b048458bb31d5a372a599ce1b1791362660b8d8896632e6c6d7908d1fb64c045718aeb21021bec96051dfa6d648b49a8816d1c0245144be8e251bfe38147488dcf1d26224483891df26d605b47008dcf16622e6c9b5816d1c0237fc57b8dcf04f641f45998fc11bc23a34702922d08a22c347038e9126a24514745842f1b7a370c3128e0f18d225f471281671fca3fe42b48c17241a305c2b48cfb0bde25ac7e490911b82345479091830f0a43d467b4b319692368a8efd2e123be05b46ff8e93112240cc6f08b6b1662499a8efce8d1b36425483e91db23be321c6428fbd16723e9a6cdd36b1c02373c2b48b491b4542565cd936b02da380470391451d1610bc6de8dc30c4a383c6348dcf212a4dac0b68e011b9e305c5a48da2a12b2d246d18b870eea361c1658f6aa63f3f6c9604b87973633ec70091451d1610bc6de8dc30c4a381c9558f231d3604ac6fccdf921152dbe8458e9a9f832e6c9b58e93112205b4700914512fa38948d78dff1c0a48b4745842f1b7a370c3128dcf0ab640cc8638fc1167a2dbc5b58da31d1a0b2c2b48f6b065e25ac6ca8dc1240a4aac8d151af990e2e048634b3382da2c3457c914512fa389456a8ca70e5a0de42008efb166632245c391ae966740cc5998166a1eb2e6c2b48fcb17923a6437d92c2a45b05b48a2897d1c4a37fc74988910ab640cc0b38ca722a6397c8d58c9f195648b477d90c7163636a45868b1116673fc45998fc09b5305b48a28ad512fa2b5c8024b31990e3f026c4c56923ce36247b54c6999de33b474d92279b96422a9a8c16d228a25f47128e93112232749a892271702433a913c16d228a25f4712922718d23274749889102ce25f465392e124363bec5c28ff116623e9a913c16d15aa4514749889120e23b74913535182da2b548a29071125a282c913cad71f35398e63b8c6b1fe14aae19b91e69d234dac0b68e011bfe3a446e792ab20fa398c7468b9b02da38048a28e8b085e36f47038e9300c635b46f79191244d2cd66de8def244f1e5c44c88151c22489c8414e6382da398c932855b1bfe34ec56b8ad519362ca47498097112245140b38ca71a2637845b590c7166a3a5c4aa9350a5572b5c56a8c9b02da451483891df05f209ec7cd51cb9b9e472a932cc231c0a37fa731cb7516924dac64d8e93112239bc0928e6302da38044be9145188a499474692ab085e4dbc74891f30ab6404460c8dcf1bfe368c83e8e5f19fe36a419b91e70b2e37342688bf49b532e6c0b68e011c0e36f47858d6d1bf9398e56b8ad51d2622440b6914520e2398c5058f9a97eb2e6c6de816d1c02381c74980630f2e20548418d6d1bde46447089227a55e4b02748cad715aa326c5948e93112205b48a2907102ce329c7488e931122326c4a290c7244e05b44be8bf51b522c6417c8edd0aee178468e90f49d233e6c6378ae91fd2489c6228e91235e3ed487e8b871fe143d6819842920e2014c4be8ff502ce28643e88b6110ea08247ab8b2d260d489e56f8ad715a6326c594816d12fa2fd48a2936f206610a483880531d26059c6538add0772489c87a85770bc24c7c200909515ee282c68e8d9b1ff63fdc5b2817721a231026cdc0a11eae06fc7d98319171e3eac5c18fb4a12b2b5c56a90951926366a84ace91263e272c75b840102da25f40b38e9320e240cc8a28ff7260e22440298429200a3b7458b8c41171a389401185e116ca06fc7ab8d1d0141489e9839145194e3fa47f887651702489c84a4bf5a28a008c913c1ad1c492c2e73a92c0a6e72ddc7dd8e011d1536365a08b470a8147865bb8b7923c13dd618f8ca3219536ae5a18b411e2942166dc91271d1531c64038c711c352ec69b58bfb1b4636846a08dce95e712a47b88c191ed546be68991ae9d2b321c6c8521d9602487259acb351d2948fe571923ea68731bc9a1511b8f76446a629cd131a62314a6a5cb771a953b9614a8ee4a6f732849bd509b918a23bc84d4ed79a123b5a8c1cb7723053ab613c8eac9d1f34c47474b2599d22684592539395ce4e4a8c7cae3231d44ee89d92be9deb2bb46348ef4a53f33ac94f510198f64402875cc7b21d5441e57991069df72bcc77d50fb977a43ea854cbb121512fbe5d88beea14f2d148534c65968a319261ccc390c6d373e6e786369d934214764505d99c64172996cae32659481670792049afb34d46be52b999764ae25fecbb317f9443e204910e99ab298c66a4e21998a38828f3ccfb23cd367665d8d9c9fb336ac7ec506198d64182984cce12611317e2788c5ea0cb085c83251d38182474a570c70915c12fce24190ca979718b45e54e9199263a42953cc71254d4abe57392aea2bb2dcc8ae52958aee4a52910c3f324412fde6508d90a0ff128483f4f4d95c63d328b4cb9922d145363df8f9ea3e347c46a351759976113c8ba4c479d86) (ReplayFast.packedGroup 6 0x337c97a8d5f22ca2ccc316921a9b67445464d8db2a43f4d4464d90ca979b0fcc5b5809714f23bf292fc09b24bd3afe65090caa663328499890caa383306c7204ec59a5a38046ff855b007a3a3460d8e4119d2088c72f4d499b1210bc6de85e11ad94e367008dff1c5e002c7538cff2395359e42483eb1ace3daa5fcce011532472a753cc1b17d238046c38f6b0e76472c8eb809518b5390616591b11c823daa9a0cbb9177a3f527b2cff71932451401a84991e5631fc6558ebb1c49358e8299049046a19fc5f7515f983e340c847526b8726472a572cc6f08a22b946ff8fe7260e4c5c7f59277170a476c869527795061c9c6539145219e433493b926a9e530d1474193170a4146be9b58e011b9e37fc8ed8de120fa22647464c89994e2c445878fed19123ca48d74c2799fe13446108cf319da2a6492990ed0eee309c8eb4db585f247928f1cefb1fe1355e6ff855b1a5a366c72f832d1879404653c8c56a5e74dac5cd8e011b9e37fc703919125e63a0444c86fb20fa4b048ed9198a5e72e6c9b58e011bfa35a46d28e0723222d2c60d8dcf1a3a226437d837b20fa4b0457190d125e631bc7808a831fba3fac7f48d270666035468a90db20224d5467f90f11a8a0e4c84952f39c0235a46d292c121a22b8c6898d89085e381c56a8dd523a204fc3938fff200238b497989731aad4bce7088def25e64d5497f8d44a5e72e6c5848e011b1210bc703914525e63c2a868ce011c0e1efc41f8dd49ff714dc981509590d2426c7d451e998de09ec8f44d899c0245147455205917e43028aad15526d536866a08b491b412cce9608b9923e1499e7468c391a823b0a6d8cdb123e1472e8e5936a962b2dfc7178dfe9d232b5c56a8b7905f209ec7cc4e0b998a1da40fa901919e633fc705535197364dac0b68e011bfe4d445bf8e2f1c0e4514745842f1b7a370c3128e0f1b5e42347488dcf1d2622442ad897d23e6397c58a936f1bc241f474692671b523b746348b3309aa476417b8d6f102a4b02599d36b173605b47008e071d22156c6ff93511d2622448f98e5f228a3a2c2178dbd1b86189470792671b523b746348b151bc23a346cd8dcf12fa4dbc83e8b7f1c5e33e40318e6f16662e6c9b5926702da38046ff935116fe38bc58a8de11d1a30646e7897d228a4dbc83e855b1d2622448f98e5f19f23a2c2178dbd1b8618943ba85971bea373417b920525992cce79083371f822cc65988d1d23a1499e9b58b9b02da156c7008dff26a23a4c44891f31cbe2c546f08e8d1b362dfc7178c191b9e25f48a2936f20fa33e40928e071d22407c9338b9b26d605b42ad8e011bfe4d44749889123e6397c58a8de11d1a366c6e7897d228a4dbc83e8b7f1c5e33e47038e8b085e36f46e186251c1e36bc8468e9114162c3c2288c69249e2ccc7ed88152581499e7379269191e32149338ae51f46349c92990ed0bde165c7b58f231822300462d8d151f2d499e5cd816d1b3638048a28e8b085e36f46e186251c1e36bc703924f1ac22ba45994d619b5e42347ed881525812c569b58b9b02da156c7008dff26a23a4c44891f31cbe04948a28e8b085e36f46e186251c1e3a446e78e07012e31148d590cd191e327458a8b9b26d64d440928e93112243346228c9d191e05b47008dff16fe38bc2ad91f31cbe33e48a28e8b085e36f46e186251c1e3a446e78e07012e25f47fa903315ee2c2417c8b1d1632135483e8d61084e3f1c699922d1a5a3bf45978b67041135867468d9b1f82476419b82f71e424b343ba8df524092c566d4827b08a241f458a8d2d1b363a342138efd16da2da46d18a991a8a372c6b4908b1bfa351c840834925812c565cd936b02da38046ff935116fe38bc6e78da904f641f42288b0f15f233e470391451d1610bc6de8dc30c4a383c6d7908d1d22493c5998fdb23464b046d28dcb1b0246746bd84f103461ddc6fa8d4d0eea2f9479086c91b992cce5cd816d1c024514745842f1b7a059c19b8f21000e36dc29b8e9f1e6e4b0c6b68cbd1d32477e9838bc8a49f2c1c8f591f122ca4b0419b924f253d48b66d7908d1e461dd40038df51b6e417c19b93191ade445494f92c0a63332ec98c9130a0bf3a6c82f908aa3b32e6c67c8e01228a3a2c2178dbd1b8618947078e071b363f0492a833723b14d465cd936b02da38048a28e8b085e36f46e186251c1e3a446e78dff1c0e3a4c448897d1c0a38949a8922d18d2477c6938b8523562ccc0b6914512fa38948ef8b8b170a37fc749889102ce329c58a8b9b26d63a4c448816d1c0245144be8e2523be2e148d58b8b1c0e3a449a88e8b085e36f46e186251c1e48b46348dff1c0a36bc8468dcf012e2bdc4a291e51ac2135483e92671736349c6e186251c0e0cdc6c48d2d14f23bf2933cfdb1d363124960908b17663ab46e54b159b522c4458a90cd24ce320c7944b339d1a366c599936b02da366c7008dcf01aa425483e4b339b52479417c84d51f8241f419b8d89a1ea4b048fc92cd17661eec92b51f99c1e36946e58d81253e04ac6fa87751cd143d67078daf1a8e45cc8458da51b9636040958e69000e36dc4cc9130a3bf05b4700914512fa38946ff8e93112241c48ef8da9128a46bc87a8b9b26d6477c6d4816d1c024514745842f1b7a370c3128e0f1c0e3a449a8922d18d237fc7028dcf23f20be426a907d1f82)))) (q (q (ReplayFast.packedGroup 6 0x38046e78dff0ab62d246d183931d1a4e6c5a48c9f194e04948f98c53068a148444891e3167241dc83c906d191632bc7f4901123162b829cdd2651a7632ac9438b6b23c645e409a90c6a487329c09a81ab22f23bf28f1cc7715ae2b548a281610a422244802906d18de3d948f14c89a6d636cc90f92f70caa330c653846d172e38046e78dff19da2fe46bd83c31bea379c71a8dad265e3a346f08c8924864e6c679926519f2049421392751b462d34798930b17be157c794807d184e41f48518cf9184633b46bd8df50eea22ec1e19013133214dc6f9919700ae384c79150a3a1463e1c8e6840d1e963d446998d2920123bc40b08e9121994c2e5cd8e01243e4bdc9978e8d194e19546d98bf919da35ec1e18d5d1bfe3784921939b24ca109c0928cf31b5a32246fa88bb1c6a330c2368d89085e36f431c8f8517aa0ddc985908117d637f413c8ea525be405401a866d206a345c7d94f29973636242178dbd2102466475692c2a4eb380490f92f7265e3a3465386551b662fe46768d7b078635746ff8de124864e6c9328427024a33cc6d68c8919862c246c4842f1b7a2da46298efd190e28348bc8c7916561d947c2930b21054e6e6d6846d161237fc2ad8e2f1a7601945b58639165645e453c8efca2f331dc56b8ad5228a1ad4506900515d23a5a921d21f25ee2fe46768d7b1bea1dd47008dff24862e6c39d8d2f243e4bdc6d98ced17f235ec1e18dad1c024cbc7468c891bfe37846ae8df5117638d46618d89085e36f467992651f0a0494985908117d637f413c92df068a41dc68e9010a48738bc61691cb19f63c8a96fcd691b4a2c248d590cd1d4a4e5c8d1530b97362bbc7008dff243e4bdc9978e8d1bc236242178dbd176a4c2c6b692dea6174dac7008dff1bc24bdc5848ad71b9e2b548a2930b24860dfc8c48f9918de3e5a921cb9b1c024bdc7038d89085e36f46e186251c1e36bc960917318de37fc6f08bf919da35ec6fa88bb24862e6c9b58ad71c02381c6c4842f1b7a370c3128e0f1b5e42346e7827b141641f48ce91791fb5490e8668c67068945e629b917899132e6c6ff8de10caa329c2368b0918ee2b5c6c4842f1b7a2b548a2855b167a2f845f2922f0c7234bc77e86b5141a18c4802903515d23a5c09a90cd08a2322475692c31a763084840522f97362f946c4842f1b7a37fc0328e2f1d5a308484092dfa3324b0a997cbf919da35ec1e18dad0caa11b46ff927717c230647138e2ea4ef2fe46768d7b1b2a0cbc6fa87750eee3f247008dff1ed60b2c71791cb24a633e47988f210d6649ce03c8cf69b672e6c90f92f71b1210bc6de8e011bfe156c6968db31b4a35a46fe90811ada298c7468c1b0812397c8b587771b2a0cbc7b582cb1c5e472c92986b31e6136ce9b5921f161236242178dbd1c02373c703908b1baa36cc8408d6d14c63a349398ae91a8e37fc8ed827b24ee1bec99792c0a4e7226483e4db397364dac90f8b091c02381c6ea8c6f15d2422c69692f71b1210bc6e78dff1b66298c7469273173637f490f8b091c02381c6ea908b25ee466422892df245e4b8464e8ea5232e3a6a939d2c326f209e46fa88bb0c1a1bec7398e11102a41f48ed827b09ea4bf474d853719d63d8c9398333248536ce5cd8e011c0e422c6a38d89085e36f48418db308da4de413c8bb51aba00447b04db3a58246bc8cc52fd94224bf48cd52f797364bdc6d98b091c02381c8ad8dd5273636242178dbd210235b45318e8d24ea2ba42288f2915ca2a0c68e8f00a4eb1bec9604db39bfa36cc73f52f7973638046c4842f1b7a370c3128e0f1c0e4bdc6a3908b1eb6372a97bcb9b25ee2c247008d89085e36f46e186251c1e381c93a8dfd1d3235b47ad8dcb1a8a422c6ea8ae92452323c64e8c931d3636048ca92c108a23ca45728a831e9e26e48d790cca4532c247008e071baa31bc8459229245e4b045da8c5f26d638046e78dff15f62e6c6378ae908da36242178dbd1b8618946ff855b176a1eec7b08769002238d462e9397235e360420091ab24da05844488e5f20da3d9257dd2c108a23ca486791db22a60cdc83e52299d36468c914889120c645fc57d8cc6a4eb4d4473f8c9b2195456e5cd8d89085e36f46e186251c1e36946e58d690bc235b46fe539b973638046c4842f1b7a370c3128e0f1c0e351c8c8908b1ada17846e5519587060ddc29b8bb50f7646548d9517d976a317a914d1af219d48be57484511e522b948628a83245d49b69b58d89085e38046e7833702a641f45e4827b066649b29cbc377258a332c9844f5ba6a23d6a8cad11b0ed2332c8ca52f797364d446c4842f1b7a42046fe8e7f1eb7326c865527795d21e4481092769b674d446c7521f973638046c4842f1b7a370c3128e0722a245a46d28c15243e2e6c6d98b95172e38047bd8df522d236946c4842f1b7a370c3128e0f1b5e381c32a9379238a4bd45998d8122ca2b8c9928f5aa43f445490f85e11ad936ce5cd8b95172e38047bd8df51b1210bc6de8e0722a2370c3128e0f1b5e2b5c6ff8ad5228a156c6968db31122418c90f91150caa2fe497a8e5f1ada459464f845b18d645fc7328a0b178d36ce5cd93511b1210bc6de8e011c0e454484091af1b8618946d98b9b1c0236242178dbd1b8618948b48da51c0e45448408b95172e3dec8d791ab1b020e0c6fa8e0f1b5e) (q (ReplayFast.packedGroup 6 0x32ec94192f495a74dac6c4842f1b7a38048408dcf15a63a646c4842f1b7a420442d92f71ada38047038bc11ad2369471f929d1d3236242178dbd2102216c97b8d6d1c02381c5e08d691b4a38fc5db8dff0ab6349c2278a071a762f241dc85bb1c6227cc03a90311606407c2f09088960739fc9cc8ead1e16323c0858f1aa53b36747858a1102164a7473f8b03021628441dc8e1f077237fc2ad907718ce2ce48018e0124ca1bec7468a630aae3a3a801cd3b19662ce47009145110e38c425d89f30df635fc9408e8c9c3f19744f486971e363a1c64388f5214e3872581cbc9160641dc70f807d2395387e9b58cbf17823804703885b1b3a3c2c6b48da51c7e042c94e8e7f04f2195450891451c3e37fc2ad8c8f194a357c72f877719fa3f346a790031e79387e732847f1c3e4dac7008dcf228a1ddc7d28da30df63a3468e8a63187d387e9bc90b51a5a337c75286fb10b216247468d1d187e387a581cdff1b12156c32e8f1b1c463a1c6478ca51d4a23d46af8e5f1db637d45fc831119fa26845814ad3869241f261fcb69187d400e7a289a117e12c0e3ba8f40a5ef36242178e011c0e31ac6398f0b1792281c6ce521f973638047038d89085e36f46e1921f25ee3a0460a8e611d9a3a648408b031d4a400c9608ad31ada2c247008e071b4a375499b93551a7a4c5c0b35337a32e3512569d36b160638047529003258210341bb8b091c0e36946ea8c6f15d236242178dbd21023a645698dcf1bfe156c785912d253235146b6934f266e4dac5698e0116964cbc9b58cdf18de2ba46c4842f1c02373c3bb83c31c6a4b7466693271a2a01f47f4906f17922a0c7d3919f256e0ccc7468e110f2e41f2993d36b183e2d2c56993272122467c7d8532fa38a301c1c99327233e3a3299bcda30eca3fa454187a1233e4cdc7468ca5265d45ee4cc917a9f630e4c74650039b1210bc6de90811c02381c8ca8f0b1ada2ed45848e011c0e36946ea900326d62c247008e071b4a37546e78cdf1a8a462c1a4907ca007400c9b58e011b9e462c1a4907ca0073ab46a24ff9a54a409402d519599c24652581d36b161238047038da51baa31bc5748d89085e36f48408e991b9e37fc2ad8d6d16063fe429b8d89085e36f46b690811d3211b4700865513324bd41e190151a2e3ca49609003006a195497a8df5117626646758d091b1210bc1bf8a791f624c1c5e48cbd1a713ec65318dff06e2283438b8fb10fa202849528499037e0ee47ab50039d1a3a646c4842f1b7a2b5468e86fb06f64b046b68e1115c64adc43d87271ffe40047168e5a9ff335142f09355178646344be816720e240cc1dc8ff9200625fc2148c65179232f498b92c1176a446c62f8cef1a4a08fc0c78e5f20fa3b6c24c8f6502ee3dcc37080a0960738047038f0b23964dac5848e011c0e36946ea8dcf16064dac64b8b091c02381c6ea8d89085e373c6ff8c891d1a298c53c931d25820d2483e8d1d0e664a945088e11012e419c66a4b039a8a4a649608349231641f298bd36b15d22b5c6c4842f1c02373c56a9145262e2c0c958907c9e532ed4963539b992e2c247008e071baa31bc6ff855b225a4c7478d8e8d08b64cbe9978e5ea317024c94e531d98de2ba47008e0706fe44b498e91471e01322660f8c6f1c0237fc703855b24ee1bec72f92c108b644b49a78f1a9b672e6c6c4842f1b7a370c3128e011c0e32746498df99bf23a6a97bcb9b243e4bdc5848d89085e36f47008dff1c0e156c6d98c891cbe454c8c5939b1e5237d46ae88bb17d6487c58492f71b6632248c58dff2686487c58492f71b66156c6ff8c891cbe454c8c5939b1bea22ec8f9889120da0cb461e8d2524ea266429b8df2a4eb36cc2ad8dff1912397c8f9816122a622448368ad5243e2c2456b9145200a3d9483192f7231649d41bb9046a4eb2e6c6c4842f1b7a370c3128e011c0e49d29a1ce0500ca411a5f5d08121062fac6fe8d691b4a37549a1926523e60584448906320da3d941968cc7187a3c2c6928e9ea687156c6ff8e5f193e454c5848e2f26862eac8d190ce9e53487c58492f71b6632248c58dff22a63ca42ad8dff1912397c8a98db3243e4bdc823936b193e330c6538b0915ae38046e78dff15aa451468880650abe48bc8638e2f1c0a05841a28521112233cc802907720f241b47c28ae918de35746bd8fe91692478c1968da3195e30f41c990db07ee4044746518b9736156c7008dff1cbe454c56b8d89085e36f46e186251c0e2b548a28cdf19d6462c0b08891200a418c8368f6524eb36047528da51bfa422c6b68cc71d35462e5cd855b1bfe397c64f91531b1210bc6de8dc30c4a46ac8678d811b4a468a9a1c55b1bfe397c69d8cab193e454c65391e29e3f3fc47958a3d1df5411e58492f70ab637fc72f9153273637d41d688bb1b2a0f0c32a846d208e266429b8df3232640547a88cd9197a21ac78f850b006238bc61090eea08f156c6ff8e5f22a62e6c71a8c9f25ee1954653846d161236242178dbd1b8618946ff855b208e2e6c64f846d16122b5c6c4842f1b7a370c3128e011c0e2b548a2812523e60cb42fc81610a422244802900920da31bc6948f2b1eca3d44657840d1b023a946d28dfd2116468c6b68e9b25fa4d0a823d2651c0a34ec65591e32356433c8d18da51b0210348238f4aa73735ec9b58c9f194e) (ReplayFast.packedGroup 6 0x2a0c95b8d791c220dec74652a1801648ac5f15321a22a372c6a28bb7211638fc6a3932120fa4a845cd8d89085e36f48408e9917c6344c6e186251c0237fc70391450ab6342463590b9021638e46c4842f1b7a420474c8e011bfe1d847aa8bc91a3a1bec39981191ada3a347088a6307721e247fc8a189c73496c71c8d81191e33a42c488591cbe026c78c847f1dee1ccc7084e399d622f8a950ce9b19ce32ec7118761157a45d487c8c5d1c5e349c98c8d252542015c6b68edb26ba133425d8e3910aa365c94092fc9b2f347478a52a1973636242178dbd2102388c5f18ce7157a317498c8d25176e32ec3b090f91a4e156c6ff91751a7638bc74c8f551792410c6e186251cbe2a549508c991b020e0c3858ee5015a365a950ccb31b1210bc6de908117c638049508e8d238234b437d8f471ada4b043cc8ae3260d4bf67468d9b2381388e7748be2a6432e6c6a38bb717c6344c7008d89085e381c8a2883b243e3a6c1a490b8a43f2f8c6738cbb21f21d8475850d7970a435a6bad22b17c52b4e5f18e011c0e35a473f8da519ca45a471f8ad326722bfc6ba8df50016487c990902d00c6418c7118ea5052a393a90fcb9b17c63ba49804d75973638047038d691b4a2f8c73f8e3f15fe45a4569865519ca37fc2ad8d75215e487c9808bf918d640b472f8063194a116c97e521f973639fc5f18e011ad236948b4933915a6195470392f91a2636242178dbd228a35d498090b921054bf68318e6497c72e6c6c4842f1b7a2f8c74092fd243e46648d79082a43f2e6c5f18e8126a2380470391911bfa487c5e08d89085e36f4960885b1ba249dc63a8c6b26024e643dd8e7f1ec23adc00893651d4949de5cd8e011c0e2f8c8c892c117362f8c7408dfd24ee39fc9a88d8e97fb32fc0848bfca4ef4dac7008d89085e36f497e8dcf24ee2e6c5f1921f27324c046c4842f25fa471c08c8def17922e6c7008e07243e2f045f18dfd1ad2369471f8e8127324c0476e889120c624b464e8cc319e237fc2ad8d21197e451c5cd8e011c0e487c5e08be31bfa35a46d28e3f1d024e649808edd0a42058464e8d89194e31dc6ff855b1a1e337c77d8d5f1fe237d464887751a3a491404d8e5f17f23d02922cb9b17c63a047008dff23b6381c90f8bc11bfa35a46d28e3f1dba40d405485211fce05844968b0720622e2478251479d4a162478c809b1cbe33b48b38cfd264a1dda8e3cb9b17c63a047008dff23b6381c90f8bc11bfa35a46d28e3f27324c0476e903501522244831892d193a3c645918d1d1e3949de83e834921054c9687d8fd49e8334945488f4106223b6a97ed36b17363804703921f17822f8c6fe8d691b4a38fc74091911b9e37fc7df8e7f25fa2e6c90f8bc117c637f47408fbf1cfe38047038d691b4a38fc8c88d89085e4c94739927702122f4c5e48c73238e2e6c63983b91c02381c90f8bc117c637f46b48da51c7e3a04571914726c5471e96092c71d5a4c0466f90651d4949de5cd93251ce6487c5e08be31bfa3a047df8e7f0caa38047038d691b4a38fc84591911b1210bc6ff927718d63b748e3834510963a0c5e4902d197e4b0442d827917f949de9808d9d25ee46645f291531bc249dc74652fda0fa476c17c919925824e6497e9300a64b2e6c90f8bc117c637f47408fbf1cfe19545db883b25ee0d249924fbf8bc23d6a5f1cb9b26d6487c6c4842f1b7a370c7008dcf21022b4c7308be320fa35b47008fbf11323a327dfcb9b1f7e20ec5db8bc1160e2b5c7008d89085e36f46e186251c1e37fc7038ad5228a156c5318de114f23d6c9228dff1bc2298c1a290771a3a4042922d1ab248a323c64e8c9f1cbe33ec92b8cfb183e20ec5db8e011c0e494c87790ed0eee358c6038f4322d632ec5b752579c5e34ec5b58efd0d6a401492b91e509aa422c6d2915b1b022fe4095922ca48b37fc6f0855b218e31144a29265248a490a5b7d15b16dd3efe70091caa4af25146a390c71dba47946478e9b09aa0cdc92b87bb25814a865b5870925423efa5f1cb9b160e2f8c7008dff23b636242178dbd21023a645e08ad71c0e2b548a28d6d27222c1c5f18e011bfe476c70382f923ca14847f2935d187e0d1483b8e011bfe476c2ad9003253a2c0c74686b91c3d2c0e1a290771c0237fc8ed855b2042397c94e8b031d1930fe8ad908b1f4a4bf46ce53919bd23fbc582852100ea466c9ae8d9d15c623149c852fd98d64bf27d2cae3027e23147794d9d9a8e4b0442d8d9ca00738046ff855b14c610247468e1f9cbe2c0e60d9276a53b155c8085031a28a43547898e24a04322448368161228a327c61e8f4719560cb4712515b973636242178dbd1b8618947078dcb22b63d6a6cecd471d363674960535d9b1210bc6ff855b1a4e113c5038d3b179232cc1dc8c7326b92f8e6ff91db15ae2b548a2879117c640846da4ad3a6d636242178dbd21023a645e08e011b9e381c6b492f91b4a38fc6b68ad325822b8c818883b140e4a7483e5031978240c46c4842f1b7a35b47008e0725f22b4c9608bc11ad2369471f813f15c64d5468e8ef2a06339fc32a8d89085e36f48408ad3264a4bd46fa8cbb176e439294ecbc91cea4c1c5414fb59c0237fc8a2855b25023a3460d92771cbe2a544dd8fb4a64b2e6c7008e0725f24b045718d691b4a38fc6c4842f228a3c2c99290b8a5ef))) (q (ReplayFast.packedGroup 6 0x397c6749253243141e68b98f9d2582266c8304eb99e1631247ed8dfd167e2ba463792c10f7e4db40b38e931fd63fa40318f4f1e0221a491952b19e4a42046fe9191260235a49608ca11b4a2b8c99d8b0b1c7d48ce84d8e96a6db2b4c6a4908895a72e6c9b58be31c0236242178dbd1b8618947078dcf1bfe381c2ad8ad317822c249b68c8f19ce33946748dcb1cbe422c6ea8d471d3631bc91992c1225a4ac45cd92331b1210bc6de8be326da33946a28d691bfa420474c8ce715a6066c86087611d720ed2958d07d01364ac478d523397364dac6c4842f1b7a38045f1936d19ca35146b48dfd2102373c9198b9b0ab638046ff8be326da33a472f8d89085e36f46728d451ad237f48408ad30df63a345848e071b8618947078dcb1baa2ba4673908b1d36024c8ff9078a4670d2483e536d97364dac5698bc117c638046c4842f1b7a370c3128e0f1b5e373c703936d20fa48cc9a2809313364b348b99370a68b2e6c9b592331c02373c9b6907d268a2b4c5e08be31c0e36242178dbd1b8618947078daf211a312474d8fdb0f7e422c9b8d371258148ce9b58b9b2466002c6fa934f1c02373c9b6907d268a2b4c5e08ad71c0e36242178dbd1b8618947078daf211a37fc2ad8c611af64ba46968bf91cbe3ed45848ad71bfe2b548a2855b18d6026c6528f1b08fe26f43f3900520462ba47f580d51a763894753925e9f6b3c2c624919d1bfa2ba46b686b9118a3c04393879100c63a0c81190671f6a4cb40504c61a6d62e6c919800b2096354c3b0934f1c02373c9b6907d268a2f8c569819b08da2c246c4842f1b7a370c3128e0f1bfe381c8a28dcb1a8a422c6ea8d691a8e3a6c6fe8e9918c22e849528d05196d4a9696086fb1f063a346b68d1d0e6634a45088a631c221e2495286b520ee4a041838f1c98c34dac5cd8e011ad237f46378ae91ce2373c83e8d89085e36f46e1862523664b049588c610706360464b8f1b142235b2630d36b173638046b48dfd1d32373c83e8be3033611b46c4842f1b7a370c3128dff0ab631846528c971cbe36042068ee51f060c440958d291db638bc5488c2124a635b46939358a65b2d9461e4c61885e36f478d8a111ad94ac66378ae9167e31dc4de865d0fce3a0c6338feb1e023d3c84d8869205148ce5f18ad3033639e283ccca5013631ac3848f1b137a1974812902320f2319c94e8eb31e8e32b486d534fa6d62e6c7008dcf26da41f49a28be315a6066c5848d89085e36f470390811bfa35a47858e7f1b4a37546b8934f1bea002c861534f9b1210bc6de809318d637fc2ad8d7b17f2420c72f8a11269e48ca9b6cb9b268a2f8c569819b08da2c245e08d89085e36f47008e071c9e002c3b08abd076a37d4822918526da2f8c569819b1c9e002c6fa8e17076a1d849a2846d1b1210bc6de8e011bfe3a6484083491d72195485a8ba1268e142c7178c2109a243bc67f91caa6db37f46b48f0b1cfe369432a8d7b216a37546b88bf9174244b49a3850b26da3b9475292b11c02381c5e08be3161235c48968c6b1b12318476d932d1bde19749cd52b1a1064d3c9cd4eb9973636245f18ad3033611b48c28edb16122f04700842f1b7a370c3128e0f1c0e372c6a2908b1baa351c74d8ae918de4b048968c611ea210346c08c971d72197474192b098c337fc2ad850b1c5e30842689253265a397c32e8c60a68b2e6c9b58be315a6066c2368b091c0236242178dbd1b8618947078dcf1bfe381c71d8e431876372c6a283b5211637546b48d4715d237f4840921120fa142c7028e991a5210bc6de8349230a051c6b692c11db6384413492b7061e21ec0ac9344a4233804703908b1a8e2c246ea8ae924224dac6c4842f1b7a420474c8be31876002c1da8e431a52066c2368e011b9e37fc97e8e2f1c0a2e3c753907d069246140a38d6d25823b6c7088269256e0c3c43d9344a42336242178dbd21023a645f18c3b157a31747218d290a6e35b49088b091c02381c6ea8ae92116351c5f18e431a520e2499087bb26ae231496052119db60ca49088f6326ae34942dd924b1e6d3d8e5f18c3b157a31746c48f6326432c247008e071baa2ba48458d4717c6390c6948d89085e3ff47fd92c1197a43445e4833326b14d5e7008e072116351c3dd92c121a23c049ab8f1ca68b4d1468d4ea797c638046ff855b1376159472f8e8d19f2366c75352fda6d62f8c7008dcf1bfe156c611850b1a7641f454a83f325fa397a569cb9b26d62f8c7008d89085e36f46e186251c1e373c6ff8e07228a2b4c6fe8e9921024c845cd8d89085e36f45698dfd21023a645f18ad71c02381c6e186251c1e36bc8468dff0ab6339432a92a11bea42bc6af92f5216a34b45fc8d6d1cbe38e45cd8be31a2638046c4842f1b7a370c3128e0f1b5e381c8a286b91f4a31ac85c8ca51a8e47c46f48b071cca11fc4de87e720c6408c7f3885520622a544dd8e24a063042c6528eb31e8e32ac8184fa597361ae456b8e011c0e36242178dbd1b8618947078daf211a3a6c8ce8de9118a3e94393879100c63a0c81190671f6a30f45b280a09c7338e45cd8e0117c6344c6c4842f1b7a370c3128e0f1b5e381c8a28c6b2172116c6528d4723e237a45838d751cca1d844de87e71eaa408c7f28fe717920ee46578eb321ae386a71cd1651d3646746ba8de915c61d847aa8bc9260e) (q (ReplayFast.packedGroup 6 0x472a569d36b15a638046e7906120fa4ac473988991d1a00f45848dff0ab634ec6548b6b1e4a025c8bc8e93043a437a792d36b1c02373c830907d256239cc44c8e8d0ab637fc69d8b6b15a600f468e8a791b3d4d566108dcca5632e6c68e92b11c022b4c7038d89085e36f49aa936b17364ac45f18e011b9e418483e8ad31a262e5c5ca8d89085e381c8a2832b1e4a3ba43b08fd1176e487a9aad0811bfa46449878d69258236945718dd51aee4d548414e73a6d62e6c9588e011c0e36242178dbd210246449608ae31bfa35a46d28ad31ce6373c830907d17c62f04966908325324d5478592b71cae390a9b6c19b21814ac69b58e011b9e418483e8ad3256200f440a8e8ca5632e6c9b592b11b124db47398e011b9e418483e8be31c0e10bc6de908125a245440cd885b21820ed48c28edb1bfa347412b80e5210638441348dd115a63afc1f68e5a9ba33c2c982ce43128e3db2958cb9b26d636249b68e731c02373c830907d17c6381c2178dbd21024b448a8819b10b643041da91851db6002c7388dfd15a63d843dd8d1d04ae3c2c8418e111d7e0fb41348e5ba06610a405052d1a6d62e6c7008d89085e36f49b690811bfa35a46d28e731b9e418483e885b15a6381c56a8b07176637549688f610f76347412b93012106384475f80c112fa3ffc8008e2d1cb54b469b58bb31c02373c830907d17c637fc56181f51aa63ac48608cd10a9e43e417b8e2ea6db4dac7008dcf20c20d2483e5061a0c23a4c9b68b9b20c2418c96892b115a636242178dbd1c02381c01e8e8d260a37f49878dd125e735a46d28dd4a0c338046c4842f1b7a4ac45699061007a1784746930525e6420a830d36d1736025c7008e0725a22b5c56a914512fa41c432e90611c0236242178dbd256242048c5897d012e45149408d1d2021462e37d8e8ca0c34c3c8028dd11d1a4a0468e9010a60b1bec840536d95a63afc5e1936d17364b449588be31c02381c6fe915126023a943dd8cbb260937465cd8be32562380470392d11b1210bc6de8dd110b62b4c9799083173641840058e711ec21eec9808c6b1942462a830cb9b1dd23ac49808c8f18d6462e5088e64a5e7380497991caa5a32e6c9588ad31b1210bc6de8e01228a4b446fe90810df63a3401e936d12fa3a4c94080971a3a4042968d2d116122b4c7008e07228a35a47858da518d6375459f8ae92316024c8308fa7066603547db8fdd1d4a10345f18e0115a6381c9688f0b161235a46d28dd5167e2ba48c5809320c231ac7d38333228a03547db8fdd1d4a496c55e8dc11dc6385c1c18cdd0ab637fc69d8d271942066c63b8ed9199a31ec74a8cdd1c0237fc2ad8d250136397c8778f211806472a74acf1b137a407c74a902a9fbb32846358c771d6e4634185816720e240cc7ee865d21b63da478d8b5516a608ac2458e631f561aac18c8fc6a5a32e6c5f1819b2562216c5698d89085e36f43dd8c3b1ffa3fec98d8abd210239cc6658cbd15de3b8c6fe8bc926123a9464a92d121054ac65cd8ad317c638047038dff0ab64ac467393671612066c29b8c3b0ec22af470b8ee318ba4cec6428ca3192a397c9428b9b17c6156c6ff8ad32676328c72f8c95190a321c958936718761d8429b8ce71b1210bc6de8dc30c4a3a6484092111b4a4d6c8438e2f1a4a054c6109253179235b4693936d077247c470d52859bfa4b0c6b48ea515c636941c18ed91baa43447728ccd199604ac79b8e2f239605ac60e908f250a494a99dcb9b25622f8c9b38c3b1b1210bc6de8e011c0e4cec8c890811d8a308c919800b24ca3a9c6d48e9320e2025c4bf929d1b1210bc6de908117c637fc2ad938d1b36355c6b686b91cbd4a76746929d1ad936a66c88ad2a4672b4c5f18e011a5a00f49c68e8ca6772e6c9b38b0917822b4c960933b24664b346d48da526da4aea762cb9b0ab638046ff8d3b1c5e4ac45f193671c8634a45e08ce715a636242178dbd1b8618947078daf1c0e46448b9908101aa3b1497e90cb1d262f3442a8e8d2382366c68e8d6d1cbe1ae478a51f1a03e27ca9b3cb9b25622b4c5f18e011b1210bc6de8dc30c4a383c6d78dff1c0e4d9c6a3919123e2422c8408cbb176e3694711876122ea43e47178ec526b6432c6c4842f1b7a420474c81671fca4d746b65367a5622b4c56b8ad5228a4b0457193671d7236945858d89085e36f456993551ad92c2e585918717362f8c6738ad3172e2e546c4842f1b7a370c3128c951b06430c9b687611b522c1c7e85187a4663fbc6d4918721920dd495a4eb99b1210bc6de936715c62b4c7008e071c7e434491293551ad94d6e5cd8ad317c636242178dbd1b8618946ff855b1946325472f8d8107061c2c0958ee4a4672b8c63b8b3f18de1efc7a78f01230e21a47f492331fd54d9e5cd8ae315a62f8c7008e071b1210bc6de8dff228a156c6fe9151261e35a46d28e3f21a248949b3935526b63a9465183830e16496c7728e5f0ec204ac84191751c5d4ac65cd8ad317c6344c6c4842f1b7a3804703914525622e6c63b8e011c0e36242178dbd1b8618947078daf211a2f0475c8b9b16122f045698ad71c0236242178dbd1b8618947078daf1c0e2b548a29079173631ac5f1819b16122b4c6c4842f1b7a37fc2ad8ae92532024c961906121023e9c69380d51a7630849a28ad318d6026c6a49330a68b) (ReplayFast.packedGroup 6 0x339460c83931af637d46ca800b065e430c4248f6aa6772f8c2c78aeb19fe30646c4842f1c02373c56a933b20fa11cc6ee8ddf0a8218cc69391c321d94a1683e933b9a3a1e5c6ee8e10a6cf3d1c5c68f0e96ab37a48308b5526ce49945f1832d1e1e322c575858f1fd14d9e1b88fab97c6163c68e8a189fff2f8c575858f1fd12d567008e8d183249945f18d89085e36f46e186251c1e373c703897f0f32149c83890751fca40ac81a8f2523e64a5467f8dcb1a8a422c6b48c1515d6401c2c78e9b1bfa3a6477487611b9a349c9738bc912521ab483e847308ad4b9e6398c349bd338048308e8d24ca36242178dbd1bd23b24973897f0a4e41c481a91f3252a369a973ce0120c23a346e786b920fa007c270845b1a4a30649328ec922b64d4c5f18d89085e36f46e192e71a6a36242178dbd1b8618946ff91f31eb6454c0b08d451eca3602973cc151cc235147528bc3139637ac1858a3d12fa31f47fb8dda9bd338046e786b920fa007c270845b1a4a30649328e071b1210bc6de8dc30c4a383c6d7908d177a3a6c7ed8f0b1bfa3a645e48edb1252421c3b087931c02381c8458da51b9e1ae483e8d2517c636242178dbd24563ce460a85e9102a47cc6f492c1068a3a0c7234bbd9986380460c8e0719d62ef474c89991bee454489888bb1bea4b9a5deccf31b1210bc5e48edb1a0224a48438cbd21de43c40ca8cdb177a44040218f36a1b72ebc5d6905aa6a736249408e991bfa3a047ad8e7ea50333842178bc91db6421c65e8043032a3cda8adce011b1210bc6de8dc31c0e3a6c785908b22b63982764ce0120c23a346e786b920fa007c270845b1a4a30649328d89085e36f46e186251c1e381c7648ce718a64a0474d870d211641c45e18dca9d932f8c7008d89085e381c7588761157a31748438bc91d923a646fe8e7f1e162bac2c78a671e6e432c63a9352a10f34044948dcca5032f8c7008d89085e36f46e186251c1e381c6738c531d3628f48458dcb1bd6272c63e8eba98a736242178dbd1b8618947008e0719ce33746fc50619c0249945f18d89085e36f46e186251b9e37fc2ad8b6d084e41846298da31cbe196c77e809720da462c83e928115c234947368d4525a230546c0870b210d39b65f18b6d1c024994213865b1dfa18c435a8d89085e36f46e18e071d2a39b45f18b6d1c024994213865b1dfa18c48178a0d0d6a36242178dbd1c0e436c6b68dfd23223a940d18b5517c62bac56b8fe11ffe2db46c4842f15aa451413c936925822f240cf8f01255e34044948d771bbe40149158b110ec24d541404b55a23237d4005922a9cdb3a047308ecd1ada3a94841845b09c2337c9608f0b179222bc97788bb1bea068c73650db97c638046c4842f1b9e13845e48d01125240ac7928c1d1b9a1d84915502b995a074c63c508397c62b5c2c790829d2b2f8c7008e071d3237bc6fe91911d023a9456b858f2106068c67292c11d6209e40058df522313f7665683d518f14a065f18b6d084e196c77e809720da3d9435a518b97c62db493284270ab637fc6d18e5f0cb63bf435a8ad5228a462c932855b1bfe368c72f8be314822bb457b8b3f16da109c32d8efd012e41b435a8a0d18de45e47f5832d15c20c8c09a9008a3172b5c8028a210d4e0cb48044da3a0c249945f18b6d18a6395c6d18dd125a1396e5f18e011c0e3c1478e8a410d4e37525cdcad5228a042c5cd4dd199f22fe46e88f211a4a396c9328be316da36242178dbd1ada1f6c2c78e8f012e419c50c4e5b9d0235ec6fa800b245537463ba8df517f245aa968cbe316da38046c4842f1b7a370c3128e0f1c0e372c6a2908b1ad22bac74d8dfd18d635b43ed858f1d1e40947cb4e579b1210bc6de8ce919da369e60a8d449737024c8024da3a4ca2f8c5b68c5320c236242178dbd26d6368c5fc8d45253230526d1d06126d633bc67c8e0124ca2f8c5b68c531b1210bc6de8e071b462f8c5b68e0124ca36242178dbd1b9e35a460a8dfd1d3235b43ed8e8f20ee0c1c5cd8d25066e015c0a9907d1db62f242b281051b4d368e6d28d452116351c56b91b51d0235b43ed8e8f0d6a025c318906721064b0494f8df50eea368c79052999c0236242178dbd1b8618947078dcb1a8a35a46fe8e072116351c56b8cef17c62db46b687db1d1e1ad404b863120ce420c9608ee9157a317494c8be31b1210bc6de8d6d0fb6368a94cce9f263244526d1cd251b45420e8178be315d62b548a28e47233e40145869036a36b3ba40058df51af5368e6c4842f1b7a28646b64b9b99de33e479080071c2e3ba2629c12518a54dae9b58b9b1a2a33bc67c8be31b1210bc6de8e011b9e0f542c78da3183a39cc9c08bf91a8a35b48da521f82a64e0285ccb9b217145465cd91509d9b2e6c7664c15973630526f4cb9b1bd14e0e5cd9382a3232e6c8c8530f97364c3a961cb9b25854c065cd9300a5772e6c95d4d1f97362efc68f4e379c6e4daa769cb9b1da541f683e936a9b872e6c6e14f8997363e2272ccb9b1cb13f5e5cd8fd698032e6c6004f259b464daa76acb9b1da92b4e5cd8b471682445c7694dfd973637f2740cb9b1d0139ce5f18d89085e054c76052b1997a470c03e89571e7941865f18b6d24ca109c8308d1d1b3d418604b8e9321952f8e9b58e011b9e2f8c830907d2562066c73990c106561d84569935519fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc6de8dc30c4a383c6348dcf20fa012c5848b17245a34cc6204fa18a424b847008dcf221241f48808d89085e36f46e186251c1e36bc7038edd0c5a444440a92c0a20314847008d89085e36f46e186251c1e373c6ff8e072202454c6f091db1d1a41f47d092e1141611448e58e4b255635827d0ce011bfe44048a98de11d1a373c8ed907d1b1210bc6de8dc30c4a383c7038fa11bfe44048a98de123b634d431e852126a22f8c64d91831c0237fc6f08e8d1b9e476c83e84512585460e73790c50f962dcc33b90c916522f8c5768ca714b640a46378fa29f433e84505845118d2460c71791cb1c02381c6c4842f1b7a370c3128e0f18d2366c7258b869f4338046ff91531bc23a346e791db20fa2a0c6c4842f1b7a370c3128e0f1c0e2f8c7d08c9d2396392c9558f0b1bfa358470c8d6c9f4337fc8a98de123b634d45f18aed0c7a14846538e6f0f9619dc5c08fa09c9733ec6cd87750b2e361c44c8e4a9f4f0cdc6cd8cfb23ce1dd42cb88991b0e392a7d0cc7718de3e847d38efb19194b0e6c4842f1b7a20549618fbf1ad944065838a0d0a424d447008d89085e36f46e186251c1e36bc6e78dff1c0e156c8d58fff20fa457450584512202431c6228d1124ca381469d91eb22022c345888af9194e37fc5f1855b1f02397c655926f220a31dc81c51eba2d22ccc8b291eb1c024a1c40a8e8ca3d7397c19b91eb1b1210bc6de8dc30c4a34345fc91f8a3d736448f54f818a162c34588845115ee36242178dbd1b8618947c08da51ad236046fe901d19c62fe474c812b17c62dcc6c4842f1b7a369c7918c9119fa35fc5e48d6d03b227cc9a94f819c02381c84591a31a8e0cdc96085371f014076285845115ee36242178dbd1b861894707901d1b4a372c6b48dfd1b1210bc6de8fbf1ad940767008e072116468c6a38337114e4b047c0c4f11f023a7a880cb0d162211445058b0715ee36242178dbd1b8618947008dff1c0e2f8c2ad8c87191e327c64d8e5f2202156c7008dff193e397c64d8c8f08a2282c5f1926523063a345b684271a3a3c22880ce2f1a762dcc6bf81d913e644048458e3f2346351c2858337258213c474f8bab0a6e269c6a28f51150a3602880ce011b1210bc6de8dc30c4a383c6d78e071b4a372c6b48d8117f237f409591010eea37d46d38b33253e4592880ce991b1210bc6de8be31e4633f45e493531ad9369e54280072036068c6d353538772352a6d3c40d1e953b262ad8e011bfe327c72f8c8f1c0e422c8d18d47066e4b047908e9f1b6e001a8c1ccf91c0236242178dbd1b8618947078daf1c0e366c9278d61066e3c840038db71bee3a7c6e59182a2bb37fc5f1855b219e43348ae812524ca34ea7ffcbe3228a2904938c27b24e12ef63b480111c6a31749cb52819bfe2f8c3ed8a631bc240425aac7bb10b62ecc7b04ad999d246c2725cdff182e3dac9c782cb210e38ba6c5cc17085e2f2476d8d0304623ce430387931b0e353c7b58c071e7941ce5f1858f15d6156c6ff8de924ca34ec5b9840920e641d483d8d8b08122f8c2ad8dff1bd2499469d8b730b1e41ec83a907315d6392c7008dcf17c6163c996907d081241dc83987d10ab638046ff8de924ca34ec5c2840916c2315c44c8e8c9c97150472586210fa1362e3198d8b1c954cb62ad8dff1bd2499469d8cab17c62dcc2048a950d7211cc3758fed06e21e6499686429bd32c542048be31c02373c6f48b1515b22c5460c832d081238046e78d250d72116c270801f20fa2d547008dcf0d7241f400f84e108b6349458a9281065a3c946c4842f1b7a381c5de8e9b21163ffc6d292110a4e305481a91f296ab2d547648fff1b1210bc6de897f0a4e41c481a8e7d23e6369a6f4ce8d16da43fc5068097205641b47928ae1183a37a27adce611e154a067008b4b23953ffe7008dff1b9e3ffc35c907d162a2d247928c1d1bd23a3400f84e108b634942048d351b1210bc6de8dc30c4a381c5cb9281072648445de8e9b1e16422c6fe8e611b4a3a648f99153179205847b290871b021ddc8e252819c02373c7ff86b920fa2c545a48f25183a007c270845b1a4a2f8c2c78aeb081236242178dbd1b862d549408f5b252a15dc764897d02ce39848ad8ff71fd24d4c63e8ebb1d494a0658a8e011b9e2d247928c1d19fe33146798d351b1210bc6de8dc30c4a383c6ff8e071b9635148458d691d3637f474c8bc9250224a465e8d8121de440480e8ce7182a47cc8a98f6502c12d567008d89085e36f46e186251c1e381c6518c991b9635148458d691b023a6c5aa8dfc9bd338046e786b920fa007c2708d25162a10245f18d89085e36f46e1862516da37a46518c9f193239b46a292d11ad236046fe8b55a5023a627ffcad916293eae15684a91ed540ae5b8902a95b3102456c897f20e63eaa56ccad924ca10245f1858f26ce322c7ff83711a3a286256ccbe30b1e2bac2048c851a3a2b626f4ce0120c23a346f48b551c0249949198dcf17c64d6c79292111c02373c5f1926526b63c9467f8393183236242178dbd1b86381c7408e611d324a147f28fdf1fc247c44bf9073200e4cec7858bc919d64b9c7628d7aa46734d46ff91f322a64082762cd271b9a1dda8f8cbe30b1e2bac932936719163fa2942d265065a0dc43cc8c3d1c0249946c4842f1b9e26ec942535b995a40ac3cc9366a423) (q (ReplayFast.packedGroup 6 0x499469d8409170a4cb400f9128a65b156c7008dff1bd2499469d8b8517c612846e7858f265a41f465d8e050812381c6c482cb1b163a646fe91912582391c39387911eca407c7528e7d1cfe2664675870b034642d46fa88bb1be52c4e6938d89085e2c4c6c4842f1b7a35b2589cdef179238047038b0922a237f46b48da5211646441a28e8326c64b046ce885b26f62ff413c8e7e9df348b42ad8e011bfe397c6e7907d1f422f8c56a91451fde3be458a8b1326a239f2589cb1319fe3c945768c6f07aa3fa2589cb131c024e247468b151bd22f8c5768fa11fc232b426889291e3d3be66ff8be3228a49947f98677229d3e069a88e7c9e1b378c5f14ec99fc63f9470d8561214e3dba78fcd89085e2f8c68e8ec108ad32b660c8cf3160e43bc6e690ed0bde32b478f8ec907261cec7b54f1f9c02472a656cd89085e36f46a28d691ada37f2589ce0127123a3458a8c1919e62f8c5768b071f42329c6e78d2718ee3a5c5958b13192232b487790ed1d923c92589ce0127123a3458a8c191a4e31dc5898125112241b481a8161193e3e846538c8d1e3e3bec6968a3d1e1a34947c08e0119fe472a7c0cdcd0f2617bc7b58d2f1f8e34a479c4ec9998a416c44c8815214948b62ad8dff1cbe327c7d08be315aa451491691f3219e25147f98fef16e632ac5888feca7133e846ff8be315aa45142ad8b6d271218c483b90351d923e049c48631206a46ac5f18b6d1f42329c6898e011b1210bc6de8dc30c4a383c7038c7715d63be474b91e526a2326c01e933d218d47966e58d4523ca422c6c08af71dba351c6258e9b19c61c2c7cd92c119763cdc92788baa3cb4e24318903515ae47947d08c7717c62db46538aeb1d2e3e048598ad515ae45147f78b1118de2f8c5758b6d1b1210bc6de8dc30c4a383c6ff855b190e326c7f68dcb1a76468c9b59036a16704d48634ec99cbe48b48f989451fe632ac7de867715ae3fba927ce7116a947967d08ad5228a47927c0d3890c6240d47d08ad5228a2b5c8f293890c623be463b8ad717f233b4686903523562f8c5b68fa115aa45147c08b97172a2fe46768b091dba493c19b8b31000e36dc98c8bcea49f38047038d89085e36f46e186251c1e36bc84691651fb64b045d98eac9f033fbc6378f811a3a38047038d89085e36f46e186251c1e36bc8468ad715aa45147f78a0b233a2c445f18aeb17f233b46868fe11bfe156c6438fed1a7633e49278ec91b4a35a46c08dfd034635b4859858f22021dda7c0ca0b0d6a3804318903523563bec7d08ca71b1210bc6de8dc30c4a383c6d78dff1c0e45148638c451fe234447028ff319223e0492751e5a3ca45747f7510188ae13449aa4ef99f4231dc5f18b6d194e2bac74b8ad715aa45140cf8ef908a213547f74ef9a06a40bc77c85dd21994e265f18b6d14f2347478452819b1210bc6ff8be30ab6324467e8cf9179234ec2508fec9f4338046ff8be3141a3e847468b6d1bc24a046968a791df94a062908e011bfe3e847468de12356283494093892202381c6c4842f1b7a370c3128e0f1b5e42346e7902916123b744a28db523ca13546fc90c720fa326c6d98d89085e36f47008e07066e2cc40038db7263235b48a84db398923a6c7ed8db321164b041c18dcb04f2216c5d98d4ca05328347008fa11d1a4a046c4842f1b7a44047038dd51b4a35a46b68dfc96630cdc7008f2119f6472a7d0d3891b36440456b9351194e37fc5f18ad5228a156c7d08b2919362cc4092894524ca3e6469d8aeb16e640a452d90c896633e8464d8d0d220214846898e011b9e37fc91690c723b641f45988edd22b63e9c8e54b319c0236242178dbd1c0e37547df8da51ad235b46fe5389a2022b5c2908be315aa45149168945160a3e6463b8aeb271137e66c4842f1b7a370c3128e011c0e33bc6718df89f370cdc8ad4fa19c0236242178dbd22022b5c2908e0717c62b548a28fa11dba37547cd8da5200e35a46b68dfc9f43440456b8ca71bfe2f8c56a91450ab63e845738b31024a25149328f991a7631dc5b9813520512cc65988e011b9e41bc9c3907d0a4248b47d391caa713329c5f19145024a04d49c48fb896633e84700906f22022a0c7038d89085e36f46e186251c1e36bc59891369f4338046e7906f270e41f47d08d89085e36f46e186251c1e44042908e071c962514862922d191e3f0487ac3371c962c247008d89085e36f46e186251c1e36bc6ff8e07102a4b0459990f51c5e0bdc8ec4e4b9c0236242178dbd1b8618947078daf1c0e444440a92c0a70f440456b85211bfe2f8c56a914523b636d486790cd160a321c0929386a0df3e8488085211c0236242178dbd1b8618947078daf1b9e37fc703906f1c9644047d0906f1c0236242178dbd1b86189470785ed0a42381c695804b128a48b46348fc11f4e472a725d07d23b636d48888dd5226e4b046d28dcb172a2e5c6c08ceb1af637d48cb93991ef548b66ff855b1cbe454c626506f9c0236242178dbd1b8618947078daf15ae373c7038be315aa451457384d50a7e37547ce913720fa36946e58d8119d635ec4cc870b1bea22ec9778d391d8231d48374fa1a6a23adc7d08e011bfe14848d591531b9e2d247928cfb006a442483e8c9325c2100488085ed115636242178dbd1b8618947078daf1c0e48b49b08fa7226d48b67008e071b12) (ReplayFast.packedGroup 6 0x2f8c3298b6d1fda32c453c8f0920ee0c1c35a9001204a38046e78f250ab637fc6558e5f196632446458b7d1fbe454c56b8d89085e2b548a28d2d007a298c5ad8e571f463fbc8e98ddf1ffe307c7828d251e421dd49c48c5aa3b73a247849077060e4094318855b1bfe32ac72f8cb31922322c5be915315ae36242178dbd15aa3fbc8ed8ad515ae45147f78be315da163c81b51db9f4649865fc8d6d1a8a37f46b44e898aee3a2258ed1c3179237ba782cf05163a3c527ffcfe115d60a027d1ce571c02373c7928d2b1fc23f7c6c4842f17c62b545838aed1f46024c7ff8ddf24c210bc6928f151246476c4d09180a4c33c843ba80070b2e385c6a78fcf24c238046c4842f1b7a370c7038be3238642b422b8d151e7a32f472e8f5aa4c32f246f74fff9c02373c7928fe11c0e36242178dbd1b862f8c1408541183e345462d800b0eea3c847398f0b1d6239828edcedb1bdd454e7008dff17c6454c8ed8fff068a498490e91531f422b5c5f18ad5228a3fac81a80a9112241ac90e922d1a6a37fc8a991db1f423f847ef8be315aa45144a282f920fe454c17c80a9243a37fc8ed86a71a3a3c0a83fcff320fe49bc6458de1099a0bd45918ddf1a3a3c14724858f23923d62724cde3222d378690e8dff22a6476c68e8f029fd73fbc576827b18de3faa930d0771d1a29e49bf4fff9bfe454c8ed8fa115ae2b548a28db51ffe3fba9c4c07d230148769168d9b1bfe454c8ed8fa115ae2f8c56a91450ab6349c37588b3148234ec7f98fef1832495409286a71b6a0be490e85ef0b2e05846928e691a6640246978f6aa45b37fc8a991db1f422b5c5f18ad5228a156c72f922d206a4e247f7894524c21bac7f986a71bc149868a98dff23b6156c72f8ad7245a251481a8fa124c21a9c6f0c5f9065a3f1a930cdff17c6451493292611fe54e268a98fa117c62bb4520827b18de3faa8a9cad71c02373c6ff907d22a637fc6f09388a2a73a348a98e011b9e41f45f18e4915da2bdc7d08d89085e36f46ff91450ab6366c87a8c6f20c6327492e8a0b1fd619dc9af8d3b1fe6165c67c8e6f1e420d1467690071a8a35a46b68dfca0c739246378d9b1c02373c83e8be315da3e8470390631f4238046e7907d1c9243d49a88e071b1210bc6de8dc30c4a383c8ef8c691d6e37e28efce99179e31bc6cd8be315da2c1c7008e071b1210bc6de8dc30c4a383c6d7908d1e42001c2cb935f1fd6114440a8b332582477c7ed50639bfa46447858cef166220542cb92c126be11447f55153a2a6418a9afcdff17c6156c693867724aa34ea8efcdb71d3236242178dbd0a6e3cdc6b68cbd23bd43d63c28be315da36242178c6f1d823fa2724ce011b9e41f47d08ad71b1210bc6de8dc30c4a383c6ff8e0717c62b548a28fef161239248a98de11d1a43d4700935f1f4e472a9afce011c0e2b5456b8fa1228a3fbc9af8d89085e36f46e186251c1e25145f18ae7027e442c6348d9b26023a6c74c908b1b9635ec6fa8775179e3c843c29263260e2f2287ad0f51ac2498c7df8fc11dba401c1a24fc198d23f026b0cb091c0237fc8a98de11d1a43d46cd8d89085e36f46e186251c1e36bc2ad8d6117c638046ff8de11d1a2dcc5c28fa11c02381c9bd8be315d63f846c4842f1b7a35b468e889922414dee8c888152581358669d8c1919f235846898d0d26f6456a6b0cd611d063b746718ced20c93a0e790859724a60bdc40a8b329c932b5456b8fa1228a3fbc4a28e011b9e41f45f1906315d6392426a90cd068a3a0c68e92bc9c93392470093891d1a381c6c4842f1b7a20549608d6d23214dee9bd8edc979f3f8c7f28d89085e37fc5f1855b19fa33e45e48d3b1f0300346398d4aa0cb36242178dbd1b8618949bd8c6b1a8a41946c05263885e36f46928785116e35b46f78bc91db64c0463688f5193a3b744969262a1eb366c6c4842f1b7a370c3128e0f1b5e33bc19b8b31000e36dc98c88151665392670093891d1a2b5456b8fa1228a3fbc7038be31f7e392487a8f811b362b5456b91451fde2c247008d89085e36f46e186251c1e37fc7038be30ab60d1481a900718d22e545cb8d611a762dcc83f928117921e147908775000e37d46db8bcf2632417a7c0ce992322205496050f597c62b5456b8fa1228a3fbc7248fbf1c024e247468d9b1b1210bc6de8dc30c4a383c70391ab1dba37e487a8fc09ac32e5c5ca8e011c0e36242178dbd1b8618947078c691b3630646b08b31000e165c5e782f724a539264a28ae70536135495e8e4921993be617b90eca0c7156c6ff8e5f1f422f8c8a2922d02c20d1444890351fea418c835906d1df22dcc7f981251f0217e41968fc71c022f8c5b98dcf1f4245147f98de9165e41f49c48e8d15aa32b47d091451fe60cb42fc81251bd2327c2248b23164e2c741048b5d24663cac7518caf1ed23d4a656cfef0ab638046ff8be316e634ec6e78b711e4a33fc59c8c6f1b1210bc5f18cad12523b046334ef9a45a224483683451d0640d42ad8e011bfe397c6e7907d27123a347d08e071b1210bc6de8dc30c4a383c6d7908d17c63be4584914f15ee3e847f38b751e1a43647d0936917c53c364a290351f423f847ef8be315aa17e41968fc70f66377c7868aeb1a3a0a028a7d265229e3b2c6938b130812401c723902b20423c94692881516664c7c6ff855b1bd2))) (q (ReplayFast.packedGroup 6 0x3ce2830d10d17c62db453c8efca07744345f18b6d22c238046e78cb120fa2f3c8868be316da454c6c4842f1bfe156c81d8e011b9e32c483e8bcf22a636242178dbd1bfe45142ad90611a4e2b5c6ff8be315aa45145be84a10cee38bc7f790111e8e025c8368e011b9e32c483e910d22a636242178c8f194a32648008d25187a491c74a8bc9050e033476d52479c0236242178dbd1b8618947078e071b9639fc8458dfd248e3a6a7a3cc77221a40446ff8b7d1c5e2f8c33b84a1195632a4693809720da1ad45e78cb11e563d1c3698f651a4a2b5c04b8e011b9e41f46c4842f1b7a370c31290fd191a2d948358d691b0237f44d68cdd1d323b6c1188d65217941ae56a8ad7228a3fbc83590671c02381c5f18da51a8a398c56f8aff1ea6067c3e850619a763fcc8308de9190e328c64c90831a4e2f8c5b68d89085e38046e7922b0ec23a5471e8dcd210e33fc5e48f2505de31e2841cd451ad235b46fe503ba07634ec8308c87190a3264841922b0ec23a5471e90871792003476450839b1210bc6de9145190e328c7f68d451fe635a46f48d6d1bf940ee6558fec9c7b380460e91caa0032f3c7008b091b1210bc6de8dc30c4a383c70390011b96351488a908b1b023a6c4d6870b197638f2800c6b5200238046e78cb120fa2f3c8a98d89085e48ac6a9897b1e7234a44b382311a3a29e474a8edb1c220d5c81d4e958c623a5435a5011812e3a4c73e4bcfa2a63a046c4842f1b7a35b42ad8e011bfe2f3c72f87091c0e454c6c4842f1b7a30546d2908b1d9a370c730910d17c62db48a287db1bd241cc8088ff312fe1ad404b863119563d948418e931fda3a9496090890cee35146258cdf17663ab25e7d1531d023a646c4842f1b7a30548868dff17c62f3c8998e2f2312454c6c4842f1b7a3a048868d6d22a62c543ba8df51b1210bc6de8c1517c61f6c80880971d26422472b8d4517f235ea8c4cd6d0fb6298c80880971d26422472b8d4517f23c8c790894d1a4a3b6c531817714f2462402d80a0962b3a046c4842f1b7a298c6b65133a4ca109c8a98e81221a2f8c5b68dbb1dfa025c74991329b7736242178dbd14c636ea6d1d153191e395c01e8da2a21b38046e78cb120fa454c6c4842f1b7a37fc2ad910d162a196c72f8c951a5a00f4531936b1ada3a0264ac55b1bfe443432d8e5f171e2c545f18b6d192a1f6c6cf80971d2644cc6e8930d25a132568868b1520c2156c7008dff0cb6397c6e78cb120fa454c6c4842f1b7a325458e8e051ada3a029b5d1531cae33e46c4842f17c63814790936923014b4658a92d126d64a626e8d061191e454c6e85133a0c2323c8a98d89085e36f460a930d1ba2351258ed261162a41846479153166237449684e05800e385c6ad4c959b1210bc6de8e011c0e32546508d6d1bfa3a047528f0b0e160cdc70283731aa6496a702cbe315d632146478d89085e3cdc65e8ec11fd1443688691451c023fcc6ff8e051b9e32c483e915316923c9458e803d1c0237fc7028dcf196241f48a991451fe644345a48f25163a29e45f18b6d261a3a4c04b8d1d1b3d462e70b8ad8963b156c6ff873f1cbe33ec6c4842f1b7a2f8c72b9261163a00348c08f210eea001c6fa8e17236230546bd8d44963b156c6ff873f1cbe2c749308fe31fca36242178be3231644cc6398d4aa3172e147f08fdf17c62db456a93770f8a252c6ef4b1d95d62f8a899d181226549866c4842f1b7a49828c0c785230144ce67d8b1d226544368a28ff3170a2f8c3ed8a6314f2399c04b9067221940ee0608d1aa05f163c5f14fc595d62f8a886cfe11fbe2f8c56a8de320ee445c6ef86210fa141de2c78be299634514658856507e63fca658cbe30ca62db456b8dff15aa45142ad8cb10dd6290469d8ff31fde49fc2138a210d4e18c483b910d1f8a0c1c8178a6320c23a846f491530cda4c3481d502f97c6194c65891450dd63fcc56a8ad714823fbc2138b6d24fe1a9c83b8a211f8a0c1c2ad8dff1a7640bc0858f1d23162b5456b914517c629047f7810b0ca61bac7f98b6d24fe1ad47fa8c8319021c1474b8869252d462e5ac918aa05f32c46c4842f1b7a35b45f18653228a38043758ff315aa2b5c5208fef16da49fc7fa8631205e2c246938e071bfa45446b48da521162bb46ce4ea18216284478e4aeda1a247427facaeb17c532c65f1865316da45146588ff324fe18c456b8ad51fea3fbc5768ea117c62b5456b91451fea3fbc59f865316da32c47f9927f22f22b5456b91451fea3fbc5f18aed0ca62db46588ff324fe1ad42138fe11fbe2c645968b65106e04d48044b2d9bbe378c1404b1995aa2b5c8a28ff51fde024c5f1865316da32c47f9927f20ee1ad48008427221a18c42ad8dff1a763f7c8a98b191bbe20dc68d85dd1f8a0cb43368b5920c24c3481d4b1997c62db43298fe115aa2b5c8a28ff51fde2bb46f182809d4331bc7504ff597c6194c5b6914519623fcc93f9077060e1ad48008ff5084e3f847ef8ad514421a9c7818fc516322d9c5b28d1b0412377c6f18b2d050132c66588be30ca62db47f68a791e1218c46458fff17c62bac2c790369fff2f8c3298b6d1fda29e47849077060e025c83586b5196632ac7ef8ad51ffe3c148008ad724920bd41ab8f0317363d627ffcddf1bc63ffa658cbe316da3fb46438cb1228a194c53c910d23b6) (q (ReplayFast.packedGroup 6 0x3ef468e90731ad94a6e72d81670ab637fc73e8e5ea5673a6472d8a8317c62bac7008cb11d1a362421792b29eb7454c7ad8e0119623a347498e991cb62a0c5f18aeb22a636242178dbd1c0e35ec6fa800b1d623b349594f5b9b1210bc6de8dc31c02381c6758ce51eb54ace40a92b325813a4e700926a9cb7156c7008dff1cbe49947178cb11d1a454c6c4842f1b7a370c3128e0f1c0e396c749929b1d262f8c6c4842f1b7a3fa47fb8d89085e2e6c7498e0119623a348a98e8119ca3bd48e54ff79a8a35a46b68dfca5373a6c785908b1cc2372c672929b182e0e4c720529b9c02472a7f4cc6b15d6163c7f4515f80fa457a749c55b1c0237fc72f8be324ca34ec73e8e9300c6373c6588e8d253641f46c4842f1b7a381c7fb8fdd1ada464459a4ff79c022f8c72d91531b1210bc6de8dc31c0e39847408f0b26ea35b27eecfdd0ab637fc72f8be31cfa25f47fb901f0aee328c5758ad715aa45146f4858f18a63e5c24c8c7d18de376c7938b211fdd3f762ad8e011bfe397c5f192651a762dcc1118fdd1cfa41c44bf897d19623a346e78f25182e331463b8ca915d63a5c5958ca31fc64a6c83e8cab1c5e454c56b8d89085e2b548a28def17923b047f28b091fde31bc7f88efb1bd612647878d251f02142c5f48e550016354c82d897b25b6205465c4f8197363a027f2cb97172a454c6c4842f1b7a3b047e891690ec236947588c149bdf38045f18e5b1c0e3a646fe8f0b26ea37ba7f1cfe31fca3e02760ce011b9e2f8c2ad8dff1cbe499469d8b7304463f747928d0319623a3460b8e5b253641f47178cbf02123b0472e8e410ec2301c7e68d4f1e7a3d141438bf09d832f8c70091531b1210bc6de8dc31c0e39847408f0b26ea35b272dce5b1c02373c5f1855b1bfe397c9328d3b16e6088c7ee8f25198a328c5758c77195632a48a98d89085e36f47608be326d238046588e8d0ab637fc72f92651a76088c73e9071206610a46e78ca3253641f47f08aeb15be3d4c68e889926ed3d4e4bf80531a12156c6ff8e5f24ca34ec6558d371e561b4c5b28f531a3a1f42760cfe91fe2163c7608c7b1ada340c65e8e8117d2339c66d8eb09cb738046e78be30ab637fc72f92651a764a6c83e915315ae36242178dbd1b8618947038ad5228a396c6398c6f1fde2c248868e99179208fc5e78e011b9e2f8c2ad8dff1cbe499469d929b20fa396c6398d89085e2b5456b914518de3fbc584910d1d322f2411f8b97172a32c4746899919d646d4204902b1e4a0e4c85887771bea3f346a78fd1117604246f24bcf9a8a445460a8ce71d622af462e9318a21b38046588e8d22a63a046738ef52395396e5f18aeb1fd2163c8da4ef59bfa3fcc1c98e7ea36b38048e58d89085e34247008cb11d1a454c5cd8dfd1d02339c73f839323692e6e6de8d6c99b7336c55e4da39e1e2d94231529b96e64a6a6f4d37517c549969328de91b1210bc6de8da3044635b47ef4dbb925233da7b2ccff198a33cc5fa8dcd0ec243025facbd31fa61d84860506d9c2e43026d1ce011b9e368c83692651bd236242178dbd17ea41f47b28ce71b7635b46fe4f659b463f945f18e011b9e2fd483e92151c0249944dd832d20da368c6f48d89085e36f47038def1ada2f246fe8fdf1ad23d9473e4dbb9c02381c6b48f0b1b4a36ea6b9cc5b2122002c2f78d729ecb36944be9071211636ec4bf8e9b1eca30f47748cbd1d4a349455e870b18ba3cda5face0119623a349328de91b1210bc6de88991ada3f7c5fa8e7ca0db49946f491531b1210bc6de8d6d1d0136ee4dd8ad717c62b548a28dbb013610e48368b9b10aa3bd472d8fef11663c4a6d1d26502ce37a473e8d89085e36f46b68fdea1a32f8c8a98aeb1b1210bc6de8c151b4a26c48688f00a36b38047038e7f236a3c2a6ddc9bb24bd3f7e7008cb11d1a454c6fe8e811cfe48448e54cb19bfe2f8c2ad8b6d196228347ef92651b762f8c7ef926516da32c45068da31a3a3a3a6ddce5f0e1243fa6d1cfdf1b46454c696803d1b7637f47408e7f1af637d4005922a9fbf32c45068be31c02373c6ff855b1a763f7c39f870922193f7e72f8fdf1c0237fc7178cb102ce454c7038bcf24c22f3c6c4842f1b7a35b2930cdfd1d0233a47588abd18ba498401e8ebf17863c2c7528337135a376498c9150a4c333a49308ff29fbf41f43298a791cf52f3e5f18cb1141a2db43ed8a6314f2367a886ccb1141a2f8c5b68a791df93fce6fe8ff299632f8c5b68e011b9e37fc2ad8cb120fa44345e78fdf1a5a00f453187091cbe33a49b58e2f1a7649e481d855b1bfe1c2472f8a63007a2f8c5b68e992502462a81dcdfd1fe739fc6bd8df5001648aa93cc4a124f13f7e8868be316da45147ef8ff3084e3bf404b8e930ab637fc69d903b1cbe2f3c6e8908925a13f7e5e7855b1c0237fc81d8e5f1b9e32c483e910d1fc23f7c5f18b6d15aa2df47179061190e32446598b8914f23bf404b8e9320ce3a248c587db1f8a40bc2a08ddf0c421f42830cbe316da41841ea8c78a0c3418468e8fed20ee025c7e290671fc23f7c5f18b6d15aa378c3198ddf0c421f427f6c55b1c0237fc81d8e5f1b9e3c9467d8be316da44347f684a11a4e2df47178bcf19d232c483e8d89085e460480891b0a31733a46c4842f23024984790918b000d40466748abd1aa637044bd8eb5185e) (ReplayFast.packedGroup 6 0x34946ff8fdf1d1636241e28c51207e34b41c99367191e32146528ca3193e3a6c8458dcb001a46a49698d27244643ba5c8cdbd085e37fc7ef8e8b1d8639347178e331a7e311c67f8db91b1229640b68e7d23e62e4469684091b76385c44c8edf1d0237f47588ce51cfd2e466de842f1bfe3f7c7458db91c663b0c7268d3f1b1229648f985f91c5e0cb46238c1d195e0f146289367187a323c6428c99194a2e4474d8f0b211637f46d2921915aa36f42178db9195e362416e881b0772387485389e920f61e5c7168ed10c424a8c77652199daa3b7c3128e611f7a360414a9218a207314474d908b15ae37fc7ef8e8b1b7232bc6c482dd25a63c449a490a703b20ee476a86251c1e372c6518b29878a2ca41118fad1e1e126488153699daa18947078c6d1b12096c6288d451b9635a48458dfd15aa00346a38e651e363b7c58286b11ce54d2660b839319ca3902739c3492581396e76a8e60a14b327c0118d369dc3088c2048d451daa3b8281fcc1d19fe226436490f1207e33dc8494fa78df64b02717cd89078a47b45be92671bfe3f7c7458df11b722b8469f4fdf98e6313a72bcd891d16311c6318db8a0db32fc65e8c489663345403e8dd309c23b9a7deccff09a237326ddcc1d044243bc84784d11b75366e7698e60a537155c2b28c56a3db37fc8f08e8b188e47b47194da19b42472a658cdc31b7a10bc6c480ef1a4a0cdc0a98dc51ba63b541dc88c514314bfe7078e0702da36946e58bc31b014b867038a5925c1454e5cb8b95226237cc96685371752372c7e8877721694b565db883b25ed2f8e5cc908b178238fc89a8ae30f363b0c2178be320fa40b49b18d771d364b547408dfd22a639fa96accbb1b7a2b8c6b6829b21024b5497f515399ce195497a8df500163ac297fc83b176e36f46e190f9032a4bfc74c8bc9047e4c646758ce71cc239fa5f1cb99178238fc571879b1ce94bfe7408dfd25fe39fa703cd89085e36f46e18e011bfe381c5f1915319623a3494d8d9b1f7a2cc46c3906d182a398472b8da51e16001c2cb8db71f9e3f7c7178cf3183233e492a8f6b0c5e1cec8e58cc518b63e9c7e98bd322d2391485280791d3d3f7e7008cb11d1a0b2c5988d871c0232c4746929b1b363dac60b91caa0db4a6c674906d000e385c758506da53633a47008cb11d1a2cc46c38d9b1bfe41b47178fdf1e4633ec8e5506da53633a48368b31a536002c3ba8e5719d23ac272bce571f7a38046588e8d2536366c8a98d89085e36f46e18dcf1c0e2f8c7308e811e163a646778b311cb641f46928e7302a635b45e485e108e64da49a44e579c0232c4746929b1b36454c7038d89085e36f46e186251c1e395c9ba8d471d9a422c6e58ff300163ac29bad29b22a6395c7de8e0119623a346cd8d89085e36f46e18e0717c64dd460c8cf9231a41b40058eb0a31b39848c68f0b0eee37d492a8775239618bc72d8153271d4dd694d91531cae37fc717937517c6156c7008dff1a762dcc68e8fbd253632c474691531b1210bc6de8dc31b9e381c6928cb31bfe2fd47174cb39cc23a047858e991ada2bac2c7833702a641f45e486eb19663f8c6398a831c6243444f98697258235fc83a86fb26ed4dd672d87751bea2fd48c64ff39bea35ea836ce0119623a3494d8cf91832366c5f18d87209e3dac6f18849239635cc8368cf7000e43bc03c8e5a98233044791518da536454c72b8e0119623a346cd8d89085e36f460a8d7b1a892fd67008cb11d1a4a6c8a98e571b36390460b91ca9f7b38046588e8d2536366c8a98d89085e36f46e18be31f7a39845fa8c19231a36242178dbd1fe62f8c9ba8d6ca31b395c73f8d7b0eee37d47e492550eea472c3178e5b1e6201e467b4bf59bfe38bc5fa8e0119623a3494d8d9b2396305c1658f6a97eb454c7de8c6b17c62bac6c4842f1b7a370c7308e0119623a3494d8d9b1b9e17bc5fa8cd319c6395c752918d1a2a0f547928c1721212fd61978d9522a63ef47008d89085e36f46e18e611fe632c4746929b1b362f8c6bd8e7f26ea35b27ded29b19d23ac494d8ce91c0232c47468be91b362f8c0058761157a361c7e78dc11cb63ef460c8cf924aa3dac31786c923961cec4248cc521262fd472f4fbda53633a455e8dc10016361c7008cb11d1a366c6ff8e2f1fbe3c8c67d91ca9cbf01e47224fdf9c0232c4746929b1b3630b48e58c171ed5396e7008cb11d1a4a6c6cd8e5a9fe738046588e8d2536366c8a98e8119d23fcc94d91531d0233a47008cb11d1a37f46cd8dff1942325c7ef8e7f1d4a38bc6bd89ad1cbd3fce7f98d251f7a2af46e08e5a9f7b4a6c6748eb09fe738046fe8d691b4a32c47468e0718d646446e78ff32536454c7408ce91c0232c47468dfd1b3637fc7de93851d253ef67ef8e7f1c5e35ec6fa800b15b13fce83e8ff3270a399478d8dd50d6220549604ff3a536454c7408ce91c0232c47468d9b1fe5396e7908cfb2395397e6fa800b21853a4e7008dfd1ad236947038c6b1cca3c6c0498dd4a53738046588e8d22a64a6c749855b1bfe397c72d83711f7a4992749cdfd1d0239fc7498ce51fe53ef66c4842f1b7a2f8c68e8d6d0812163c22d8a18a4cb2f8c2ad8e011bfe397c9328d3b19562dcc6c4842f1b7a373c7de929b1c0236242178dbd1b8618947078e071eb6372c8458d4725653ef683e86eb152a)))) (q (q (ReplayFast.packedGroup 6 0x483a690ccf91842134487650db99ba43da928cc9f219d3c4e3538f1311663c728fac677195647d2799cbb71fa549c67038a59224649c2691ce070f362e648458e3f1a8e348c74d4c359b8a3b6a57fc85b1ec135c657f8d709e8b01f47a2511f80fa4242717d2eb273237d480b4b1b9636433a68fccef02a63c8258dcb1b218d348e81692c0a1e7113c9aa4f9195c620fc912538b8d5a4d52905c29524153cbe65d87bb1e5d4d2e38582952696496a5d3c7bb19762ecc758800b157a39c462e8ba71ec14816902809504fa4e2a902cf8523ae424c35990eca44f381c52c8edc975b3b0c6f88e4d1c1234fa92fc16d1cfa0f144dd925f175a3a6c742922698db381c0b690c8a4833694703816d1c1e4902895ce0702da328c86452ff9c0e296464e8a0b1f3e2e1486753679732422c89a8e071b423b0c8428dcf187233ec2b48e33182e34fc1658f6b065e17bc4b58d951f9242446e0916b1a2a48d474d8f4d25822f4473f8da119f615a489a8ec3182e0b2c7b5896b1b820cbc2f7908b1f92424491a8e9b1c2e2b64726936718d6381c52c8f3d1baa3b747308ed3240e3b529b3c8151b893cf663580d501262ba47cf4f5f99c604ac7914bd19c0e05b45fb5235a3ce054c67b4bad865a0f1437e803519323aec63f8f2a9ccf29e46c489091ccd2ebe5d78bad1fa531463ba904f1b0e165c6d08cfb182e15a47b58c5b059647b48438cf69a3336f42178b911aca42148c2cce91b4233ec5f48cc51d621d8455e8d531b823ad47908311129a300c99291ed1772494c5ca82f7230a3dfa842d0851bfd2efe2a790c0a30b4db40cd83b508da46126b2cdbd085e36845c88d65177e34646118cff183a0bdc6e690f121de1d843b787930bde37ec79c8415245636f42178da11b120f14628923521823ba47588bb717662f446478cdd1ebe21247b58d2d180e3cf46e98caf1fbe37c469f936709c20c0476a8e9b0c4a4bfc8454d19977e35945c88dbd085e47b462382311a32042479c85230a9e385c8604d199b7a10bc6e98d191fbd2efe6b28b911b7a10bc5df8dd322562efc6e98dbd085e36845c88d8902da33fc60e8c6d1b42307467f8cc5209e48146fa8da1183a33fc6118f9121e633941c98d2313ea1f248778d1f1a4e38bc6398daf186a447a717cd3518a2195497492f5174a2e847178f33060217a48b250f39b1205b47c88e7d18a243cc6938c73186a189488a85e926da11b40cd822724a143ce6d08c1d19fe33146e690f30ec22e5c86d52059b76316c70b8cf709a243cc5cb90da98db002c876936d1a4e134473e8eb118a2339c6728eab222a45943128c6d186944ae8f68c47046234647efcb0115fa34d46ff8c511fbe13841808ed5225644da80bcb95172e3dea61acd8905ba3b5461a8ed29f23368460e8cff198a13447de90f30ec22e5c86d4bbf9b7a10bc6d08cc51722340c5df8d65172236f42178d89121231446118231188e350c7c88e8d202e36f421792051aa625ec96d50178a9e29e49028d53202e36bc6908e0ea02f46b423682271f052efe8f68c1d125243bc87690f321e237ec70b8be926da348c6688f3b177e405a86dcbe926da405e86d90169a47385c7584d218c4a399e76a8e671da548166c4816d18a248148d68e7d1d5633948d84d659b7a10bc5c88d8912122ddc5be8ec323da35945be91ed046236846c4816d18a2348463192671a32348c27083011daa3a6c312908b1c1e305c73e8dcb07262d9a691cda11b12318c9338b7d23da2ddc7458cab195234d469182dd236e3acc8818c6d25a63c449a48af5214e07642ca8b2907724da2881cd2316fa47b48db8da11b12318c9338ca91a6a31cc8814d659ba63e449438c389f2308c42a78f91021235948604f919b4208c444c854f0596305c6818be9198a20547c8800b0ec20ed46c38cb91a9e3dac7e98c07175e0e1c79f8fd1044e3d427c8c54f21813cfe5df8bb91e7d2d9e6728e409a33339c7748761157a354c7e78c5d12f64c6496d8d189d6736846c48c6324ce2df48f68ca91a6a32146529102a36f36846c48c6324ce305c5be91ed19560f146288b85094234dc6478ca5194622647208e9b1da60e4c8db908a9723348c6de842f1bfe36241e28d2506d222dc27282871ba63f7c6d08e8b1b7232bc5c88ca916fa318c8f69267182e3acc5b38b851a6e323c165854f1c8246c469683b5187a34cc7144b67916e34941b48d2316ce22dc6928dff1fbe3a2c6dc8caf09ca348c6c483c505ba329463692d31e222bd485381d90b2a4d24594936908123c3c69982cb0a9e3e4470b90c096cf31cc8814eb39b120f146ff8fdf1d1636e465790a518c6499c60b8d2305ba096c6288eb31b120f140b6822319463c3c5b390e09d6738547408eb30726488c5c2921918a2321465292d31e160ee472d5219a43231b49698f111a2a2bd485385951ce60e4c60b8caf078a10247878d3305963dac2f78239212238a46698d669ce73b547308ad525f200347328f1b1dbe2c143588e72a43331447858e6118e63b541dc92d2a44732bc6c483c518a234dc6478c99194a359c74d82cb21163dac6d282391b0202b47144eb39a8a35a46dc8d89078a31448d48ee11cc2372c76a908b077231cc74d92d3170a3aca5c8cdd31b7a10bc6928dff1fbe3a2c6dc8e331d86311c7268e2f1a7e2e4460e8cff195e) (q (ReplayFast.packedGroup 6 0x446c5ef80e50c7242ec796511b97320e0c7ba840d19ba066c6fe9191222639fc7018abd1dc63b64665911b17a23c2a984ceb71d494c6e3dd931a95e7289457950bb9826273485d4f759dda2e647ba8be92322216c6fe915117664ce473f930900161d8455e83b51c2e39c482690531ad641547718b551ec242a47858ba317422e946508eb721963a946968cdd052a3d2c76c8cc9199a332c87c900f185e28946168eaf1fae18e47778be102124e3a807cb9920a642a480790551ad6406461582f7011e416c777938f0e763abc7c4847518a94c2677693391cfe496c75b8ea49c073bb47014f759dda2e648c88bb510b637f47ba8eed222639fc7018b99222639fc0058e7123661eec5e88f0a9eeb454499c8e7f1eea002c3b08abd1c2e39c47718b551ec23c2c5d18ba119423adc8658ea51a5a337414a8f4b1db2333466590f90f82113c3598f7118b628947c44f759dda37f48c893391cfe496c75b8ea49c07496c75b8ea4a3232e6471691912582380c5718d1d1e014bce5cc894525e52c8676690c5219a327c7cb907d071a17048924e03973246446fe8e0316423a046738f751dda38b45cc8e0723224b047018dfd16423a0475b8ea507061c2c772925b00161d8414a8abd1dc64c245a78ae31ad236948388ccd19ce4d2c63b8e971a5a34746bb8ef31baa1f8c4348b3f18de44ac7d48f95167a345462d8f251c6e0cdc7cb4f759cfe4bac6fa800b1d612d3e5cc8e071dda361c5718b4b169e3dd46008f95144a303c4308c8515e636e458f8e8c9d2f3bb484450719c5a2e6473a87bf1ba92c865cc92c108a213546ea8d691b49380e5cc8e2d1bfa3c2c8c892c11ad236946c48ae31a3a3c0286ed2a31c0e43746358ae318ee329491f8f1b0602380c98950959c5a381c6378ae91f2a31dc59f87bf1f3e3c0484a8f4e9e4f3e5c83e4c7d973233bc6768eab226d3e5e6dc8dce98a732cc7188e1b195e44926f4cff30b1e190a8a2cb9915fa2c04888501f9afe1ae42048c3c966b305c1c98ced19f63cc48b58df51b2a35743ba832f1e463dac61691ed21e24da43598ed2a14b35fc65590a49fbb0e4c1978d950caa3612944d2a318d64a228a6ce0715c62904637914c9deb3b3429f92509e8b340c7a2537d9c0e4df48404f3398363cca969cc7325a52e6e9718e069fef4e147195141a1a245027f4c89918a141ce6048c0b180e494c6dd80791ecd4ace65982c31c613d6e7038a7914c63eba932cd7f1c6634b41c98c3d1872196c39f9385a3c234fa749cc1b1ed53e665bd8f989cbf002c0cd90c2a5f72cfc97d534d8952306c7b54db1973236c26c6d18d1b192da67038b690eca4d3283acb991c0e4be47858f4d258135fe1e28e06a1a324247034fe393de381a5fac6931c0d32ce16e8e069a77206c703518d896e381a7f9c0ef1c0d3b3652c8e06a6eb1bf47034eed82da381a951c25b1c0d38b63cd8e0697772ee45dd8f34a0f7441c6464e1d9c2e3ba2964c16102423c0c5c990cc9d9f113c5db8eb11d9e4b243b04ecf98422edc2278ecea66733a47584e019872373c62b89091c013dde7aa87609c9b301c5e2525f99ca497c5cc8e4d19ca2dd2726d16b1532270472c525f876a3ac25bacdf500163ac284dcc9b1b214ca6635810b265142865c590a0a6272cfc3cd8f011e9e3e7c4348fa921364c4a6c4cb990b6e1ac46ea52f198e62b8c978513199ce44c46f9853722d12f666738eb0973b2db45ce502796aa3a7c8b452ad92121e6c1bf92aca1cf2edc8735213937634fa618c409078a03bc4f28caf09c2368a89dc0071b6e14dc6f94f1d9b02305422892e09ce72e6463b8e070f364b348458b3f15d2351c960912d1f5221a47a753038f763ff470389ef096e14dc9818cbd08da30ec0058e711ec22bbc5f28e43157a317474f89471a3a34946828ad715aa34a470b8b091a12344c6e28e731b4a35a46fe8e991e3a44ec61d8abd18ba3a7c721846d001639c44a38dc50f763ff470389ef1ec22f945ef8d1d1a4a14dc9818d0520aa413470b8b091a12344c95c8c3115fa2ddc5bc92131bfe105c51b850f1dde409c698845e9863066c2368c4707e647b4618819b17d21b2c5ec842f1b123b0c8d08cc51d16499c7198c171cee002c3b083b51c2e39c46c383830caa2e8c5d491b321f620547a88dc5126e3dac6968c050ad242145ba842f1b120f146478ce724be34fc3738e4d1b8e32ac54a873d1a6d2dd67ea8b75085e36241e286e71c9a371c54a8f7696eb406469f92b924bd44ee95c8dbd179245b4840913b2552311a739cb991b8a381c4f78bc1226a4b348458d471ce64ae46238b7507e64d9a78ecf1d1b5639cc99984169ce73c745888f149df3371454a92b9188d3dee74c8dbd179245b48408caf18e14db660e82f71b99396e5cb8b950016396c9b68cd31ef62efc7c58c1d1df1396e0058eb0a43305dc05052239b9e41f2870c42f1b7a305279fc3870cb240529b4ccfb19da3cc454c8d7b0eee37d46e68b290eea3c8403c938e96530d7c9aa4af5800e36dc69c4eb39d66115a9a4cb6d1296115a881ce0714b238cc6dc91f31a7d3ace2fd87c4a36f42149298c4696cf370c31251e19846350a8eece07121247726ffd1e11bfd4cd66ff8c8f266947be8f78dfea3ff47fc6ff4e0d9c1a37fa892d1251bfd449e8938dfe989f313c6ff520f8126) (ReplayFast.packedGroup 6 0x3b1c8bb4ded9bda3a625aecbc91d3144766598b41168a34940a9911c988b3b346224e6f9d9a39ba75dd08122ed3b7e76f91769daf3b5c7034e3f973238fa7c4cb991f113f5e5cc8fd69f5f3ebc7034fc39f86381a73eceed1cf93aa67548e06a28743448a19176a6eb4dd475d4b8b9c223a62987cd6d22ed375e5cc8dd6a1172e64845508d97324232869cb9922e544de5cc9136a2c343448b0517fa54645fa61bcff3186d39969518e64a2733f8c89c4ebd99663af2569d18d15a5455e8c691569f533ea4703516da2da45da8b7d17722de381a73ace2d1ce935de7168d769b233bb46c84f739dda364269bcd7f1a6d3a8e6bf8ea298873b346214e7ba1a239ea747d0d11d1d3a768c68e9c9c1343447044e31996638c26c9ceed1b25363e7768d8e98834dd46204bf597ea3dca86fceed21bd31667668c5896a33b3486750cd9d9a43327a7ce2d1e9d432e77690ca9e934a8c7a450c79d9a431a883d18d0501445e8c69116a13346343e24ddba6ea376a61ecd7f18793cae6bf8f2a9c3732cc70d4e87a5463a1a78dd2a31e353c5e7f18f16a6df3f8c78a4f1199663c42773ccb31dcd3c3e6bf8f0e977b3fcc05052f39fe6118a972cff314313b767f9828c9a3734ec68d4f09a1a23c22783d0d11e0d3c0e7f18f029e0338b478052bfa31a115a785cff30c8538967f987d098af434462b4efda1a23bf26cfd0d11b3d3bce7168ef29af338b46bc51519966370c76a8dd31d7a31cc1dc8c47170a38c2775ca630c42217c8688d3b1b3e2dac6238b43168e3baa744ceed007a3a228dcce071a3a20549608ae323713dbe76686251a8a39fc7b78d8097ab2f5460f8da097ab34748689177167a29e46cf8a631dbd2fde766919123352eae5d58e2ea49b30746d050a7a1a2109c4688efca3eb381c69a910323c2008c8fa52919c0e2dcc63b929097e32e6460b8fd69f1f0b2c7c74e5198d631bc7284f798a6e26647bc4c199832469a7a2cbf11e893dbe8d58e60971f43447838b8f1b3d46f6659918d18e62bac56a8cb5157e2dc428991bd0f8a3dbc75989b51bbe493485350c59966321c6428e1a9eeb398473f4dfd9afe32bc27084091e1d3a066aa8e069d333a648bb5191a246213c74651779d9a2e648bb8d1123223a046fe8f75218a2fdc73f8bd5173237f45fb8e7f22ee46441bb8cdf22a22ecc7564bd59d4a2f545d98e2497ab4544584806517aa38945f28bb51e1637d46ca8d5d11763e3c13c8b09257e37dc8c9939525721b2487852bfa34635a46d24f0ba5d6468c6b48da497ef2e648bb91911bfa2fdc7768eb697ef3a941bb915126ca2fdc7855177a3223a046fe8f7522ee2f7c95f8e251cfe272c6364e2597324b849638f0b244e468c6b48da4a2e3381c6539170a57f37f475291911d023dd48bb8b2b17be4afc7128edd1732216c97292f314163c2c3dd8bbd1ec138967668e071eea31dc6538e6f219e43149798e2518de2ba48f48c590b824dbc7d48fb72132441c5a88c8c9b33337c6af4f7599263dd475251779bfa3a048bb8d9922ee46446fe90d30a6e38bc9878e7ea1a7434c8c88dfd22ee216c5c58b5d25d645ec1e18c1326212d769878e7e97172e2c5ae907d2322434c6fe917710b6432473f92eb1c5e37dc8bd83c306d236b48068f5117da00dc31c4d9997324b847859227234635a46d250c99dda272c86450d39dda37f46858655219239fa9caccd327292d767768dfd22ee2d7432a8eb71cfd2d767668eed22ee3a048d592e11bfa2d7461c90d32322216c7408d991d9a2e648c8885b1bfa3a048f98d691f2e36948b38ced0eee0f0c6fa86fb1d5a3f246d6877517ca2ecc31c915109522c2472c91a3246a3cc26cccff716fa008c7cb91670eee0f0c6d68d990c71434e75b8e7e96bb3b348d5820b11a23fde7fb8dcea61f3bb475b51779bfa2e2c7409191257e3b745cc8ecd1dda3a9405a894525ca35a46d28e25219e468c8cb91771cfd2fde7768bf69dbb3b345cc8e811bfa3a948c88d691b4a3b747668b991bfa35a46d28e81218a3a9457b930f2346465c73f8eed21962d746364edd9baa4b3476e8f0b26cb1eec5aa8cbb26ca00427d6cdbd1da210bc12b8dc49c4b381c09a8c77194e4bcc5748fa918de3a94092872d17063e7c7128fb7220e3eb4869810f1f29434e7768b9916a232443aa8d2717062cf48699099195e1d748928e8919c639fc6af8777078637d46e6938320321dd47af4b8b9d9a381c6fe8c771d02329c8c892bf22123a947ba92cb024a04d49798c6f15d247a413d8c591f523e7c8678b8b26de3edc84c910716a23eb27bacb99193a326c7858e7f232e38ba965cecd25953a065cc8eed232237f47408f7526122e648898e7f1c061eec5e88f0a9c072e6477691131cfe380c55e8ee31aa60ed4306819b10b64a3c8898e7f17821eec6738b97172a381c0b68eb10ec22af47718c5d1fa24e5c75b8ea4a51f3c2c75b928f1d4a342c2068cdd1e963de496c88cf1f054c268a88bb3267239fc9848eed17324ce473f8bb317d21eec5d18ba11d6e3c2c7528ca119ba0a5492d8ee52196002c3b08abd1c2e34b46c38ee31db233245798f89182e416c39d8f6aa613496475b8ea49eeb3bb474091911bfa3dd48898e7f261237f47ba9191222639fc7018abd1dc6002c82c904d1aa6066c42d8383081a33747a58f83185e))) (q (ReplayFast.packedGroup 6 0x36946b48e6121d2368467d930d1b9635ec6fa87751e4232c45318ed49b5737145ac8737251234c48c890e9212a2b8c8e88f15200a3c546d58cfb1b4136ae5f48dc516b20fcc2b28ff71d861cdc9448d31232243a457191d1212a375478a8c251a4a3ac40058761157a37d46e0916b1b564934758800b1b42302462d4dab9bfe3d7c6d08cc5264a4c347558dcb211a383c83691510c4940166968be91baa36846628cfb15324c347558dcb226e383c77486250ec2370c76a8cb121a24d2c6e98cbd26492cde0a98b5c96b3371439b928915c6474484a8dd51b4a35a478a8da119f629e462b8e7b26fe3c24696803d14c62d6459b8c7d200a2d0c5a08dab1e06349429f8c251f7540166e28ae323a242546ea8da51ad23c5456b8ad51d8640149648ae31b8a474456b909515aa2c142d68ec31fee3fbc7ce8f151a6a43546398fc70ee63e527e3cc7315c631dc780899b0a7e05047e3830b20f61fcc7ae52c99fee4b246ea8ed50c4a383c92f8dcaa5933eec29f92c8984b3094999528995c6266c7804fbb9daa398278acdc5210a3c5468e90851b8a2b8c8e88fbb09ce26ec54a92891fee3b0c77c8ed49f772b8c6e291d1210a3bd47dd92889e2b499c39b91ff14f21c2462b4f1198e632bc7884ef99b862b8c95b8ed106f62b4e769858f15a53eee8428ed508121ae480f8b6517794ca61bd8ed0a4233684619c393182e2f6c3bb8df51b2a002c19790c31ed630cc9088f70a1d3425457191d121d2339466e8ce7265244dc7428eb71d5543a66ea91a91c2a36bc89b8ceb19c24902944c6251c1e36bc94490951baa44dc6d28d691cc243a48588e7d1b954ca66d78ce7212a44da858c9992162426e1c98da0a1d337d40058ee8a3a320fc8e84ed7a27e3a2c8428c9f196e4d845a88451226d31d65718d1d1e0142866378f95167e31dc9878c150eca434422893131f3e3d3c8cf83dd10d242847d452f99b423cc48424adda2962b7c56e8ed50c4a4c3c6de842f1c1e36bc846827915ae467496092f9228a39847618c9d244e444497f8a0b1cde3fda8a5ced50c4a383c6d7908d133209e456b907522963b543128e0f1b5e26648468ad718ea2bac7ca8c6b18de467489b8d1d1aed31d69878dbd085e09e476a86251c1e36bc8468ad71dbe31d47ca8aef15c62ba48ce92c12222434c92f9085194a3b5c6e98cbf140e43a46a9922aa297398466b8ae315d246747c5d2c1244e444266bd08d13322b5c7ca8c8518d631bc8ce8cd7226d43b68768f8a98eb3b54312930f1c1e36bc846899918ea31cc6358c6f1ba631245db8a0722954bee6538e6125f532de8428e53a206008c8f05073841623447fb521ba11a3f6c913921b1416444281ecf4d258141467308e15182a3b4c76a8d8100fa12646fe8dd2a09746a48d58e849c5308c47144c0b8c4a351473f8d8121b639828bbc6251cc2383c92f8dcaa6fb4df48bb4c099812302c6038cc517f62fa46748eb100161d8455e83b51c2e37d48259051207a410c6e08bdb1e463c84426907319d2301c6058eb1157a37047908f2317d230245cb8cc50ec22ebc0a9938f1ca6331465d9175264a04ac7b84e539fa2390c6178f710d66494a839d0731ee23d7c9928617271e33047b38bc1176e394c7e98349118232dc5f68f3e9ddb3bb484d52a3a5464ca2989d3131c0d43469788e06973b43445ce52ada55a381a840d1591c0d30c66188e069ef745dc7038cbd226a27bc16e8f7b085e37148408dc51f764ae46235081a102374c1998ef91e2932ce8bb8cb31ef5372670386931d0a126470786251b8636f468c842f1b8e3b0c5a18b45227e081c55d8dc89fe73fcc90c4eb3a31a3aca9a4d18d269147ee86891fa9fc73f8c78952519d9a4942598ccb316613cf679e8e0696373b3458d4ea19fc63a82626cecd18992f2674c8bc90232232c61a4bc9979210bc6e38a911b8930a66148e06a41f483c703529ba1a24a6a6bfcd7f1fe6368a991cff31b7a349445b87851b8e374c0bb9322a1ff434487f4bada1a22eb288acb99222946ae76691aa9db73b6c74c4cd59fe63352638ccb318e148ee91d8e069bab2e646ea4c69973231a2844ceed211147ce76691f29b573f8c6d54db59d9a36d28f4d1e91c0d47de8fb8e069a9732cc6a54c6398c6381a90accb324294dfe868937ea5c74b8c7034d71973235c28cdcecd233542e65cc90b895c335fc57051d59732475299acecd266937767f98ddca50f43449435201a402381a5f9ceed17e5335e7668e2d19ad35566aa8e06a33f38b48cf4bcb9796381a97ccb9925f12f0e7768bc2a7072e649c151fda1a247f2884cecd22112cee5cc8b3aa54f4a9c7034eb79dda3ada69eceed1a794a2e776928a998f4a8c663512d973244b28e7d1cf1c0d4e4e7169392a6c33b349b053639c5a4d8a816ce2d2059391e7168e46a56f38b495b52af9c5a4aba8b2cb9922c93d367a68e06a2232e64888533f9c5a4cfa91fd23f1c0d48c69188e06a61b3bb498652699d9a49a2949ceed25254a3669d928ca4f749ec70352a9a31a4aa294aceed2529481e9038e06a4134824703527fa1a249fa8e9cd3b23a548967169224a19f3b348675221a442381a8e8ce2d23a143267dd8e06a42f485c703523da47a381a8d6cb992359486e766921aa6233bb475b4f959f2a381a609d1591c0d3e7e7cf8e069d8f) (q (ReplayFast.packedGroup 6 0x3d547678d6319ea302472b4b799ab63b0c9338a630fb62bac2c78de31d1d2eee5dd93191fa12dde3c28dd29d7b2d2c6d04d5b9ab63af4674908519ca339c66e8b7716f23fdc7748d3d1d5637246e54ebd9ab62d145a18c6d24ce3ac400587611bea3af47588abd1dc6002c6fa876116022bf45318ee91b4a0dfc69e8ae31de61f8c4dc85631b3e368459e8dff14c60dfc5718ef30ac6367c59e8da121a23ac40058b0115fa2d145a18dbd1ba64ddc68c8d03224e371c6048ff318b60fb48024dff9b86450c3128fbd1c1e37fc6d78dcb0a9e4ba4614865525d62e848429137194a116c5de8b651e1e31fc6ed8d811e9602b44608e990c4205dc6e38e109d7b4b048a28daf1c1e34f43128eab1b8630a49bb90849ab7499c6ad914516862d046e2918d19d234f47558eb100161d846fa8c289ab731b45ac92c098534e0c5ed518da31a421259ccb391d4630a2636d26718da45049334c6d98da4ce46ad8a631dd236846048a791d7a34746cf4ebd8ec23b0c91c8dc51a6a2cf45b591b71e62311c26889291d763b4c6e986250772383c7548dcaa473298c2ab923916d63fdc2fc929aa47349fc78391ad87e63fda99cd08522273b0c53192871fee2eb487f8ae10cb60cb459c83f71d463e52636cb43168a2d0463690852226383c3128dc3231a4ddc6e251139dd236bc73e8dcb22264ce48d653779b7a34646e3801f019a05dc5fa518d8aae46328c2cb97172a339488993391abe379c7bf4c6d9dd231b40058df5230a36847698bb51b8631b455e8dc1001637d45318be926ee475c8b3885b0abe4c6c91c8cfb1b7a33a42ab8ebd1a4a28441c48eb5227e371c1888daf1d562f0c7424ebd9b7a3fcc75e8dc71ba62c9403e8dff0d5a358a91cc3491b8946163128e0f22ce34f46e54c6d99d23ac28c6c6b923fe4dba9bbcc1f1ccd3a3e5b68e8f1e0e3fdc8c69376966b2e5c5ca8ce717b22e9c3b093031fa13ba6774908b166a482474d8aeb1a8e34746368ce7174e4c0c8b44c6da5822e6c6bb8dd49dd3347459a84092116482474d8ce70b1e3ba455e8c5d17364b946258d2526313c2e20486b921923c2c7fb8b65137630f259ad08b166a31ac6364b359d36339c59a91690336430c3b092cd18de2ba48c29085226a102491c908b1a8e49ec6358adb18de3a6c6258dd519ce2e9c9608d1d1aed49ee8458d47226a2fa48d0927b1d36339c7588761157a31747168d2509c21ae4898934b263237143dd90fb22d24b349608e211c862ba495b81471bd938b6845927b1d36339c7588761226a468460b8c771a8e38b46238ca9195634746be8a95170646e46e24d7d9afa381a91cd267250e2eb46238c29249a38b2636d185210a31b493d9266966b46148428b071baa3c5c5838dd52116351c74d8eb1174e2af49608c5d15c635e48688b5926324adc933823f1bda374c1bd8eba9e2f31ac578cca508b639928c2d08b1a8e33a48c28af1230a2c1c6ea8bc1226a33a46848c6d1a46499c75887611a3a205430686fb1b8a3aec508810b1da20bd47508f171a4e2e1492a8c4695e33a6c7588ba7157a4b0462e8b59066e4c628c2cce9211645a49668ae918de3e5468a87651b4233ec8228e9b18da499c9208d73982e35ca822cda119f62ec4674819b21862af46e090451a6a422c6a393031c864b045ac8337230a142c9a58af09c5b44d48d08e8b1c66308c67f8d3f065a30f44dd8dc526da421c7de8e2ca4f7422c6a38ca508b63c6c7328d891baa4b0404988151b8931b69048c6b226a3b0c5318c6d226a33a4761927b16d629e468e8d9ea4f7311c7fb924d084e4a6c6e28eb10ec2421c92982f709a238b2636d08508b62b849438ff69c5b4b3475d8ae91ba60ee47ca4f9198e6128471852418ad236826c9cdf50eea364a8c7c33725d61ddc6fa93830eea364e790936199f6368275bcc8f15c63adc9b08d93231e48c275bcc8f1ee633a48d48ced191e39fc6e58c691cc231ac6c4923f1da9463e228862d18f92d666e28f1516b2499c9c98e93231e3adc6718ce91c2a42549204eb79d6e3682920d2411c5a3e42920d2411ba93ade78a8b5924ce4e4c749918f18362b8c67d8569240a0cbc2f7896b2122410c6e08d1500fa3c8c7909201109a351473f8f671c3a30547308dd321a23b52902c56918363dac2b48cfb198a306c39d82cb23da33cc9024f8599e63e1413e90f09d27306c661909b19da35ec3bb8d951aba0cbc7498da10e763e3c7988cf324aa22c47e9518f9b8a14fc8c78ae31d6e383c3128f01118a3b5275bcdcb212a3c0a874cb0121d13c0e89a8dd521d33a2c8918db4a72734749c98ed30c4a383c6d78b5924ce3c546e28ae323a242549448dd5226e36946b490e915c614fc78050e99cc238746588da0a72737149c98dc513624a2457191d11bc645345ac92671e2a43a478192111d6e38746588da09d6f44dc6d78eab1c1e3adc3128ef3255e3a146e187e310d23b4487b8c6d21be1a04005927b1a5a361c59e8f6a9e0737144d8914d15c647446ea8da51ad22d649338f151cc246a47818b351b413c0e6e58ef30fc631b464292071da932c6003822119f615a460b9235211d36ae0a991e71b412d666e28f151a622d648c88dab196246a4571873723a242546ea8d2d1e0648e47034f039b422a646e54cb18e6e425457191d1251246a46d791371baa) (ReplayFast.packedGroup 6 0x6b461e4e539ca63e5a5c6d07d1c62386c7fb8c7f171a00d49ba4d55a116351c9608ba91a8a30546aa8bb917824b3457490a0975334f49874f1d97722f049668ae92116351c9878f1d15ee2ee49878dc32116378c8be8e9b24d239845e88e7e9e3b4b045cd90a11a7a351285fcbb915ee2f049668dc30c4a422c6a3930f217e39847768d451e3a370c5dc8bc1259a2ba45d4930f15ee42ac85f8e611dda35148458d47232a42849604f1d9e3a0d2496050bf9a7a39fa855cba91772370c8458e9b261e49a47308bd11cfd49a68458e9b17824b345848cc7234610049344ba997722f045d492cc9aab2ee45e08d5525992ea65cd930e95ef2ee45e092cd1d764b8c98751f5a0fa3e5c8fa9222a2b32f0496691e91b8a10bc0a98b5d22b2381a875d08b1d362f049668c6f15d22c2464e91a325fe39bc7fb4bb99c7e2ee48458d4725822b8c68e8d76a197413c8458d472582432c805c4d524a239bc9a4c0231fed432e73090cb1cfd2ee65dc9349177245a45aa80111b8231745618fcf0ed2402c6d68b971ce24d948758d091a0a422c6ce885b0f7632ec6788de315ee33bc69c8f2f1752054c19b90ab184633e485f8e0b1faa44bc5ee8639181a304257bcde3177245a45aa81f51a1234148458d9d1a4e1da442d87bb176633c471f8af71b864aa440a8eb3085e346c6e18e3f22d22ee43dd885b1a1234148458d9d1bc64aa440a93650c4a413c73e8d45182a360458d91f32212008c6ff4d1b9f2e41f468d8aeb16e20f5468e92be9a373c946628c1717ce18345c580c10ba20bd44b98d1b1a2e0d5c6e48f3ea6933aec9a4930f22d22d543b48d091a0a422c6ce844f140e20ec693913520322dfc37d9239085e2d741dc8c7318a613842dd8f26a69345a46788bb316aa2b0c0fa9365197633bc9a48bdd264a33ec5a6912ea69345a46789349169a44ba91ccec324ce48e46e25349998a307c5f34dff9fee41f2759d0851b8a3c0c7308e7d1cfd4aa65758d27226a4aa47598dff269231b4217810922d93ace5758d27226a30e47468ec3085e4ddc08482f722da350c5b98eb2a5532bac89a92a9226a37fc2178b6d1a4e2b548838f9724764db47fb5107a20e377c19e851720d2346489a8dff085e2db408482f716ba45b46398d4b1c1a4db45bd4d19a0fa194c8ff8f0916ae3c1a883cb6d15d6441c84c865322da2ff483e52a998723a34761842f26ee042417b8b5d22da350c68e92a8a6ef3a346dc8c3920fa432490a808f16b94db68f990ff1cc202ec73f4dff9a4e3b0c842923b188e3fdc17b865b084e4dfc6e2523d96da48f47fb865b22c131b64a591dd23fa0e448ff8f269b93299c76d51a5a26a42148899266a653252c8ee4d7fa3222de683e90731871432661c8e8d20fa36e48648d42977338fc8458e9b177235149138c149773422c5e88e9aa09f328c64f8f749acb33d45f98ce5242149ce2048b819932126401a8c3d1e1e2e0463f93751fed2fce5f98b4b1b412fce7748bf31b9649cc642920719ea35946478e0f0c4a370c769904f1da633d46d08bb916f24812827d08506f63b4468e8ddc9acb323c70786251b8633d46928d65169636826b2cda1198a305c6b29085248233ec5dc8f2116f2413c6e08f6b1da63e3c39d8f84a4e73ba45f98dcb1c1e18946e1927319d242146b28ee917e6372c70786251afe3b4c9398cdd1d0a33a48428dc319ea102424c80351e1e31fc6ed81ab1f5e18841bd8ed09aff3ba45f98dcb24e633a48428e0f0c4a370c6b28d7ea4e749cc5a58da0a4e73ba45f98dcb1c1e18946e18cf524e63a145dc90850812359424c8f0f18fe4ca47748bf31b96383c3128dc324e62ee48428d651afd4ca676980351bb606ac7d7862126512ee667a8da1182e33145d88be9248233ec5dc8e4123da45dc7e4932521223734594898519ed2ee66d08cfb2482305c6628be91da6390490291ed0bde361c8798baf264a397c5dc91a4a2ef231c2cb8f211e4621347094b2996524242939ccf51b423ba45f98dcb1c1e18949398cf51dd22fcc6e58e0f0c4a370c6b291771dd22fcc6e58e0f0c4a370c6b28d7ea2ef3b4c1bd8ed11a3a3772939d08516f2413c9028ed2a09f368467d8cf52482305c87b8e410016385c8f6904f18b6356c612927321dd2de61978e1721ed35fe2c78409240e322c6bf4d659aca36f26adcc1708a6423a5f9c5e1211133d6774926719ea323c6728bf324ce356c67a8ce9210a33747618a631c1e3a1431284991b8636f46b28b7897e72fcc6e54d65803e1ae46e38d651b892de661e8ae10e7e3fda67aceb11ab633d49268c4724ce2de469e8ee91b4a35a46898da1183e4a1c7699177210933d63b08be919ea37249338d5b1d862de491c8dc518da34f45318ee91c76372c70786251bfe3b4a6e4cda1198a2ebc5cb8fd098db356c9338ec316f248e46e28d3d14c63ba46368dc91b96383c3128dff1da531b667a876124ce34f46368be926da3aac6618baf172e3f426ffcd5312f61d846d08fbd14f247b4623850b16d64a1c96d8efd210a34943c291509b93002c6fa876124ce356c614911321094db659991651af2467c3588dd7189533d6005904f0ec2356c9338ec316f248e46e28d3d1dd233d40058df50ec2356c9338ec3247237146148bdb210a3684602928726da311a67acdcb1c1e18947698bb71076))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0c5e08537259a4ce46378ae907723e5299ccdd3267232f46778af51b554ce67cb8c431cc24a2c73f53119c7e45a487493651cc239fc9888ea49be736f4217908b1a8e44d49758ceb13321ddc6fa8fcf117637cc96093991c5e2eac29b8e9f23da464c65e9339066e391491c5339a116351c675899925d637d445d8df3258238bc74f8d250a6e464c9cc8d1d1b7a10bc89a8e8b1c662eac69f92cd1b2a0f0c7618f97267230e460c88150c1a371476888371ef5391672292549be736f421790d116b24bbc6e94be3a26a2ee46de842f1d863a2c8458d4717c619549758ceb1e5226646fa8d95258222ec5718b5925aa463c8b492cd1f2e14dc6378df3272a3e546928b911a2a371c6d08c1f166e423a5f1cbb917c63b5489a8dbd085e3b0c8458d4722fa2c1c65d8bb71baa3c0c41d90e721f231745618b55258249947cb83371d6e4c62781d17d160e2ee45f18ed51b7a10bc8458d471b8a2d6478192c11cc24d9473f93111d49499689a8bb91b7a10bc7618e7d209e499473f517d97722f8c76a91351b7a10bc761908b1a8e45a49668ae922fa422c6a38bc317724b345748ef297870d24960517d9b8a2d64960917d232a2f0c6218e611cfa39fa5e1cf970df6054c61c8dd3254e09ec7308e7f1d4a00f45e14ef39a3a23049018ef297c736f45f191351b7a10bc8458d4722fe2c1c6ea8bb7197644d46de842f1d86422c6a3883b21f22b0c5aa92c115c64adc6bc8ed106f630e28bfd23916b21bec9604be3a59a2ba45f1917f256e2304768517fa116351c1a492c097c744d4217908b1a8e48e45ac86fb258149968058e6096a7422c6a392c11d36348c7a68bc116a639ca686d2151ba5474673d8ff69fc74dcc04d8ff713763f8a913cb5925812ee65dc922723a23aec9878d0d2116351c9048e9b24ca2f8c9cc92c0a4cb2e6c96651d1977244d49138ec3085e370c84591d120fa499474d8c6b261e28448bf8e61262609e49348bb5142231ac5838dd51cca323c7565269a59a2ba40498f3d1f2a3e7c9538f1b1a2a1d946938b5d191e32947928d0325d2307c3bb8f3126aa3832932d07d2116351c79492c1212a37545718e7497c72f8c70351d19772195489a92271d8610bc8458d47261e47448b492651772195498791d122d2370c684920924d239841a49312a4cb3a6c79485372582464c8688cbd16b947465e092d50692348a913cbb92116489c8e8926523a2489c6e18d09261e43ac73083492625499674d908b1a8e3ca49608ae3133233ac89a930f21a2195497592d50eee37d48b492cd117614dc63792ef1be64e547ca8b5d1a4a0cdc1b48d15085e3e5c6e38e8b1b42033460f926521214c4e9048c6b1a1231dc8458d472582348c83a8ae3205a3624868919f17821d946ea8f9f262639cc84f81f8a3a3489c5dc908b1a3a47448458d4725464b0442d86551d764bac7178de71bee3de49878d25066e345c40a8de91f2e28c461c51d1a6fa3a6a743ca7923f54a8e75d930f1736391c6ea52279772489c9518e86a29b2bac8a689b123a13a1e75d8aeb2116351c987937d08e63a6c74392eb1b2a0cbc6fa88bb0eee3f3c7e48de71aba26642c7847315d619549cc885b1c5e4b3429b92c71bee3de49ca8a4123262f946928d17257e32f46f48b6d1c8a33dc6968c39212236842178cb31f2e49549124e87a58242548e8d1d11ba948967c78f6aa547489c5dc908b1a8e4a8c5e092cd244a3ca484a92c0a44b2ee48458e9b17824b340498c6f2116351c9878a11212a3c6c9608c8f176a3ab2951cbb90caa489c6e1908b226a38fc9518e3f2116351c71792c1107e4892951ce9b21d6348c0858e6104f2216c9878a1125463a1c7528d071b320f0c80a8d170df648e461c8733085e474c5c552279772370c9138e61225a3804987522595c64892700d08b1a8e38049608e3f170645a46e2842f2116351c96090d116ba32fc5db8a0722d21954691928325e92e0e7238eba9c0345a471f908b27323a6c987937d251b37142178d1d0e661bec5c58c390f121884531928d1c02367c5c18ff6a25b422c5e092cd225a31c45e092cd18de2ba47ca8d1522b219542788279261e4df422d8bb524e6353466f8ea4a2b33e5c8ac8f3122a931c674d8df71a4a14dc6e2842f25d64b1c79491930eee2f9475d8cbd1f922d748b68cb318e23e5c65a8cf715ed44b65e092cd2116351c960912d17824b346378ae91b8a10bc7ca8d151bee349485f8ebb25d6365498790d10eca2d749118e3702a6063c6818c1f211e3e5c59b8edaa25b3a6c89690751ce6345459e8b531c6e43747988f96a2b333b45f28eac966f033493250bf97364c3a913cbb9244e42fc913908b1a8e2cdc69292271b8a10bc8bf85371a4a2f049668f2923263aec65e8cb322b23e5a59bd2c121d6468c5e092cd15d237142179231193e4c3c7cb90d1166d42fe6fb90ea95ef3cc471b5227a2d238fc8458d4721d64e649b192c0a1d7422c74d90eb244e38fa8d1c45109aa37528bfd08b1d3632746358e65234645fa5dccdc30c4a2ee45e092cd15d231bc57b90bf1e3a34946aa8ba91a8a30547ca8e0b17824b34637908b04f645fc97090ab1d35382e6e2907d085e370c31290eb232a36048d58dcf1ca6054c5ae83b9261d42ae8ca8d80a6eb41f46e28d2502a6063c9878f971db6429420480cd1fee) (q (ReplayFast.packedGroup 6 0x3c249878d2d0722374c7cb8cfd0f0a33a461250eb8a1647b2588cd1d15d64afc7b08b1117664b328d6c56523592ee65af8f2aa6e7422c9b98e9b226a2ee46de842f1d8643ac9458ed51cc239fc83a8d15177236f421791351d864c447cb908b26e63a6c6a38da1175a31d273fcbd11cfd2eb66768f3117ca3ab2988cbb91b7a10bc9b993111b8a422c74d8d4718ea44d4761881518724a1c68e8bac98eb4b046c48c74a0eb44d45dc8dbd085e3b0c9b990eb25163b5473093111b8a422c74d8c6b20ea3e5457583491dbd4a2e5dc8dbd085e4c446e291351d864dcc875908b1d36351c904928b21164dcc74d9209177236f421793111b8a44d476190eb1a8e4c4c65092c11bba374c1a48d9b2116351c9b98e9b262632849608bb91b7a10bc9888dc50f0a36845e88e7f19da459c54c8d92a5173e5c22d8ca522264a2c6d08ca1187249cc9608ea51cc20d247694ea5977236f42178e7f1d4a337c5b14ddd98d6212c1dc8e651f2a2ba46ea4ca198d6362491f5313977236f421793111b8a44d484593731d36482476190eb1a8e323c989908b26e63a6c6508c97191e2ee46de842f2622371489a92091d8643ac6ee8cfb18162ee46de842f262220546e24c0b9872298c9918c0b153239fc73083491da5302e7908d93000e4de470b8c0b06923b4a6eecbb91b7a36842175313a5824c4c8688d891cc236846e9919f1da630e49208fcaa62344d45dc8dbd085e3b0c9b990eb2116351c6958b5925824c446ee8e611daa3b4c37d92389bbb4c448458d47177236f42178d2b16b24b049b98e9b226a3b0c6ee908b26e62f4474d4ddd9cfe377476f914d002235749bc91671b3234b47cb8ea501362e028a6cbb504f23d828eecc6b1e36399473dc0931ba937765dc8dbd085e36848458d471a562d6496093731d3644d45089239182e183476884f50c42377476e8d1525f149fe68e873324fe3b447fb87891cf54c4689a8bb91b7a10bc761937321d6422c74d92091daa39849889135177236f42178ec321164dcc74d920f1baa042c7f18f971a8e34ac5ac92c1259a2ecc6788cc31b422a648e8916b18721ddc6ca8c17065e4772988cbd11cfd47767e9873b1ed53d8642d8f60a6e72ee46de842f226a468476193731f2e33ec6778b4d23ba3714988908b1a8e453496087bb23a230e460b92410df6409c9b38cb1197a32ec5bf901b1b6e4e3c8b4939722ed409e3dd8bb91b7a10bc89a91a11d864dcc7cb8cfb19de2d348458d471a62305c92086fb204e4d9c658815316fe36dc9c792c522ed47463298a7923a22db4329927ea6e72ee46de842f226a46848ee8dc526223b0c8458d4726e648547fb8c471ba632f47ba8d2d25624e4c8f992c11dc21eec675929f1c5e37d429b88bb1a713dd65dc93111b7a10bc8ee8dc5242a374c65e91351d864dcc7fb832d137630f4692873d1b8e299c7ba8ce119d639f45dc8dbd085e47746e291351d864c449b98ff713762f8c76a8f6e9eeb3cdc5dc93111b7a10bc8ee8dc5226a4dcc7618ff717c63b5445d8df525d639f48f98f74a56332f467f86ad23864ac41738957031e3d128eecbe31daa44d45dc8dbd085e3b0c8458d4723ba4b0489d8c8f19d633bc7cb8f7324a144ee89d8bb91b7a10bc89a8ec32622422c6a391dd25822f8c76a92012116351c8ee92c1177236f421791351d864c448d0913b16c630e45b6819f173a2e3c7fb873f231e3e5a900d2012276422c6a391dd25824c440cf91faa40330e49008e7f1cc23a046ea90cb1f2e49047d652019b7a10bc89a91a1182e2bac7618f732402304c6518d151ba6487c7cb4b63a1362eea89dcbb91b7a10bc89a8ec32116351c8ee92c11a5a44ec61c8b631f2e46848d18bbb17c63b549889135177236f42178ec3209e3b84740900b1ba92eee60b8d7b1b2a35741978f6b1f1e33fc6dd51a3a26a2ee46de842f1d86323c67591a31dc1494673f8e612347468c9288e6f2691437e6378f9496c744d45dc8dbd085e3b0c89d8c391a5a4c447d6c33719de44d48d08c1719f64aac9c0845318a144ee5dc8dbd085e44d476193112116351c8ee92c117c63b545758b95033e00f46d0913b13323c0473f91a31cc147765dc8dbd085e4c4489a8ec3102a30e46d087bb172a44ec6958d1d23ba3eb28fdd31116da2f8c76a8bb91b7a10bc89a8ec323f63c1c5c78b631fee082c73090df1cfd44ee69687091f2e33bc67d83371e42001c2cb913b1b6e2eea5f1d311226a2ee46de842f1d86422c6a3858f17c64b047858bb91b7a10bc988908b1a8e2f8c9608da1226a3b0c8e791412621473e61c902702a6374c63991ce9e173e5c7858dc5102a36f48d2842e9e1711cc7855027a3ce1dd40038e711b6e409a5f1d31115d62e6c14d8d771ba9487e6818cef0ad2487a988d08b1a8e4c449608bb917c63b7c5718df31da634f473f8e6123463474780531197c63b7c89a8bb91b7a10bc76193111a5636748b48f2f047e3a7c62f819517ca205468e8fad18721e245318d9f16d62ff2797cbb917c63b7c9888d9d259a31bc5748dd307723e525fed087188d3676682885b0f76342489a8dbd085e3b0c8458b551b3a2ff40088d2705ee374c62e8c4718e60ee47188d2509c23cbc6778f96a6232ee45f18edf1be63b4c6de842f1b8a4c4489a8bb91b7a10bc5f18edf247237143dd8df31da6) (ReplayFast.packedGroup 6 0x307c8eb8c0521d9422e6d28ece96cf2d9c7074ecf9d9e422c6a39373258242546ea8ae31ce94dce7678d2b26e63a6c67387bb1a3a45a45ec8b551d3545a68b492cd09e23ff47fd8e43174e4c6c6ac8f6d197a34a45f28e171a4a3dec981842f22dd2f6674d937303ea354c5ec4ba783364dca767ce9b26e63b3c0fa8d5317b13b3e7678ba71b8a10bc8e8907d18723a6c3dd937319ce4c145aa86fb1a3a45a49668ffb1c8635647b68f61197a34a470b8d2517ca455c7bd8b711f2e32c471b53059d9e4dcc74d87bb16aa3d848b48bb5260a3aec6e28dbe974f3a6c3dd937319ce2e9c98291689d9f422c6a392c11d9e38fc5718d1d1aed3e460068f909d9f2f049668ecf1736304c6c44ecfa6e63a6c7218ecf1d364dcc7218ae323a23ba495b842f171636f40a38ebb20fa0dec61c4ecf9b123b3c5be90eb085e36f49874ecfa1a23b3c9b98e9b21a230ec3b0913516b2311c6d0924d1f7a3b7a767c42f1b7a4c3a6c4ce9b26e6390c6c48ecf16fa43ac2174d899d364dcc61d8761226a3b3c2178b59188e49348438d88a1d743ac5ac4d899ba64c3a767cdbd261d3a6e8458d471d363b3c9668ae91b12422c74d91d126e638746828c391f2e33a47384d89a582362468e8f009a0b47449b98e1d1d9e45a49668ae921163a6c63591351d8610bc6de8d050126483c79e8f9f254e3aec6938b5d033639dc3b086fb1d1a36e46a18cfd26a9341689a8ec3085e36f4682907c9c3b474470e8c391996422c74d8ca501364772665d08b1d361bec40a8dc51b7e4df270ed08b1d36329489a8ec3085e36f470e907d19964c3a70ed1351d8610bc6de8d059a0a422c74d8e1d26f93b3e8458e9b1a8e3b3c5838dd5211640b474d4ecfa5822c1c6ea8ecf1e2e44d471886fb102a4c3c76f8dbd085e3b0c7f18dc49c63474461c8e309fc7042c7f14e31a26a3b0c2178dbd160e375478b930e9d9f474476791d126e633a48428db9085e3a346de86fb26f93b3e7388c391d1a44d4761842f1b7a4dcc758876118d64c3c9be8f5506923b3c5ae907d1a86212c1dc88871c6139c69b98c6b0df64df46de842f1dd2421476f924115d6304c7ca8dd31a2a33f46b98da0a3a347442178dbd2116351c73892c118ba2c1c6ea8d79261d31768b4908b1a8e39c49608ae323a210bc6de937318ba422c6a38e71258247442178dbd1b12467c9874c5d9d36339c29b8c3b1c862af462e930f21a24adc1bf8b5d171632f41948f371db634945318ff2a2af36f475d8b5d22da455a738ce71259a2ba48b4908b16223a6c63593731a0a35c48e8842f1b7a370c312930f26fa4a4c5da8f951a8a34541dc8b5d24b248242178dbd1b861894617925b085e36f46e18625241230bc5d08bb526e6066c635885b00161d8455e83b52092414c7718f510e662fbc7a48ba117464dcc0cd8cdd25ba3b927a4cd811e921ab46a84f499ee21b9c76d83ed1e9149667b0925903ea36046a98c9724b7332c9b9842f1b7a370c3128d5924b633a46c0927308b63e5c1a4907ca4e70d2483e92731f2d332e50891dc9e932aec7a44c2f97422e8c5da93730336216c6478c971ab2360455e83b51dca3b8c7a892dda5ba30bc66591a70d5a340461092ed1a0230846b1932aa5db358c173895725d939c68458b111d3631ac9b98d051ae247442178dbd160e37547388ba317424c3c9be92931a8a2bc47329373085e36f46e18625192e36047728c8f160e37547588ecf0ec23dc47aa8b7f025602b41a48b5d224a3e5c76d8bc91a3a0ee48628b8520fa13347504e65960e37546358e6514220d24946907c9ce32ecc9b98f6103ea39c46a990e517662efc7b050e5a1ca33447584bbf83ea354c5618bb326e62fa475890c1177e333c2af8f7118562f9a588d37319ce2e9c3dd91d1085e36f49b99169259a3ff461d8ffb1d76002c65e8b6d1ce22d748b68b11242d47469b9908b23a23a6c86f8b350f76216c8ba8f4d26e6422c8e88e9b21be339c5d34f4da2d24b3461d8e4303363db47fd8e171a524c6c6928be51a3a4c147bd50dfa116351c9608ae326e6422c8e88e9b21be3ba478087370156371499f8e3f261e390c0a38ed0a3a3437c89a93732116351c6848c6b23a23d349448dc5069247427a6d2c115c63d345a98d23267e36845e092371baa307c73987611f3e43745b58d27236d4a2689a8ec326e6422c6a3928925822f546478ce923ba026c7cb4bd5a3a231ac86f9373176a2f548e893731dd244d47618ecf188e2dac93f930e97ab4b34574920f1f3e3ac47ca8bd51a4e002c68a8d62a5131cdc94451d1a6e63ba48e88edea1bf4dcc77491d11dbe4dcc8458d4721be44d48458d471cae4b048ba8e9b1cf6422c8e88d471cae4b049b991351d1638cc7618c231a7e49f484591751d364c6468a844f178a368298cd2cd01260d246e2527d8ec24ccc68e8e091f2d39ee6238e1d1b8a3cf40858dd4a1bf437c84591751d3639ec1a48dc4a1bf4b045718f4d16b23a6c86f92cd19762edc41d927c9cf7042c73d4e1da116351c1a492c0a2eb2ed442d93730f764c6c7b08ffd0a9e2b0c8b4917523d9395e9b99135211636245ac8e9b19ce3ac43b08e5726e6339c7588abd18ba3874291833726324b6c8b48bd7208a3cdc65e8ec69caf368460f8fbd1cad4746609913526e63b0c8e88dc514f22db47748d1d1d0e))) (q (ReplayFast.packedGroup 6 0x48e41c98cb7238a365419783c31c6a0a7466f8bd9210a305c6b2915f190a36846ea9239072632dc8e28d9522be0f0c71a829d19be2f648428c9f214a34dc6268b5d1a22308c80f88991b89321660a8dbd1ba632146b38c22990b421427084091bfa30f46428c4f11323dac7458dc50596484c7194ed39d763b4c6de8e61193e3f646818d6718463ebc1978c1709ce3dac6e28dbb1f1d3ebe626901f016a06ac6e28faf0c421e5c7684fd99b7a4e3c6e98cff1fb237f43948c239a6603347a5895f1b8d32de8458bd9210a37546d092390726359465b8d951846457c991908b193237f469b8499214a3fa2991cdd31b8630543128d8122124c8a611d08b196e36541978d5d0eee35945ec9085193237546d092390726305c6b48ebb1da618947308d81093244246fe8dc51ba63dac8438f8ea14b139c991c8991b8932de8458d6517b2421464c8409247237546b48cb721162f6484293231b8a1ae46b28c99081237546d092390726305c6b490a5264637145ec90851baa308c70a910909ce440c742919b1d1636bc975913e9c2b422c6d08cff1aca2f648428c991baa48e41c98c171ad2305470a90511b02424c24c90f11bfa1ab46e950a5a3da0b2c7b585ef214a38548288d81212212646488f0e996f3b4c3128e611c1e36046d7849925c246ac2008035196e376c6208e8b18fe2c5c57e8f0f2162116c89b50a5a21242942738e85188e466c6d790b1227d4c8e44c92389933422c64f8c991fd338546c04bd99baa368491c8393182e33ec5ec8ced1fd23c843c2903f23da0b2c7b585ef11324e3a91cd08b1baa36846b28d6924ce298c53c92392646499c53c8a631662342c6ea926724722cc475a8eeb1b42307c5d89113193e046c69b5113a10a33b467d8a99222634546318e8b188e47845c84eeb94f22ec46d08ced15323f2c7148eeb118237b2685d0850236347462b53239d763b4c730932314c6046c68e8c56a6474c8c8424e29953233b467d8c1f18462e466908fbd22ee37d48e24c6399da2d145a08ee722d634946c951139b42307c97c4d37995e138469b4b31a11648e49338dd51aca30545988ec32226374c631908b1aca30546ea9267247236f459891131ba6368460f8cfb19da2a645c88d151c52298c0bb81a725e5318e8428c6309c22b847fb4e299b8e22dc6c98f21215e165c0ed83eb126e3ef48f6894d1c512e4654c8ced19f636f49c0909117221ddc2cb8dc7215e3c8c0bb8d0b1a663d6a889cda1222642146768a991f952cc68458d65235236bc8468c152472499c5318dd51b422d1457e8b41264642145988f111ba616cc6819315211636846b28c151baa499c53192392646421422d8cd511823b4298ad13f20da4bac11f93150eed3c462708f10a64733b454c916b2646364a91cd08b24ce37546d08d651ad2371491c919116862d0460a8e61231a3b4c6768a991cea35ea6eacecf1b4235946ea85ef1a7a353c6e58eab2352383c3128dc31da64a5489e8dc523223b3c69e8eab252a45146e58e0f0c4a3b4c5ac86fb258144f68a28afd211a0d249608bcb21a244fc6e9823f20da44f294acecf1b42375469e8dcb1c1e18947698c1f1aca46a42f78e8b252a308c5be91031a6a46dc7678e8b1aca375469e8dcb23524a5461191031c1e189476985ef24aa13445ec51b7a47213448db52959d9e3a2c69e8dcb1c1e18947698d652352311c94a8eb524ce37145ec9123210a327c6555295a3523ad444c92669bab36846b28dd52352383c3128ed3252a3aac7b88f931aca37548d492951d56383c3128ed31b42308c5778b7d18463dc46b28dd523524a547558e0f0c4a3b4c6e18d31232237148208d3f1be245141a492c115c63bca577d267240a440c745914511322d6437d92c09f273e4c70786251da6370c577889924ce29e477588c11da12bbe8a28e0f0c4a3b4c6b291a91b8a2d648c886fb25813e4e7458c471d6a499c44c92051b8a421465b8cab8d7232ac69b4eb594c629e4821504191a231127b8cd651baa46a494a8eab1b42383c3128ed3191e321464f8c93193a4214742920524ce46445318a791b8a3dc453c8da119f6383c3128ed3183e370c19b90411f7a47b4775812b0e523b4475a88f112ce37047c95041866e368467d8c1f0b2e3ad4790812b0622301c8f684d11a4243c48208d631ba62bbc1dc8f949ee344fc76190431fee234468e8c56a087082c5b58efc9bab3b3c69e8dca97b3422c7678da1182e35946b4924117b236849208c171baa3a6c920916a97b32f647678cfb1b8a17bc4b590912086370468a8d3d1b9646a470791090c4a3a146e18ed319c63d7c03e8f211e463dc46e98d25109a2df49298f671a4e447486291691d852f669028ed30c4a39847078dcb252b326c94a5169a596339e0928ff69d371ddc6ca8d5d24aa489619792249bab37146ea8a9919da45ac8458d2719f635946e28d690eee37d43ba8e751da639848c88c171e424e3c03c90909ceb3654197877719f6371460f9205212248e468a807d168a374c2dd8ee69bab422c54c8d651b86305475d8625221236048e28d95065e48148c8d2672322298c53c855718ad4dce3c28d92981333e46048c5a9a8f10bc6fa8ce51af634b43738a371db62e2c00f82691a3a2ef27bfcb95172e3dfa876cb67211939be64e8a0b1cdd2d9e5b38daea3af) (q (ReplayFast.packedGroup 6 0x368467d8c1718a22ddc3c2903f271e47b42f7920c96ef3b3c67d92411baa3c846768dcb1c1e3b543124c139b4239f484292411baa33ec6288d91191e3c849878edf18262dda56ac00d15ae2b54742851321d243147738f9125962d140928f989d0b09ec90b51a99d0a46a2679cda1182e3314165873b23da33cc7e951c5a11633b46d08cfb182e2ec46ea8ed517e218948e28d811d1e44249c78dc50f0a31447904b579b422d5c5dc8da116ae37546578da10726499c5b69160995f32bc9338c171a06139c6e292f90caa48946c28add255e1e5c7684d03993e340c6538c4d16a24dcc5b98b4122be22646ca8dc521621bec77a8bff25812d0660b91f31fee3b0c5a08b47222e422c8d58dd519be360476a8624a22f35ec3bb90911a2a347488b537395d631dc09a8fa89773421454c8ced1772499c8b593731b8a213c53c937e977333b454c8d5b22d532be5b6916096af36846ea8b571a5a2a641c99085261e499c08d8c9f1ba62db477e8caf17712d5e5758b5724ce2db46868edd1a1a2d5c9338da11b264d945ab92671b422ec46ea930f1ba600348fb8e2918c6311a76ed0850e12046c76e8efd156a2d7c7518f949b2733b46ea820b11a23fdc761930f1682374c0068d7b19f6307c3bb8d93165234946238b451dcd34365ab92671b4237546868b6d15d6003484c8e8b1d8648f48fb8db926d2311a686cdd3261d458608d9160a6d330749b451f7841647da84ccb41168e42625abcda11baa305c5ab8dd51a1a36548b59085178e485444c8dc4978f374c9874b578caa4be46e9800d229636143bb8d951aba0cbc7b58f8f19fe4e3a97ccdd5261d34366d08c170726375444c915f08a637149878d0d25f14d966e2936516ae4dfa795d10317b22dac8f04c239846374c6578f2aa6cb2db43298f069887422c6b486251cc23bd46da919b2212310c88891371b022b5c56a92c1172a2e5c9b29195178d447e681911e9bab34746ea8e6717e646a470786251b863af46c68ec3170a39a47fb908126de36349a48e69188e33e48408ec31fee2e145c7926724823af47158e8b1baa399c5f991a9234234ac8d48775000e165c6c39055203636dc6e68d270d5a023c8258db52336311409292711ed6326c86686811d563bfc59d91370f764e5a8d0cd1f23414dbe6e989e50b76144c862936f1726431a8d0cdb5233631140928c9b219a3aac13d91369cd336349a48dd51c1e18946e18b851d7a47dc6e98cfd16fa47b45c792672482399c5f98e6912d637047af904a970b2e3c9338d8d2692490475e8e2b1d1637547338bf32352448c8408b7d16e62e148f691a119f639a42f791512122345403e8aeb257d39a69a48b8f24ce490475e8e2b05963daa8a8cdd51c1e18946e18dd326922df48f68b8f24ce49046de896b1b82454469281a71cd225346e351519baa383c3128b7d22a142066e28b8f24ce22645c792671b1a4d249208c47169a3a2c8f08ebd1c56375470786251b8631448408cf90f0a421c4948f211cd21e4c46390f119a2338c7098dfb1e760a9c79c5081a102374a9a4cec31baa399c5f991a9210a4d2475e90851baa399c5f991a9194e3aa4626813525213aa676190851baa399c5f991a9193e31147fb5349835a4d226c6cebd2412399c575858f1b1a3aa4755913f1b422e3c9338dd51c1e18945698c1b16022bf46e1911d25ca3af42c78dd51c1e18945698b8f24ce443c44c8dc4a23b421467d911d270201f48408dd2a5cb3af49048e6715d6163c6c68ea91d5644fc6d08b8f24ce3754707862515a6306c5808afd17e646a46e18c1325ca374c6928d0300fa38946818d2d0812470c84287751a3d389671286211da24e0484284e7118237129c0d24118fa4e025c7cdd51cce2fcc8d48ebd14c62db43ed8b8f1e0e082c7fb8e9d1d85399e6d08d1d1aca399c842840919ea426c6ea8e0f0c4a370c75e91a9193e30c46e9923908121ae42738bbd16ca30f291ccdc5247222640d680231fee2b4c7614cf59baa3af467a92671dba46a291ccc17244a471482552258eee36546ae908724493b765b6811b1e0d399e6ea8e0f0c4a370c75e8d6519da2a648d48e67153233b475e8d5b2376305c67d8bfb1baa383c3128dc31b7a471474790911a2a24dc7b5896b1b823c8c790884d1a4a371c0bb8edd182611cc91c8dd29ccf499c5318b6d0fb6399c6cf8f0716c2213c6e28fcb1ba6279471252e5a5ca2d6c76e4e8f8bde48348bb4d5b99f62fec6ca8d5b17e1375675e8dd524ce3a3c5d88b691916481a747cecf21163af46ea92671d3a3b0c5318aeb0b1e1f6c74792f3241234f46348dcb1aca368454c8b63235a37147148fcb188e082c60a8c131ba52d8e75e8a630fb62db47834dd59d9e4bcc69e8dcb1d7a48246348dd516c6426c8b58bf18eee37d43ba8fd717e233ec848938f1d3601e47904b6397f636826eacda11d9e4bcc69e8dcb21363af467d8d5b1b2a45aa979cecf210a4bcc73e8dcaa5e736bc9798dc51d7a48246d0908d1baa2d8c6758fdb102a4b045cd8e47226d375675e914124cd4bce75e858f210a102435c847325c92ef65de84c725e53af675e8dd497b3327c08d90c703563bf2742d1091d0948e63c28dc49bab422c6b48d651b42375491c8c1707262f648428409196e337c14e91c50eee0f0c6ca8d5d1c6a3b4c8458dd51b42) (ReplayFast.packedGroup 6 0x35ec6fa800b1c9d405e6de8dc30c4a405c88a8df517b535ce8448d731b7a3aec97190849eff002c91552e3a5c63dfc6a9922aa10b3b3c6de8dc30c4a383c6e54d739ae6378c5a4908519d23c946b4917699d336f45a68b491b8618948428f2519d23a3477e90db22c93bf66de90851dfa2d247928d131b86189485c8b4d19d2307c236819b167a339432a90c300161d841da8dc51bea47fc85a922317423ef49a3850b20312cf67678dbd1b8618947078dcaa17342e47078dae9dfb29e462b8efd167a2dac6808dbd1b861894730819b16923c946de90c10ec237148928e0d1b722dd49874e619b624b041bf930ea5c736f46e186251c76383c6d7930f211a48249718c489ae736f47678dc30c4a46147078dca9ad3339461951779b7a3b3c6e186251c1e372a8b2d01722ca445286dcecf1b7a370c3128e3b1c1e372a674cdbd1d9e2e5c5ca8dc30c4a36e47078ce919f6372c6e28a9921b6430c8d8917703363f42680cecf1b9636f46e186251c1d2dd67de929b244542166de8ecf1a26370c3128f971c1e33a46d78dcb1b8a430c0cd9017217245966fa92eaa17336f476a8dc30c4a36c485c91649b8b002c3b08df5185136f66de8ed5885e37567678dd51daa18947078dc5210a2dd473e8dcaa71734049c54dc5a11637546e28d691ae63b547304d739ae64c349338da126664812986cecf16ea375476a86251c1e4c346e54dc59b8a3a2493388991ae537166e28b751d56326c6c84dc59d12499c6b986fb1b8a466c89192271d15466e6e28e8924ce35cc8cd90e91b89466e8cd90cf0a7e09ec8888fa6a3373b3c5ba8dd51936372c7078ed50c493a267678b751baa3a246e58e0f1daa1892863d0732082431c7fb81ab20853a2664d8e8896eb422c5ba8d691baa3b54730919b24ce18947078daf17ee35cc32a8bd91d624214795811b1d1646ac8a28d8106924b045e58ed725d64b549b04bd9a11619545ba8d691baa3b54730919b24ce18949878dbd1ae62f64845919b24ce375476a86251c1e36bc5ba8d691cc22fdc6b98ced22d6463c6fa8d950eea34847c68f5f1b0246ac8398ec30692451489f4bd9a10a3cac64f8709023631345ec8e8b2356344459e93351b0236846bd87770786447c71a8c22a6c3465c6f38f7e9ebf4d847af519b97ee22646b94f2ba10a1c24795513fa5822f2c89f4bf79baa3b548458dc516ea35a47308bf71d16448c761919b210a18948848d811c1e36bc8748d7316b23a4c9338c59222248d496091951c5d316662c827b190e43349108ce697ef422c8cd90850c4a383c6d78b751ad239846e28d73244e3ca47498bf7227d466e84586251c1e36bc6e28b751ad239846b984e72336310c89f8f29244f45149134b7599ca2dd45f4916b1d632a646d04be99b4242146728d731baa2fa41c98c0524ce4c3c9438eb100161d846fa92eb22963ddc8798dd31fbe311a8a5cce5210a375476a86251d62002c6fa92e922962b7c5d08b9f1abe354c3b08e0f1b5e423456b8f7f03363c546b98da1183e3ef49a3850b23d93c566e28f15258246748698ca50126026c78d535599fe4d525f4cd731b42307c6728be9198642bc672800b1bea35ea857d0c323620fac0cd91ed215e33fc3bb8d5d26822ebc8798f7c9ae73b3c6ea8d7324ce48445ab8ed51dbe18945b68e0f1b5e372c9208ecf16ae48446ea8ed50c4a383c6e58ce51dbe2ec45a58da097632ec46d08cfb1532482c70b806d000e3c84791884d1c262b6400587611bea30a2920d0850e1249047618e87228a067c8c292c096af375476f8dd516ae3b543124b5796ae2d2c6d04b579d9e48447078dcb211635a46ea8b571daa3982920cd7324ce1c2487f92411fed48466b9930d24cd385e70b8d95242233948a45211a11635a47308b5716963682920cd73250e499a6b9cdd51dbe3b3c6b990851cfa375492092111b96383c76a8624a42333949085241a11635a46ea92411d9e35cc8428e7d1baa4aac6d08b4b16ad4aae6e58e0f1daa1892920ced51cc1466e273919a9ae736848458d7319de49046b48dd517f633ec60b8cb11c2e4aac6e291e7255635cc6588db7182e33ec6778c1324821dd42cb8dc11b0e316c7b58cf31f1e32e492a8e4501ca01e496b51e7a3ce36ac692930f1daa3b7c9c78dd31d1e43dc56a8e60a55735cc62892aa9ae7422c76792411ad2375476a86251c1e36845a58d731cc247146c78dca9c8b3f3c7224d7399d22fa460992411a6a2fec6628cfb182e35cc72091ed198243dc6a98d6499833a3c9929255130a33026b2cf7f1d9e42146b28ce90336397c8618df50ec230a47b29085249a33a472f8da118124214920930d24cd3d966e58e0f1daa1892609cc131b4148d68749123233644da609cecf182637149208c17246a3dac16589370e7621248f68f6517a61ddc8dd8bd1191e338c8d48d911b952f468459241182e48d47b582cb23da212439d8f651ad237545e88cfb2482305c91a8f6b059647b45e985971e4634cc7908d2516fa34743408d2f182637146ea91391d163b0c8918ff7024a3f0c41b8ed1261d2f4676a8e60a46b375491a8e0f1daa189291ad08b1d9e4ccc2f78fc912d637049208cfb182e424491a8c13065e36548b58dc5160e35a46ea8daf1b962f4489b90e91daa3982999c32f1c2e4cca5e9d25517a633ca609cc132482)))) (q (q (ReplayFast.packedGroup 6 0x4e169c28e329eff30547bf8ecf0c4a383c8768dcb19ca2e5c5ca921b0eee37d47e8800b033639e260ecc1d19fe3732956d2ad1ae5452667287770ec245225b6cb6d0fb628c47834f7f982a3b3c3128e0f21da3dfc6d78dcb230a4c3c5748d6f2582312c8c28d73267e375c71d92cf194a434a956ca3125592ba65748c6f167e31dc6b98f9f1e362ccc868919f212a3d3a599d18525822ccc71d8fda9e37329478d4f7f972e2e546b98ecf0c4a383c60a90ed1b5e372c9158f7f230a19543b083b51aa637d47e892eb22322c240cd846d261e2e847c18b0f1d760ee49c58dd51a8d4e2e5ae938b234d2c3e5878d6f207a4b3a587cb0f161a3e52869d0d3259e4b04635923e9e9f3d3c85b88691f513c6e22d8f1a9ae735cc7768baa9ae735cc60a5041a082449290dd2eb17364c3a9b0cc2926c24baa614cc2924364b025d5cb4917563b3c3128b8d1c5e2e345d58d2d1ae642348d9937d1d762e545cb91670eee3f445848df511760f0c71a82791d9e18947078c151b5e3f248f49109259e4e5c6c04fc99d7637d43ba87771f9233b45d690171c6e205461c825720e62e2a717cdb91c1e372c7178c490df635049874c499d7643b46b98c151b724c3c9be8d41189220548f491f4971747f45c55017a61e356c80b51b3a2ce35740088b95172e1ddc7e8827923652e365d58ecf0c4a2e346b98bab1f72424475d8b95172e34b48b587771fa246fc767862520ae4bea5c6ce0f1b963e5c7928db91a5a2e347cb8f25198a36e46968de3183e4c3c6a08b9913324bac7ee8d5d1ed61cec7c78cff1f092e3675d8b8d19d64bac9878d951a820f3c1978efe971b43b46b98c15171a3a049604b99a1da35cc60a8b8d18524b02848cb95172e34b48b587771fa237d43ba8d951bc64c3c8488d1f16ba31cc1dc8b9915d23e52848cc151d9e189470790ed212236bc6148f25258239447ed90d315d24bfc7378ff69a83298c7464fb99d9e18947078dca97573b3c3128bab1f7235048938e0f1b9646fc5a591ca9f733b3c3128fb916923b3c3128b4522ca3b3c6b98625198e35cc6f1853708da3b3c3128e0f182a43b46e5865513324bac8bd87771bea365498788bb193a4b045b3934d18de2ba49758d951bea1dd41e1900d0eee33bc5fd8cfb183e2a647908f3122be349402b83371a2a2d745f692b306f64a9c6e78c391a86431c9aa8d2721894a9e953907ca69b3c949c1832f1f124d3405c8c39171641cc42f878918ad331e82b8eba968b35cc5a28de3182a43b49878c2925823f6c5b38cc714164b825a2d2fb1d753ee67078fb91b9546fe67691bf168a2d0c7928cfb153245ac6fa87751e463c84699884d1a4a3b6c5fa8177261d4496105912497573b3c3128bab1ae642347439167172a2e5c3bb8fd11bce195442d8f291bee3de475d8d251a2e34746f4930e9d0f2d248b38d5d002237d43ba83c31b5a2e545cb87771fa23f2413c865519da31dc8d98ebb15d630549be8e871c6645c48769383189247a45d68c39102a356c71b4e879d7633b47438b4d1d1a083c5f84bab9c1e372c7178d73182a43b46dc8bab1ae630546dc8bb50df63a3453c9043224a41046478eac97573aec987937d2286312474691e9102a47d2717ce2f1e5237dc975853717564b1c3bb8d95232647bc5f28cd925721b246e64bad99da3c9483e8cfb1e422eb43c28cf6a2e32db48b89329214e2cac5c58e6b1a7d3a1e68e8e86a11b3b3c3128e0f1b953ee66dc8fb91696472a7dccfb925d6365419783cf19d636e47cb8f25211a378c98791411d1a49ac77f508d9f2e3c946b98c150caa2e545cb8fb925d61ddc7e88de708da3de468b85371b2a37d445d899919d63b3c3128e0f1b5e42346dc8ebb183e4c3c68492c121a62ba488f83931d1a29e4821912516ea383288fcf971e4a307c6dc911f16ba2b8c9878f971e4a36e453c9043224a383494d8cff1b76488a571ce8d11324a9c9114eff982e3dac5dd86811dfd34269878ebb1a122b8c86892b721422d745c5906d11820dec79a92231d1a349461b4fb99d9e18947078daf211a35cc60a8b8d25823ee476786251c1e36bc8468d731bc630a27dcce811d752e6e9048b9b18912e3676786251c1e36bc8468e511fb6434c7378ae925fe449282bc53719de383c60a8dcb13324bac6fa88bb20ae4c3c2c78b9918e6201c8f48df7232e349419b8d81218a2e348d5505796ba054c82b52a784f64a9a64ed30f19de342457190d121422d7483681531e694bee5758c771d9e35cc97d8c1521da3a049608b671ca23f6c97f8c9d1cde282c7dc8fb725c2485c882909719193a065758e8118923274316923098532f2c57190a11891424667d8c1f22be42445ae8d15173231cc5748f949ae73b3c3128d731c1e449c6148dcb1af64222614cf7f245637d46148760a1db36f48764b679b7a2d9c86953779daa4dda850cdbd2142422a5cccdbd1732381c6e186251c1e36bc5e092cd22e6369496092bb25e235b29becdbd26f93b6e6ea8eda982b36f460a908a95af2b5c8ce510595ae44125aeced516b93aee6de8eba9d9f36f46e151439b7a450a6e5cdcb1d9d2e2e76a8b8aa61f36f49874d819b02422a8b7ced522dd405e8a08c389ae735cc6bd90169a3f33f468f4d7b9b7a178498750179ae634b480b8ecf1b7a35cc6968dc30c4a066c7078dcb19ca) (q (ReplayFast.packedGroup 5 0x305408d9040a1a330545838dcb25d637d445d8ceb0b1e2bac6d78cd721a22d7478092ef22a636f49ba4bb5976a36e2780cc15118a14fc7804f55960e3aec8ea8ecf0c4a383c6d78dcb1eaa33c47bf8c1525d636541978df51176330c3bb83c30caa4b544cc8cbb1d9e18947c58b7918363ccc39d9109182a2ed47b593831b7144268d592c51b013e2e6788f7f182a2514767862524463e2c88482f91e663604590855f070e1c2c1bd905c9eab44449608f7f25d63aec3bb930f21a23d545ae4d7f9afe30525bccf7f182a251465d8ecf0c4a2de464992c51b012de660a8b1b25962de27c5cc1524463a344278db4a3ab3b3c31291d51c1e36ba8eacb07182a3b3c31291d51f163f6c89b936325813e2e60a8b0717963e2a689cd13182b305469e930e982b30549878ecf0c4a383c6e58ecf0c4a383c6d78b4d16923f5c7bf925f1b724a1c6728d69183e2f6c6028c032412365472d937721de43225edcf7f24be2f6c8a48e5b26ee30748644c1f9efe497c6728ebb183e4b4c72687611efe33c45db90c32362157c8eb4c1f9efe33c460f8bb719ca330c5ed87771bea3f4c005855f21853f5e7eb876124552d265a491caa4132c1c9048aeb1d9e18948ea92e925d62b5c89b829b1aed4b4e7bf8db91a4e281c5ae84e107724b4a943c409250e4e1432d90ff065a382459c8ae096933dfc5a4840924be35a47469143228229e462b92231076396c5ed8e4d0ec248aa72dcdf51cb52d267bf8ce524be2d247cb8f2518663a346a09143228229e45db8c1f18ae488c73e883b1bea358c6038bda98af155c8ff8c569cfb36e472d9222960f2c1c7bf4cf199e23dfe7bf8e7d1ae53dfe5a48f7f193e3b3c3128e0f1b952ed601181ad2709327e64f8bb51ae647cc6f18c770236139c01193851fee3a349118f2524d62eec60b9379244a334c8b14c77993e216c32a8c77194e2ed45758279172e2e546b991f31a6a3b3c3128c4d23564d8468881351b024c3c5ef91411f52337c6cc8b4d16e61ddc1e193851fa238d46d690131d1a10347a88f4b1c4e405446790e2976b09e46b991f31d76195442d8bb526c2046c01193850df63a329b0cecf0c4a46ac6c08cdf1a99327e9878d73193e3b3c312936115d6163c69b8d73261e4d84876811b16d943b68f984e700464e147fb8e8d24463c949358bbb19d643b45cd4d37a356383c8768d811b5e2e6c69b81a319ae2d7465e92c5117637d497a53619ae647cc75d9361261e35cc6898ecf0c4a046c95691ab258236c47078d8121da465c6d78c28a6c34d842738023270a3a3444c9222a6c3344c76786252356383c6c090ed1b5e4d827bfcb491efd) (ReplayFast.packedGroup 3 0x3a346a18db924ce008c8705223a4464b2c6478d4c9eab4df489b4cf1960e33c47bf8c151eaa4c3c2c78aeb1bc6475465d8ecf0c4a383c6d78dcb19ae330c32a92eb19d61ddc6fa8d9511764344960911116f24bbc8c99153258a2d745338d25066e36049928c731db63e4464991ab1922386c69392f717ca41047d591e122053eae60a8c93065e3a347d58e0d0ffa37f2706ce0d19fe3e225bccc15128a37d43ba88bb1b2a1ddc987858f15d63b3c3128e0f1b5e335c5bc907d182a25146da82f90b820e345908ff7270632c468f8f25237a2d7283ed22320fa31346fa87750eee4e0c68f916e989b36e47298c4ca083))) (q (ReplayFast.packedGroup 2 0x2c1e7078dca9bc7378c5838f551d9e18947078daf226e3dfc13c865510b62ecc6478d4ca26f4df489b4c8f982a323c6768bb516353d566f18b071d9e18947078daf1eaa30547bf82790caa216c5d98945244630547bf8d1304f22ecc57f8ead158600446688c8f19da43e46ae8b1b05ee4de4820926b2116) (q (ReplayFast.packedGroup 1 0x3052678ccf11d9e18945838f7f19e24e6476786251c1e372a583cb071efe305413c86551d9e189442d8bb31bc63aec1a486fb1afe46ac6c08cdf1a99) (ReplayFast.packedGroup 0 0xc9b1b2233c264dccf11936)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000020100040180010000008000040480000000040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000020100040180010000008000040480000000040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
    exact eq.mpr (j17.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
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
    exact eq.mpr (j16.mpr trivial)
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
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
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
  exact peel_all [5,8,34,47,48,58,66,103,106,114,135,160,175,176,186,200,209,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b51,b53,b57,b67,b80,b87,b88,b93,b100,b104,b117,b121,b128]) rfl
