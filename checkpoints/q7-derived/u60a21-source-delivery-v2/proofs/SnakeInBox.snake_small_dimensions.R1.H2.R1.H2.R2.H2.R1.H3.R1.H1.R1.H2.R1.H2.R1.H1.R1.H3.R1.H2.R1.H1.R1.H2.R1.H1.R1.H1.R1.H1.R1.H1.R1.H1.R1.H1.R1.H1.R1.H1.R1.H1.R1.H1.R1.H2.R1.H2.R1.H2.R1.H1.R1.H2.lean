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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 58384753)) (leaf 4325759)) (.fork (leaf 703197093815532109814848192524) (leaf 4227441))) (.fork (.fork (.fork (leaf 4276485) (leaf 53332287234073)) (leaf 841863303177095435342177665044)) (.fork (leaf 56630687948871) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 121510330671253)) (leaf 4530727)) (.fork (leaf 58384725) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 931005867666333557036501762104)) (leaf 110510650499207)) (.fork (leaf 138003407855771) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4538765)) (leaf 98416693764227)) (.fork (leaf 4210971) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4243787) (leaf 125909316690019)) (leaf 31339772813337)) (.fork (leaf 53959077) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 30239724216359)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 96214716899371) (leaf 132506252353743))) (.fork (.fork (leaf 4571585) (leaf 472369652513)) (.fork (leaf 56531679) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 35736342749209)) (leaf 4587977)) (.fork (leaf 4243837) (leaf 4211015))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4260223)) (leaf 85218258313243)) (.fork (leaf 105015642808479) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 461630923525)) (leaf 4358525)) (.fork (leaf 57105189) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 53926305) (leaf 4243805)) (leaf 62128917192781)) (.fork (leaf 1059748007188411278803332268172) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 67626072694811)) (leaf 87420906365063)) (.fork (leaf 647) (leaf 133))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4292941)) (leaf 54680061)) (.fork (leaf 64327403610181) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 1049843277800703140339202981928)) (leaf 111610833232003)) (.fork (leaf 99509359501333) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4325717)) (.fork (leaf 139103053652125) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 50064736314)) (leaf 66528440279095)) (.fork (leaf 792339658304644129070137147440) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823216607263)) (leaf 4358453)) (.fork (leaf 4407711) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 767577834835439091427274276902)) (leaf 46843117578)) (.fork (leaf 50601672770) (leaf 70926084186217))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 106115288703129)) (leaf 119311441764553)) (.fork (leaf 136905372803273) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 53286355050)) (leaf 57088803)) (.fork (leaf 444985893593) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 70927023824991)) (leaf 4227357)) (.fork (leaf 4210975) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4563499)) (leaf 66526426882133)) (.fork (leaf 31339638497305) (leaf 51272843340))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 1109271653573446052925511303232)) (.fork (leaf 4210967) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 70926621089889)) (leaf 1247920940039705215139034103928)) (.fork (leaf 92918464454791) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4506097) (leaf 53332555702301)) (leaf 140204444672231)) (.fork (leaf 70927023611969) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 96211495673871)) (leaf 53330676293649)) (.fork (leaf 4325729) (leaf 4276531))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4407779)) (leaf 4555191)) (.fork (leaf 1228113899115955198964373258352) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 127008827564131)) (leaf 69827243532351)) (.fork (leaf 4440475) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 4407727) (leaf 132507057823917)) (leaf 4325655)) (.fork (leaf 4243835) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4243781)) (leaf 30238650343447)) (.fork (leaf 4358441) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 53332690051161) (leaf 452771472107)) (.fork (leaf 124801482793059) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 95110776004621)) (leaf 645)) (.fork (leaf 120407060602907) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 68726792429613)) (leaf 4571537)) (.fork (leaf 631) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4555237)) (leaf 4292939)) (.fork (leaf 95115071037453) (leaf 4227421))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 70926889590881)) (leaf 4391281)) (.fork (leaf 105015105871919) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4489645)) (leaf 965653078595662189055595044870)) (.fork (leaf 673482905652448238364382035976) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 54696447) (leaf 836910939368709853920291733522)) (leaf 470758843163)) (.fork (leaf 861672762837928402911926845516) (leaf 30239992635415)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 139104664461493)) (leaf 62128917192777)) (.fork (leaf 66527500738601) (leaf 4243757))) (.fork (.fork (leaf 4538769) (leaf 52228882915351)) (.fork (leaf 114912858284177) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4243717)) (leaf 46732801122309)) (.fork (leaf 453979579121) (leaf 53746059))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 140202699514015)) (leaf 671)) (.fork (leaf 100617059360903) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 53331750395921)) (leaf 454248047345)) (.fork (leaf 4407767) (leaf 58384765))) (.fork (.fork (.fork (leaf 4538779) (leaf 62129722695761)) (leaf 70927023808625)) (.fork (leaf 635) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 123709622460617)) (leaf 4555181)) (.fork (leaf 68725718556701) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 119311441666201)) (leaf 58384669)) (.fork (leaf 130) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 68727732084829)) (leaf 99513654485013)) (.fork (leaf 4342091) (leaf 4334095))) (.fork (.fork (leaf 4440533) (leaf 18144022437911)) (.fork (leaf 822053845287203943693542785036) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 40266702889)) (leaf 68725718556749)) (.fork (leaf 4276601) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4506029) (leaf 58039191)) (leaf 911196409186092209084383756336)) (.fork (leaf 18143888236565) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 822053844696854088489839919116)) (leaf 114912724066449)) (.fork (leaf 139103322218653) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4587999)) (leaf 56351433)) (.fork (leaf 665) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 66524279136309)) (leaf 56171187)) (.fork (leaf 4391295) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4325757) (leaf 4538845)) (leaf 463241732871)) (.fork (leaf 48856629288) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 64328745918563)) (leaf 136905372803301)) (.fork (leaf 69827109511271) (leaf 24740957921293))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4276563)) (.fork (leaf 4522421) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 56154801)) (leaf 4440531)) (.fork (leaf 822053845287203943693542834188) (leaf 4358465))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 464584073995)) (leaf 139105067180253)) (.fork (leaf 458543538941) (leaf 95115071168557)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 136904835915945)) (leaf 4358509)) (.fork (leaf 136905775308983) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 4571561) (leaf 841863304062557166928214392852)) (leaf 440690401997)) (.fork (leaf 123709622493385) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4325753)) (leaf 35737953542169)) (.fork (leaf 137997233119323) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 140200551833759)) (leaf 55433817)) (.fork (leaf 4506001) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 121510330736797)) (leaf 55056939)) (.fork (leaf 1158785629363652716749034520660) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 139103053717709)) (.fork (leaf 4407759) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 841863304062557166928214507588)) (leaf 54494462076)) (.fork (leaf 817101480593356629586108497930) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 86322064891931)) (leaf 61029942616163)) (.fork (leaf 95117218521101) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4342039)) (leaf 136904298930377)) (.fork (leaf 4276565) (leaf 57826173))) (.fork (.fork (.fork (leaf 54352341) (leaf 7129)) (leaf 35736342700049)) (.fork (leaf 121506572230797) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 62127843434573)) (leaf 40669405231)) (.fork (leaf 1010214688548219814063071363096) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4227393) (leaf 132506252353737)) (leaf 53582199)) (.fork (leaf 473577759523) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 69826975031351)) (leaf 114912858317001)) (.fork (leaf 693292364427837485998026178580) (leaf 58384657))) (.fork (.fork (leaf 55531042021381) (leaf 68725718491165)) (.fork (leaf 792339658304644129070137081888) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4440477)) (leaf 1015176725534081272640691126410)) (.fork (leaf 51407077454) (leaf 43085619283))) (.fork (.fork (.fork (leaf 455724622579) (leaf 643)) (leaf 136901614280857)) (.fork (leaf 132505178595533) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 140200686117047)) (leaf 131407277777123)) (.fork (leaf 131403384741935) (leaf 4522489))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4227381)) (leaf 476799378221)) (.fork (leaf 100615985488007) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 119311307448473)) (leaf 70926621139049)) (.fork (leaf 136905641205941) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4276569)) (leaf 132505178595473)) (.fork (leaf 4424105) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 72018481422339)) (leaf 56628003282983)) (.fork (leaf 4432411) (leaf 53188935))) (.fork (.fork (leaf 4489613) (leaf 4538835)) (.fork (leaf 35736342732817) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 85222151577731)) (leaf 57645927)) (.fork (leaf 732911281978543932467369525284) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53331750412305)) (leaf 91819355463811)) (.fork (leaf 4227417) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 92919001325703)) (leaf 4588001)) (.fork (leaf 1079557465668652625655670014100) (leaf 4456897))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 657)) (leaf 114912455598217)) (.fork (leaf 101716973658265) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 118209782145159)) (leaf 105015105675311)) (.fork (leaf 58203051) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4489723) (leaf 118207768879239)) (leaf 44535523156043)) (.fork (leaf 56908557) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 56875785)) (leaf 70927023743073)) (.fork (leaf 128106594902153) (leaf 4440469))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 48185458718)) (.fork (leaf 55401045) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 57730333745221)) (leaf 98)) (.fork (leaf 121510062301325) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 18144022454287)) (leaf 74225826193411)) (.fork (leaf 70926621089897) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4342041)) (leaf 851768033450251791294591041608)) (.fork (leaf 69823216672815) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 58384741) (leaf 95115071037483)) (leaf 1183547452611514839356069757022)) (.fork (leaf 4342105) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 4227369)) (leaf 62129454227497)) (.fork (leaf 99515801968661) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 56515293)) (leaf 4506085)) (.fork (leaf 55530505150469) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4440501)) (leaf 64328209031237)) (.fork (leaf 58384693) (leaf 119311039013061))) (.fork (.fork (leaf 31339772813353) (leaf 5021748)) (.fork (leaf 96217938911367) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 688339999733990172990103502854)) (leaf 29140078370853)) (.fork (leaf 4374801) (leaf 4342113))) (.fork (.fork (.fork (leaf 4227425) (leaf 106115557138605)) (leaf 4391261)) (.fork (leaf 121509793800269) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 42334217674757)) (leaf 45631544647683)) (.fork (leaf 70926889607261) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 476933612333) (leaf 136904835899561)) (leaf 1064700371882249584611865968782)) (.fork (leaf 70926889525345) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 61027123585067)) (leaf 911196408632676376074215096368)) (.fork (leaf 70927023349823) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 34637770743847)) (leaf 4358451)) (.fork (leaf 101716972740661) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 577)) (leaf 58383297)) (.fork (leaf 53332690018337) (leaf 4260119))) (.fork (.fork (leaf 40132468775) (leaf 132507191861423)) (.fork (leaf 72019286728707) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 66526963769429)) (leaf 132505178546321)) (.fork (leaf 623) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 69827109511223)) (leaf 1143928535577245169356555534414)) (.fork (leaf 96218744217647) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53332287348821)) (leaf 4210999)) (.fork (leaf 68727060930605) (leaf 4391245))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 47832447000599)) (leaf 44535120453701)) (.fork (leaf 68727329169461) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4211019)) (leaf 4440573)) (.fork (leaf 4530727) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 51129505521691)) (leaf 4309293)) (.fork (leaf 140204713140347) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 125908377215173)) (leaf 4571547)) (.fork (leaf 29138736029701) (leaf 57252663))) (.fork (.fork (leaf 66527500754985) (leaf 130307497681093)) (.fork (leaf 1010224360840251973481320841240) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 139103322218709)) (leaf 4497955)) (.fork (leaf 1252872095844639916863203786938) (leaf 4235779))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4211031)) (leaf 4210991)) (.fork (leaf 4538777) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4292973)) (leaf 4522491)) (.fork (leaf 53330676293663) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4407775) (leaf 53975463)) (leaf 113811198828687)) (.fork (leaf 4440461) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4243829)) (leaf 45501833335)) (.fork (leaf 891386950410734484999132217384) (leaf 56498907))) (.fork (.fork (.fork (leaf 4588005) (leaf 437468783299)) (leaf 792339655980340863884071403552)) (.fork (leaf 55073325) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1148880900271092483464258256976)) (leaf 101717107974313)) (.fork (leaf 57613155) (leaf 69825364353055))) (.fork (.fork (leaf 136905372803241) (leaf 58384727)) (.fork (leaf 615) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 35738356146207)) (leaf 124808194449539)) (.fork (leaf 851768033450251791294590943256) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4292893) (leaf 47380054034)) (leaf 455590388467)) (.fork (leaf 655) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 649)) (leaf 461765157637)) (.fork (leaf 4235779) (leaf 4342033))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4473257)) (leaf 827006209390692394298373619726)) (.fork (leaf 69826572574767) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440571)) (leaf 114912455172233)) (.fork (leaf 1247920940039705221736103870584) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4456857) (leaf 732911281978543932467369508872)) (leaf 41877512257)) (.fork (leaf 4325725) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 35736342732825)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4391271) (leaf 5014111))) (.fork (.fork (leaf 67626206978075) (leaf 18143888220177)) (.fork (leaf 58186665) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 26)) (leaf 4227353)) (.fork (leaf 69826438291535) (leaf 467805692693))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4473303)) (leaf 4596271)) (.fork (leaf 128108608643271) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4292989)) (leaf 53332555767885)) (.fork (leaf 44) (leaf 442032743119))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 127005338427527)) (leaf 435857973953)) (.fork (leaf 1223161534459014884902752075886) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 443375084243)) (leaf 53332690001951)) (.fork (leaf 4227437) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 54843921)) (leaf 123710025162911)) (.fork (leaf 4211023) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 131405666967751)) (leaf 445254361817)) (.fork (leaf 4211071) (leaf 4260217))) (.fork (.fork (leaf 49796268086) (leaf 4522419)) (.fork (leaf 4309265) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 911196409186092210183895384112)) (leaf 132507192058031)) (.fork (leaf 4276503) (leaf 55777923))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 693292363247137775041065943048)) (leaf 56138415)) (.fork (leaf 35738356228129) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 673482905652448238364382052364)) (leaf 51944013910)) (.fork (leaf 4374789) (leaf 64327672045637))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 585)) (leaf 96218610196615)) (.fork (leaf 52883652708) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4374835)) (leaf 443509318355)) (.fork (leaf 55528894341157) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4489631)) (leaf 732911280207620468745741565960)) (.fork (leaf 4497955) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 58384737)) (leaf 53942691)) (.fork (leaf 136904298930329) (leaf 84122371432583))) (.fork (.fork (leaf 44964896879) (leaf 742796666782183246296282071052)) (.fork (leaf 4571527) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4588003)) (leaf 827006209981051255601953816590)) (.fork (leaf 54663675) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4571533) (leaf 443777786579)) (leaf 123709890928845)) (.fork (leaf 4506031) (leaf 4260153)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1178586625400023222798062420060)) (leaf 4260161)) (.fork (leaf 99516339658901) (leaf 466194883345))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 871577492225609516479219892256)) (leaf 4243739)) (.fork (leaf 458812007165) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 807196750615330164414538596358)) (leaf 4309253)) (.fork (leaf 100617059377319) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 58384681) (leaf 135805726941411)) (leaf 69826438291503)) (.fork (leaf 59928820162629) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 4522395)) (leaf 96214716899343)) (.fork (leaf 122609976598687) (leaf 4440549))) (.fork (.fork (leaf 57056031) (leaf 57731139264581)) (.fork (leaf 4309317) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 114912455614661)) (leaf 58384717)) (.fork (leaf 53330676293661) (leaf 56711925))) (.fork (.fork (.fork (leaf 470893077275) (leaf 99509896421429)) (leaf 473980461859)) (.fork (leaf 85214097530891) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 70927023808609)) (leaf 822024830477183337389646970892)) (.fork (leaf 45636067449) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4456849)) (leaf 43488321625)) (.fork (leaf 4538783) (leaf 121509793800333))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4538849)) (leaf 693292364427837485998026178568)) (.fork (leaf 464852542219) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 87421711769627)) (leaf 4211047)) (.fork (leaf 4555201) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117110136348821)) (leaf 1109271653573455062324326301760)) (.fork (leaf 123709085556881) (leaf 120406925860891))) (.fork (.fork (leaf 42682916941) (leaf 69825498701855)) (.fork (leaf 5014110) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4358523)) (leaf 53778831)) (.fork (leaf 56548065) (leaf 460288582399))) (.fork (.fork (.fork (leaf 460020114175) (leaf 1010224360840251973481320742936)) (leaf 452368769771)) (.fork (leaf 437334549187) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 454113813233)) (leaf 120407194820635)) (.fork (leaf 4522451) (leaf 39192829977))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 85218258296859)) (leaf 57269049)) (.fork (leaf 4432411) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1257824460501553204927940493436)) (leaf 35736342749201)) (.fork (leaf 106115691372719) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4260137) (leaf 58384705)) (leaf 67626341195803)) (.fork (leaf 583) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 861672762837914890463374573596)) (leaf 4407799)) (.fork (leaf 53823291506) (leaf 4227453))) (.fork (.fork (leaf 134702591025205) (leaf 114912858317003)) (.fork (leaf 4227449) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(monoC true 21 8 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 131403384938543)) (leaf 54876693)) (.fork (leaf 42334217707533) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 42817151055) (leaf 53762445)) (leaf 4505997)) (.fork (leaf 58399683) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 58219437)) (leaf 629)) (.fork (leaf 128107132035271) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 56924943)) (leaf 4325657)) (.fork (leaf 35737953558581) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 61029808201775)) (leaf 846815667870933741150711365654)) (.fork (leaf 575) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 89619258433539)) (leaf 4407803)) (.fork (leaf 4555177) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 48934106112023)) (leaf 4596271)) (.fork (leaf 464449839883) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 69827243728991) (leaf 125907840344261)) (.fork (leaf 68726792233005) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 4374837)) (leaf 99509627953173)) (.fork (leaf 58384665) (leaf 4522493))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4268551)) (leaf 4227333)) (.fork (leaf 69826572574823) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4292891)) (leaf 58384685)) (.fork (leaf 4456839) (leaf 4424081))) (.fork (.fork (.fork (leaf 43756789853) (leaf 980510172086854270676569718796)) (leaf 5218911)) (.fork (leaf 35738356211759) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 438945358537)) (leaf 4260193)) (.fork (leaf 4276505) (leaf 4571545))) (.fork (.fork (.fork (leaf 51809779796) (leaf 110512261243017)) (leaf 125909315919971)) (.fork (leaf 46734143692805) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 55040553)) (leaf 55958169)) (.fork (leaf 4588017) (leaf 4555189))) (.fork (.fork (leaf 70926889525313) (leaf 1247920940039705221737177612408)) (.fork (leaf 69825364418591) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 45099130993)) (leaf 70926889607285)) (.fork (leaf 105014032031895) (leaf 4374825))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 29139004465157)) (leaf 34637770743823)) (.fork (leaf 136901614297269) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4571575)) (leaf 4473241)) (.fork (leaf 58022805) (leaf 463107498759))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4555257)) (leaf 69826975162423)) (.fork (leaf 1129071441495703231432567619656) (leaf 128107668971721))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 58384671)) (leaf 140202833862815)) (.fork (leaf 4243795) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4309357) (leaf 54499815)) (leaf 24740957888517)) (.fork (leaf 101716973494325) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 4505991)) (leaf 4456953)) (.fork (leaf 70927023825015) (leaf 56335047))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 53002939)) (.fork (leaf 99517413531813) (leaf 51133264076869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 139105067032699)) (leaf 70925010313305)) (.fork (leaf 130307497500845) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 128107668906183)) (leaf 4555235)) (.fork (leaf 135801968418967) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 114912724066501)) (leaf 4325661)) (.fork (leaf 140204578660475) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 53332287348761)) (leaf 121510062301261)) (.fork (leaf 37934560485379) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 57990033)) (leaf 139103322218701)) (.fork (leaf 461496689413) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4563499) (leaf 137997098901595)) (leaf 4456945)) (.fork (leaf 99517816021045) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 827006209981051255601953849414)) (leaf 931005867666333555936184696888)) (.fork (leaf 127007083520135) (leaf 95119232573485))) (.fork (.fork (leaf 4506083) (leaf 38655893521)) (.fork (leaf 54532587) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 57072417)) (leaf 464718308107)) (.fork (leaf 4473317) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 66524279119897)) (leaf 871577492225609516479488393296)) (.fork (leaf 931005867408065628105368862776) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 445120127705)) (leaf 87421443301511)) (.fork (leaf 66526426865689) (leaf 4456873))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 138003542139035)) (leaf 96218744414255)) (.fork (leaf 455456154355) (leaf 4358503))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4243741)) (leaf 58006419)) (.fork (leaf 57662313) (leaf 54483429))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 99517815234611)) (leaf 4301323)) (.fork (leaf 58384761) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4342101)) (leaf 134705544077493)) (.fork (leaf 4374813) (leaf 53328528777233))) (.fork (.fork (leaf 96210421899303) (leaf 68727732084845)) (.fork (leaf 4309361) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53332690001999)) (leaf 4407731)) (.fork (leaf 123709085573265) (leaf 475322802985))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 140204310323383)) (leaf 18144022437905)) (.fork (leaf 76425118900227) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53328528744465)) (leaf 4276521)) (.fork (leaf 53332689936415) (leaf 4243813))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 33538661785629)) (leaf 4243821)) (.fork (leaf 871577492225609516479488393248) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 55630449)) (leaf 70926620958785)) (.fork (leaf 96214716899367) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 633)) (leaf 139104127393965)) (.fork (leaf 4424129) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1109271653573455062323789299776)) (leaf 85214231765019)) (.fork (leaf 123709890896077) (leaf 55417431))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 55024167)) (.fork (leaf 24740152582149) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 136904835670185)) (leaf 95111849811981)) (.fork (leaf 4358513) (leaf 47245819920))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4506057)) (leaf 4440493)) (.fork (leaf 132506789388457) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 48933166964805)) (leaf 4342043)) (.fork (leaf 443643552467) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 122) (leaf 140204577906811)) (leaf 85221614641283)) (.fork (leaf 4243763) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 123709085556937)) (leaf 639)) (.fork (leaf 48051224604) (leaf 55990941))) (.fork (.fork (.fork (leaf 4325659) (leaf 4260113)) (leaf 4522389)) (.fork (leaf 4473315) (leaf 122610110881991)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 5021876)) (leaf 42336097181701)) (.fork (leaf 4588027) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 53565813) (leaf 65424633258007)) (.fork (leaf 54303183) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 65427989127267)) (leaf 4506061)) (.fork (leaf 1104319288916514748262704726078) (leaf 681))) (.fork (.fork (.fork (leaf 673) (leaf 4366867)) (leaf 599)) (.fork (leaf 68727597867061) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 625)) (leaf 4407743)) (.fork (leaf 117111747322053) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 458677773053)) (leaf 851768033450220264447797690392)) (.fork (leaf 48933703852101) (leaf 4309323))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4522453)) (leaf 4522397)) (.fork (leaf 113811198697607) (leaf 4243789))) (.fork (.fork (.fork (leaf 4358521) (leaf 1158785629363652716749034913876)) (leaf 136903762026697)) (.fork (leaf 83022322917507) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 99509359386645)) (leaf 105015105904687)) (.fork (leaf 641) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 138003407790235) (leaf 4489627)) (.fork (leaf 940910596906454227163330347068) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1163730740281207899548793618518)) (leaf 48934106603603)) (.fork (leaf 1178595087991454503741959667804) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4276597) (leaf 57629541)) (leaf 53331750412365)) (.fork (leaf 140204578824383) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 140204578889967)) (leaf 110512261111943)) (.fork (leaf 56187573) (leaf 470624609051))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4489665)) (leaf 55827081)) (.fork (leaf 4342093) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 14844950634499)) (leaf 4587989)) (.fork (leaf 140203907735727) (leaf 478410187567))) (.fork (.fork (.fork (leaf 57285435) (leaf 62129856897071)) (leaf 4268551)) (.fork (leaf 4587985) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 65427854876743)) (leaf 56892171)) (.fork (leaf 4325697) (leaf 4587991))) (.fork (.fork (leaf 118208171532423) (leaf 117110136316053)) (.fork (leaf 139100905971885) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 109411541508227)) (leaf 52229017165851)) (.fork (leaf 4292909) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4538837) (leaf 4555261)) (leaf 70926889394241)) (.fork (leaf 53331750035473) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4424089)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4571549) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 473711993635)) (leaf 54335955)) (.fork (leaf 473846227747) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4489713)) (leaf 69823350956063)) (.fork (leaf 4522423) (leaf 4227345))) (.fork (.fork (.fork (leaf 55450203) (leaf 66528305913909)) (leaf 4522465)) (.fork (leaf 935920755438411884356153589818) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1247920940039705221737177874552)) (leaf 653)) (.fork (leaf 53332555767837) (leaf 41743278143))) (.fork (.fork (leaf 136901614280873) (leaf 172)) (.fork (leaf 767577834835439090877182820374) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 123710025179345)) (leaf 57731273482279)) (.fork (leaf 4227457) (leaf 58384695))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4374849)) (leaf 1084509830362490931463398277174)) (.fork (leaf 112711552868493) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4374841)) (leaf 140200686117039)) (.fork (leaf 4489725) (leaf 732911281978507899821858521096))) (.fork (.fork (.fork (leaf 4292987) (leaf 58384767)) (leaf 136905641074869)) (.fork (leaf 132507057627309) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4358445)) (leaf 439079592649)) (.fork (leaf 1049843277800734667185862017064) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 56367819) (leaf 123709085573321)) (leaf 767577834835439091427274276886)) (.fork (leaf 4276533) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4260209)) (leaf 250)) (.fork (leaf 52212482138) (leaf 54319569))) (.fork (.fork (leaf 123709622493337) (leaf 121510062301381)) (.fork (leaf 4301323) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x95415d839f082a15244284bf588ce16942024bf3930a19ba57ccaf903192bee57d80a297e31f845884b0f81762c3a586c85b16192fbe30782b297db1d9422e4beb821e20ea5f4c52903c52f9e1cc803097cb265433e4be3867a1f725f0c4df03352f7e45e85b297bb09843884bdb881202da5ecc9250c492f5e167878697ab11dc0954bd38752010a5e8c9570c952f3e18487ac979b12ac0b14bcb911e15f25e4c22d0dbd2f1e1ee8082978b03bc40c4bc38a1e07325e0c9a30d152efe1a587e2977b23342e34bbb84d61c925dcc4e716052ede0d28b02976b23245814bb38b7e2c0a5d8c26516052ebe38e8b02975b2c0c1f785de97572c0c04d85de956b2ad45814ba98a4a2c0a5d3c1df16052e961ca8b02974700b45814ba193222c0a5cfc67916052e7619d8b0297371f6c5814b9989ba2c0a5cbc19716052e5614a8b0297272c0c3a28b0497232c0c0e58b04971f2c0c1bd8b04971b2c0c0098b0497172c0c3438b0497132c0c1a38b04970f2c0c38185de970b2c0c1fd85de9707198403f4b8191e62c0a5bfc5ef16052df61498b0296f719844cd4b79875a2c125bbc04716092dd64af8b0496e719345824b71861e2c125b7cb0500660a0a50fca1f16092db6582867f05052dae4938b0496d3189c5824b6785a22c125b2c78916092d8e23c8b0496c304b45824b5f90b22c125aec54116092d6e0fa8b0496b30eac5824b5796061a345824b5596060d345824b538fca2c125a8cb0509d22c0a5a7cb05034e2c0a5a6cb05119e2c0a5a5cb050e4e2c0a5a4cb0308362c125a3cb05018a2c0a5a2cb0512662c0a5a1cb050c5a2c0a5a0cb0505c22c0a59fcb0512ce2c0a59ecb0504c60a0a59dcb050e2e0a0a504ca0916092ce6582827516052cde2148b04966b03345824b3392762c12598c63516092cbe1768b04965b1e4c5824b2b8cc20752594c9250c4a036a593c62309b6148c123886502b52c963c0829096470044590c36309752bf657e853305952c763ad8b05143e2c1a58fc8510c6613bc58d8549082a2c7c57e8ac516260bfc21382cb06aa14cc133813302de2c7258fc2bb073e0b2a58ec60316292c6e562858b162d2c662c58ac7162f1d4c58aca2907452c4e57c898514a6294412a818d0cde2bfa588c629161f07dc586c9c5138629c45398491127a17ec18586e496170aec1cf8414961317544f08276960f08cc02e4b0391ee2c0a582c5f516071bf41f94b01880a293c3854aff880a2b9c3854afd92322bee4558af9930a0caa57bc32f09fd2bd63e884fe95e7063c27f4af1915e13fa577c53909fd2bb610e84fe95d713fc14381b695d313fc40381b695cf13fc1b681b695cb155c2ef4ae3840e177a570c6b90bbd2b7e1df85de95bb014c2ef4adb92e2177a56cc0410e692b5e4a9873495ab191c39a4ad386061cd2568c7a90e692b3e2528734959b17b439a4acb81d21cd2564c6990e692b1e39a80d108692b1639a894108692b0e39a879708692b0627f81cf01bd2afe27f838101bd2af627f801701bd2aee27f89a701bd2ae639a873d06d12ade39a843d06d12ad648685de95670e842ef4ab18bbe00e41414aaf8bbe1e841414aad8bbe1b1c1414aab8bbe01ac1414aa986d2028439a4aa78476037a552c38501bd2a8e00e80de9543109406f4a9f81be122c4014a9d81be08244014a9b81be01544014a9981be25cc4014a9781be1d041b44a9581be11041b44a9381be20541b44a918d02177a547c33f0bbd2a363ef85de95170da427080de95130da40cf80de950f0da42db80de950b03cc1b44a83903e0da2540c51506d129fe00c836894fb1a3c1b44a7b869e0da253cc3690276000253bc36900a2000253ac36912d60002539c3690caa0002538c369062e0002537c471036d29b60f581b694d700ec0db4a6992a206da533c2fb036d299603981b694c723a40db4a618bce06da52fc28d036d297639d81b694b710ec0db4a59836e26dc27f4a57836e1a8427f4a5586be06da529c1b704f213fa528c1b7128e13fa527c1b70f3e13fa526c3eb0505292e04a8282949324241414a478c0e0a0a522c2ad0505290e3af8282948301e421a4a3f91de10d251ec43f086928ee07284349473203c21a4a378a0a10d251ac4f5086928ce0d684349463236421a4a2f8ba610d2516c43510e21cd2515c4350ab61cd2514c43507e21cd2513c1b7026a200a512c1b710c2200a511c1b70a96200a510c1b703fa200a50fc99705052876141806f0bbd286e2f1828294330a0c14485de942f0a0c39c85de942b0a0c21b85de94270a0c07085de94230a0c40485de941f0a0c4da85de941b0a0c34f85de94170a0c06b85de941310341414a078b92200a502c41f1005280e0638802940324d440149ff8c62200a4fec6b3100527ee4b6880293f3195c40149f78632200a4fac8030de6037a4f9c8030126037a4f8c803120a037a4f7c605100527b6401810701bd27ae401852101bd27a6401802501bd279e401898b01bd2796401833301bd278e40187d501bd278640184d701bd277e401848d0001277640181430001276e401886f0001276614183050bbd275e0b0828293ab223414149d38af60a0a4e8c22b0505273e36c8282939b0f5c14149cb870e00024e4c0210001271e000853506d1271600083cd06d1270e000806906d1270600088e506d1) (q (ReplayFast.packedGroup 6 0x28244608b5b0ac534f65f7827c9a772dd415384c69a732f2c2e84d3797aa14b25f9c7690b4630165e28b85177a30143fb4c838be20d72689ca5314a2344a68fcbc711212c3e587827697e32f041224b0996da04441084c2997de131c51c866a983f29dc148853d0dae2f0453a81af183e30a444a8358962329d40d78a9f153a118c5888bf116112c661de844c9a2b2db43e983bd0ea20844673cce707cd2b1e53c8291158e04945288a530e1a345458c8d1f0e162fcc6414d159a2a19da621c0eb188534d65f78b5116922602699c9f1040134c637c8b8f121534be5b08c729a5b25742c14d2b830e291c11c4d2992361b2450d49f990ea125c15e83ff04821e54108805d140627e44f74d278ace125a692c4970ace1e52691cbc70afd348650d814b0ade1b2268fcceb163134763c889749a371bec41c4d199412085257dcafb0595345e2398b490c3d34065e28d009637162c22883550196082c0bf82af005616bc42b87810e1a0a4433b8b1b1a2b116427785990c660f02689cbf7162f33ac5fc4b159002054c59e8475042a095c2264ac794f22b1c58a829106aa0494386867708b216641e08633084e13bc17f8ab9162d344637483c295ff14f41144b1388ce28845128a5114a62c4c57f8617050202b45ba81ba98ab31542cf4c3d978a282461e4d0f978a28240f68b6904293436522838d01ed342e55a8bcb0fe52fee5898bfb0595342655a8bcb11ad2c060318b4b0f892be65758ae904aa2be45f98b009a0f2ef4093874f0f7d313e0758c4e9a0b31144084d0389020de2602cc050ffd34063d88c1699ff016c3f6858c960f287c5e58b6508ae2c1a67ec4311722237a67ccbcb16da33e267dc77b0bd2048267cc82116c6157267bc88b0e7d33d612a861699e706543e588e099e32ad42e84cef85ca26c45644ced830a244a633cbcb156a1fca58fc3630ff92c9617f8c6f041605fc157802b0b5e215c592870d163e319a675cae71617101458582ca99d30f0c673c6e905dd30e661c87fc99cb0e2c1884ce3830632f2670cc370015337e2318bf10ba933761228cdb964226ba66cc183197a26bc20e89bd0b46305a66bc56705092ae6428854915721052639c42b18e60d6266ac70d0249334e1c580b295732bac55c4cd196fe21943044ab99572293c38582cb17e6333e1cf825505753336523896f188d332e5bc89b89993119c1fe85a50f9a2c02663cbd3040933163c5890a99871bec0854cc1857a002452a4cbf904e13ba65ecab517961fca65dcc9f082a15244284b15958e312458a4cb997b626e265bc99f017d32d627581c0996712a439f4ca797d619146534c6b98d60a42658cbed0e0132be2cc8761044931e663c8850995b20443a184f8995702b42028af90c2d32a636d8b94994f16a44114ca5963213ba651c4670e1632863e683fc993f133412a82bb073e0b2a649c4511926162a622c50b1889310e0d88c4298db31b400f4afd95fa17025ffc25117fd31be6378272989331243014aff899a2bfa647cc8f108d3276497899f0595307e60f86d70a7a29dc1484c9b800612043524c99852214f436b4c978f7a32562408002992302bc3ec88390df625d43c888d503a6023c5748c91080a0b2c42886ed0b4a012c41382dd0fde0d1401f876f090a02b2649c2cb10a20e7c63c4c9195d2101416588510b4a1abc233899f125d31ae1e08c6a991f1c2c3e68704991b051c1b54a9797b22a5a60fcc1f17fd322e222859b03e532262338aff87fa16943e68afe990f2f4c35b4c8586c6240a5bdca8716f52fde5fb82ca99072fdc1654c818e3e1dfa63fc2b70d052ae655c82ca984312f422c4c2997fe30a45868c210e5531f6136893698f71abc3764c79882a152260ecc1d11b531de5d6884a9843305c6108358982f2e1460b4a6d84062f545368a3f118d31d61c582a898e7052402f88a6960b2f1c5824c7197ba046a581c93912e92c161ef86e1160a04dc5814c6f935631b61508c4982de312457e826698bf02bc3ec8c5f107131ae2cc812508b231a633b870c98af315c2cf4c678cee31961e08c638b321162630cb170fde00fa57dc39f15f602b262fc8a102b60a3c62d4c5d89d6196a62dc94f1726190262cc72d0f31315e02f881102921d0c27c842a98ab10ac0a4805e98a70e2c0b84ab995d21014585c85115f22c2c2a44c1f983e094254bca9715722afc0de4c5181fe2352627c8db189b1bfc06a856112f5312e3a984ee989304cc4284c4797d61132622c5d71887250c109866707ee2ffa620c4eb037130fe59d8bc516c230f64be8a3d0ac530ee5e284e516c2158a61cc36310bd30de2408130986b2e140d94c33849630c640881c30e861fe2617ca57079d30b627e8a7d04fd30ae0c08a01049130a649584e308c6309e37f881112f603ac2b088db01a9309653884909847151438a82769843094460fc97b0ac2035446d8c1d81d62042602cc051379306e5ed828f10ca2dfc0ab4c1986e6051c4394c17974a1ffa60acb6d053a1d6c1e24c0f9796303a609c5a30ffd30461b189bc981f060c3f94c0d87160fe2605c8d106e530262758508980f1dcc0f44c0586c60042601c9bd06c626ba600c92b0a892c4658784e308c629d40d74bff97fe210c0d08b1097ff29d40d74b178b162c5a5fec40505962be45fdc2bb073d2fe65f9870a97ef) (ReplayFast.packedGroup 6 0x33b40d74ecd835e0adc1a04ecb835e118c2714c4584ee1cac2dc847e961b09dc3958715161932de1658cb70efd333e66782ca99ab0b2c1a282dc98930e8c01f87530fdd35461d182ff18923542592c3a3007e31243494c4b98960e8a628cc510745353617f84a31a9a24e402b4c6d85fe00fc636842699270bfc2288d5096072c0c17f4d4f9a9e0bac17f4d4b9a96091c0ad4c2182b6324c6104af995f2182c1124cc3844a330c5924d4985221b446a4839319a92bfe148873f15fe3112634c29118d20492764c0350ba93b1e20280ad0b4a1dba647cc8f08093286056870b19421dba67accf5015931be637855909453b1635d84a29d871b444c780ae9a0b341419c86d095fb21443bf8afd0a9131ee63d88509d832144025808e9d7f00fc22886929a8f00fc41387ee9967351c6594a1b8dd215b450d4b2b8dd2114c5954ebd8dd21e3a75dc6e907a53ae637483e69d6f1ba40244eb58dd21e6a5a9c56706fe2d4a759c56702022caa758c56704313abe2b380269d5b159c4b24eab8ace1762754c56700f53a9e2b3825a9d4b159c1114aed828e1e8c5764ac9828e141c5644ca9828e32a2559c14708d22aca751c14713753a860a385b09d3f12040e38ac89d3b120408c8ab29b53120447d8da89d37120407d4e9989021fa274bc48106253a56240840e9d270d8c1bb8ac89d23033c45f8dd09d1f033c40d8b5293df033c3dc89ee9a67033c1738d329d1b033c1518b2a9d17033c49f4e89819e18ea743c0cf04192956487880b14a9369648787a71b493a16487851116a53a0e487887f143530be48784a1185d3a0648782369cff243c0a74e7d921e18e273dc90f05e12a8628184ed154139e628183e31b5139de28188ba9ceb0e2c2b58aec9b8f0e2c1888dc69ce70e2c3a68da89ce30e2c2654e6f87160672736c38b091d35d630e82c31ae939ae30e85731b4935e630e83511af139a630e824113dd399e30e891c9ccb18741a14e638c3a21b2730c61d0c41397e30e83d09cbb18743984e5b8c3a12b272cc61d0a39395e2b7837114a939562b7801516a5394e2b7859313dd39462b78221185d393e2b788671a6539362b788291655392e2b789a09c9315bc39b4e478ade09ea722c56f0c9d390e2b781409c8315bc4784e3f8e56102c23f4c258e5624ac5864d2d927a18dc6968c249c7b1dcc43e8aec9c771dcc0078ac8972b1dcc47a8b949c731dcc29b8ab29c6f1dcc1388aa09c6b1dcc3d74e338ee610e2718c2591ae938be4908d749c5b10046ba4e2b937e35d2714c7a5185d389e4418c2e9c4b05646174e238d9630ba710c6a9185d387e0718a549c3b06fc52a4e1b85fa369270cc9a516a5385e17a8b529c2b087c50d4e138936286a708c87b1af1383e09e8d329c1b121c6994e0b8f1a34ca704c5511a65381e2b48d329c0b226c4f74e0382ee27ba700c4b713dd37fe3aa8b2a9bfb146c5954dfb80ce2caa6fcc15515d937de17b8aec9beb12745764df390262b226f8c3d9172937be4248ab29bdb0ecc6e34deb92c6371a6f4c1a91541379e2e78aa09bcb234c5504de3810e36a26f0c29b1b51377e0e988d497b71f640574bff92f62ffa66ecbf917ed32466488d42998b2f046624ce397822e4c5c88cdd19c533ee5e08cfa9a772fbc69d4c2b977a30aa686cbeb1a1933465e08cd099972f6c6654bdd97ba11aa6eecbdd0ee1376e5ed80049bb32fac1d84dd79782248a6eacbbd0fed374e5eb88dc9ba32d5405c4dcf97be12d26e6cbdf0b1d372e5ef823c9b932f7c0b94dc793e61eda6e2cbbd0f7d2f1e5e3853e9b872f043bd4dc197de131a6dfcbdb093d36f65d581d09b772f6c0ab4db997b60be26dbcbe50cc936d65e083ec9b672f0404b4db197ba20ba6d7cbdd03b136b65e883ba9b572f043044da9938e11226d3cbef1301369651686ce95532aa40604da3978e05926d0cbe704b9367e5f785da9b3b2fbc06e4d9b97ca264a6cccbc10241365e5e082c49b2b2f940f04d9397ca149a6c8cbe5072d363e5ed81ba9b1b2fbc1934d8b97aa104a6c4cbeb01ed361e5f585189b0b2f9433d4d8397ca00ba6c0cbbd049135fe5f587509afb28ac3fa4d7b977a228a6bcc9f30fcd35de5de81809aeb29643bc4d7397aa16f26b8cbd5118d35be5ea871a9adb2e1c03e4d5d96da35726b5cabb17c2224a672c9f3094e2e841fa818319c61edc67283569a732ad469c4b0997962c22699ca1f1a652c4e5ed8b129a332f1468c4cbd974232f2678cbcb19e1329e18d8ca6982f2f1460b4b1d97962c7262dcbdb18b533f65f78cfc9ad32f046984b8395262e0a595cb3b165530be5b78c2e96032fbc5804d179782345a6b3cbdb100a2d442804d6597d6208a607cab5181d343e2728d0e9ac72e846714d61956a2e8469c4d5f82b6228441c4d5d97960174126855c9ab72f1c3c24d43989e1b5c29e8d4298272e145e28231182535664d78d5786c61c3a6aac83d19f1354e25188390d761bea612c5fb13863092676c72d0f320f1c6764d49855e2be60bf8c93841631be63780cb06aa324c15d8af908a235242c54c45988a20426a8c355084d313e4088c4f1621353e32e8d4d8132352e2918b2589b634163118d459a8a0f546824b1b82be351e6a38b1b1a262c926a4cd1305fd351e55c8b1a9a8b0e9c53b82909a8729dc1484d41978e0ad44484d3f978a))) (q (q (ReplayFast.packedGroup 6 0x3bfc6018fd29ab335645e3500b83ba3f4a804c7d3200f076c7f450059b662e4c6ce500389aa0e344188f4ca0031ad46c44fff948e311a7fdc5c51ff53ff620c8b791c413fee59689d71c0d3fe65758ae9199e3fcc5fe4ff798fe27847c54ff5995633d47f9ca4f17f13fc64ce8c451c7e27847644fef93ae24c47034fed907a3c227f5c51f06623fa65fc8bf49fcf054c6938fe30f2a3c2a7f2ca470d6a311a7f1c4cd0a3e0cc46444fe189f636727efc00d1ee93f767668cad18a93f6e14b86b51b153f660938d7a95532cfc5544f679e4e26cc6ea4ac5958a3d9a7ebca2918953f566eb8ea70f293f4e1298b7a9fa32b8c03b8ed49f9f33ac2c54fcd9a26162a7e5cba716f53f263628e130eea35da7e3c6131ba93f1625f8efe9f87279c4f58c7f161d3f061cd8f029f7f32cc6564fbd953e39d27ddca751d96337c6128a9911fa2c3a7dcc633145235446258ab90b152c5e3e981db162d3ede11888951c7e34b2771ccb91bb63b8c21783151cba2f62771ccb91bb610bc6e54fb598fe2c3a593cecb19be2a645874d45964e35127d8c649031622545d28fad06423ec27d9cc9915fe271453a8fb3183a31327d9c9cd19323b2c7d98ecb139a32647da8ecb1eb2273459d8b6d13c20f945998cdf1dc61af44bb8e7d1c9e3c24088811d1d06299452a4ee387ea2ccc1f285a3178a273459d8b6d1b8a360445884d30e0e1dd4784814505de124c3ca8e8b1656286c7258e4f1d4e28cc5328ee30cda26a478687fb0d463e5c6128ba5112a307c2538f9506ca2f3c6698fb71e6633042dd8e1a9f6f39545ac8c4306422f1c5f68e1a9f6b2c3c54c8cdf089620f40938f0905de34446e24fb39f662734225883d024e3c247ce82ee9f67337c54c8b0f07ca30745ff8b611e160bbc75a8fa09f63305c5c483651f5f334c6ad4fad8b462e9444a8ef3192e2fc27adcecd1eb53e8e7538d9916a60d847d14fab96c23c127d4cf93182d3e9e64e8c7a9f4b048c6614fa3871e3c427d0cd111f3f3c143838dc49f3b34446e24f9b96f23dba7ccc5f31b213e5e5b18d989f2b307c2538f939ce60d927c8cdc50e0e3e3e5b08f049f1b2a447934f8b9d9a308a7c4ca471c253e1e6318bdb1d863e147ba8d5e9f0b318c5ed8ec3001a357a7c1cec918453dee7668f7a9f032e9c6164f7f99be3b2c4f08b0e9ef72c347bd8c249efb2e9c6094f7b93c231fa6a7cd1d1a9e346c5ed8d429ef325bc3228d7e9eef252c526862b096238845a58f0a985f17146174f7593aa2cdc6fd4f738e46275c1f44cc9899a33227b8ca2916493dbe6ed8ccb085e2f627b6cc1d18993d9e63d8f669ed7252c2668e8b17ea33d40118b711c513da65148c4a9ecf28a46284db18efa36c27b2cc7b1ec73cdc64e4f6194ea3b344f589e71eb53d7e71f8c4515323b227aeca2714423cfc7614d959442288c6ca86ab1b253d6e6128b0d153231fa7acc9eb1eb2279c54c8b0f14ea3b2a7acca7519bd3d5e53b8c989eab2df46d54f5394ee29d471d4f4b9e962ff27a8c9e7161e27ac53b8a7518d231fc2bc8c569e8b27ac6128c7f14ee31546348f449e9f294c5288f4d99ea32ac7a5cae717f13ce679c8c7e9a5b29cc6964f499d922c327a3cc830ed633b462a8ac7958e3d162bc8cac9e8711842538dd516462fc27a0cb9f1de53cfe0b68a1911313cf65cf825304963cee7798c031a153ce67668a9918453cde5298a51099a32224f6c9eb13da34b46008a7518fd33e62c28bbd19f233a43df4cd9978a2e7c66c4f3596da2f2c1cd855c9e672cfc2b386b10ca131de52b8147123e31da798cb3f019e218c3284f2f967e243c2a686509b7b27c4281829f1b792aa61c58417155135f659f861d009a194259ecb3d0ade1a5c6be4f2d967e15bc1db86509e57295c3b9846d18ed3ca63b9872115513c9e4f88773104a36f2792cb3d036a35f2791ca57057e31da790ca57014a31da78fca570c3631da78ec5c315513c6e4f880fd1b793c664f8844f1b7934c65e086e3094e34c269dcb6b1a7533ce5c28bc5095e33ca61dca0918753c5e5f681889e2b28245e286be982b2f2c60a4f13979e214a788cbcd01cd321e5138c86998f289c6634f0f94422f844654f0d94422f841a449db977e276c4064f0b96da2f2c02e4f0996da2f2c1e24f0794122f144be4f0594122f142b14f0396da2f2c1084f0196da2f2c2ae4eff97962ad42794efd97962ad446b4efb9792083a77ccbcb156a06aa77bcbe907053bd65f18abd0b693bce5c28bc50ffd30d65e28c349de32e145e288e0985b2f145c28c2c9ddf2f145c2827e96f72f145c284fc93bf2f8455d822e97a72f8455d8166956f2adc5e98ac10e512f665ec89df129127664ec84810a562dea776c9d90a06044c5bd4b8396721dcc36a8b829dd727643b9839d16f53ba659c857717053b9e4ec884116f53b964ec81e516f52ca64ef8b289dc72874374817b0ded3b8650e890f09721bda76fca1d0ade165c37b4edd943a227437b4edb943a090c37b4ed996ae159c09781fa9daf2d5c2b7885d03f535b65158147111235b276aca2b090215d46b64ed394560d8c1138d6c9da328ac3b986d31ad93b3e515815d1ad92c6e40881c3163617c434e4c439022310c0e14c8390222c6c6414c5986b231641e384c297ff0d645ff80d50ac131fe0d78c7f0ba9337e66f81ae99db) (ReplayFast.packedGroup 6 0x43445f088f90022352c5908edd1eda2d844e189c5215a433c5cd8c430736230469f8875029639ec6938e5b1cd21e548658f030d5627fc6d18b0516860ed472488f91a962cdc6e550cf91f2352c59b8b6116fa42b45f88bbf0c92310c1cd88c11a7e21d40a58e7b1a4e396c72483b50f2a368c58290cb1e062d0c3558dca9edf3dbc6ea4e6796c234fc6928f34a1c329d48774f6f9a062e840058d0a9cbb2fd40118cf4a097412c0054edd966e2d844e189c51eda42b45b6835b1dba2e6c621839b118234fc43a814b1a4e396c72e8e691c9239343ca89f9219627fc6d18b051686299c7b78cc09dbb2d845be8f5517e22f7c5df864918860e6c4608d3f10ea052c72d8e491b462d0c65c50df993229d486bd0d718493e468618f9114ea43ba7c8d0c314ea32647c890ab13862e846a190ad1eda2c0c4e28b7d1522273486f90d11dba3db486f90d1139a2df48568b031742438460e8c4d19be281450189ff1cce27345488b7d1e4e23e46a58b37219e25dc5eb8c2a9ccf05f434a8d0b0496310c69f88c116b621d40a58e7b1cb6397473386bd1b4630ac5a090cf1c9a352c594838f0b5a2f746a6817512aa36d2870c9cd1eda2a444e189c5215a438479386951a16092c6218d3f10ea39ec73486bd20453b760b490e5188634fc4608b5b10ea052c73d8e5b1cd2392435e83b520461d3c50189ff160a368c5a18b411b963c9c34a8cf09d5328cc53282df0cda3c447548edca1ef192419490e71d42378a87aca7b1b6943ce4e78dc51b021dd43e38b331676287c7258e4f219e34a4878ca651e1943be4f08c99218143b6272803d1e2943ae8748e9b1d2e16346d482c71ded43a6091824f1b51439e32490c89b9739745f088f91a96068c2088dcb17b2363a872cba10496192468590e399b62fc2870c9cd11f2352c59b835b219e2cac4bb90231c05437e5d085a3218e30444d78cf09f23326457f8f6d16fa27340b48f9114ea112c66f8c1d18993e467c890df21a21af45d285a31cfa431c8658c9518861ef43248bf0a1bf273453a902319be30746264f29967e3ca286ec123049e39ca7b6cf6d2171436e61390b8a1b3300486bcf6d1d95435644a90d38b46305a863c895182d43066138cdea1a330745ff50c39932430c8688c1d189a430464c90c7215a358c4d78d571642060c5d08c1d1a862c0c85584a702d233645f88bff171243246218d3f1cf61af45eb89cf1aee1e0c2628cc2a1a32a6485c8f5f1899364637382df1b21433e1ad8e4ca18f32644e78d43215a2c0c8558aff07ca32647c88a75183a2ffc4ad84a707ea168c7ca82c71f4a431c3c18c431b8a33a48654f919f2222c40538dc51f56349c02c50cd8326328a865cb591e6943261948d5a99b3225466c4f91939a2d8478082ef1d6a34447c850c792b6305c64a87bd06ca334c3538ba50642356c5c58b891b6638ec4838109218b2b8c7685051912a129c2d190511ad1430e8588499215543066128a751d9542fe64f828119722dd457d50bd858e39ca85dca751eb542e65878a751d9541ae5d2906aa16f3c0485ac6ab1e0542ce3718ba517e52c8e3718d3116463752858cc99215e300460e8c4d14ea3b2a857c9c51a5942b66138f58a15718cc1e08c631a0a3b0c68d8d4316063d646268c9918393d7e64c8c1c9e8f3d1c4ce89eb13ce3d7a854c04517262dfc6b58f20a05f054c362902f1e2a28643838d769eeb00347ba50a797ae1b04852ccaf21471e0c6bb50a1993e054c5f383911e0e2da457d509f992a3bba84eca4d08320fa284dc2df1c0d426650481531c26079c78250979712356a84acba11ac6336c66850939d623702848c7b11ddd423e62e8cd0a11b100c45a90791d023622845c62b16e226247285089922235e2826cb972099421e4ea8e12a10b2d9c782508381621b7409f8d8aa103399435a90691a1a1d1c660507f8122366283ecb2b1c1941ee79386a6a0f313541c68cc0a0ef13541de8d88a0eb21ac6c55027a04e3132839cbb71e5541c65108a27047141be5a38b451c2541b65a38111023a34a45328cc0a0d71ec460250698f061ad46b7506788f6371a832cd330139402e6268b5516ca2d645b08cf51862402c639506393ae3c2c7848b4b169204446998e09198241865268e28a0b71af44bb8e7d20b6393a82fcbdf18b5417673e8e0aa0b72d247854c2f8b8a275c5a58b49185e382a82ccb631e01415e14b86b5016235ba644c4cd03b61f4c6445055899a3c2c6ae81db1911414e0ed87d31981414664b8c169ed729347b54f4b999e0cc428f8f4aa09f2d846ae504d8496342a825cd031ba941265908f54a08f2b74822cbaf1e55410e6e38356a08336f4237503f8f0635ea81dc62b149a262481d503d852e362a81dcb711c4140e652385c520632dc4818503797b640d60ff8d5ea04b4094618501393ae404a5a6c9d7143e252c2e28a4d1c0e2d345a48e13023a3c02819cb611f1e029c78050318ce63882817c80102a6311c12b8f14a05b060c77e502b9e0229ae4588dc494d329a45358e10a0532e7c69c50279a723bf45cf8c33204b34fc6395023824e3712810c78b1ea9407e0618a451c41407626a838d1fd1406e1608a1aa033051473e860d1b3636142f9862b1981405e5b18f0aa02b1a5477f5013966a1c8c7035011890632e2807cb2d1fdd40361378dd89807)) (q (ReplayFast.packedGroup 6 0x2b9c7635115a22a2c0c4f58cad18aa3ce288aca9d18ae3e2a63acb2f16ce366445a8e7b1879443e2d190cea24b18cc1e08c6318d215e44e090c317b6346c6d2912513ce27844e98cad1606315454f8c7f180242bc2fe910f0c660f046318c690af2449465690c317b6346c4f38b031622278462a8a9f18fe3004857910b18e617f46268abf157a274c5cf85a3165e433c1b28c1118ea298c6198b5d190a16ac6cc8dd717be2efc4758db11d89443e67b8b631f4a3714458905905de32166888bd71b01449631983c118c631a42bc8b2f167627048618bdb1a36369489286330782318c634857921862f6c8558c8522320f046318c690af232b462a910f0b46433c6208c11135e2a444fa8b85156a445425f84cf223637da88acb9f1a15443e88f8fc2990b18cc1e08c6318d215e48618bdb1a3634748558c85160627ac7ac8cad189a3154639910f172e30c469f81531cf63d9435e8f39215e273488a8897222e351a88ac3c1222a2a647c590af139a2f5c6c0510f8782318c6348579195a31547ac8c73189a32145ed910f1f42060c6198f511a7e2a6c0a989ed1a36347444b8f6510ee351a7d0c3c118c631a42bc8cad18aa443c5b38b2f17b63e8454c8f8b215e225c8888c5f116a39ec61e4fa196ce0f046318c690af232b462a8d1b1ea22a6c4f688971f3a3e82892ccf716da2d8c8928a9d153e2c3c6568c551f1631fc85789cd19f1449658189eb14a232b462a8f39215e16144e691251b32375c47591271b02371445884d30e0e1dd482c8783028a0bbc24987951cbe398475d8b2b143644344ed8f1314663b7c7d189a90bee39aa893c65f0d7a397c73e8f3513b540ae362894b2055449645a85ab1cfa34448155123973e060c68591218016168c64a90cea23f168c0c18b9f219e30444d78d0aa23b3a34036511b95ca37ba88ccb9f165e346c5818a9d153e2c445878c4d195a31547c58c7f215e438428b80590b463a9c5948c3314c63044867511797ae1f0c8524f399e72300288acc631ea22a6c4f689cd17ae3602888c1531879317e1fa8d0b135e355c1ab86951eb231345ed8d1b1a3a3d946a391131d8a317c6e18bbf135a30c488890c915ca111c5c58f2aa22707bc2a18dc698bf2f7c6038e3317b6346c1e08ec5152e1f3c6af851318bd44461fa83a51b8e11ec71e4f9d82a630f27d0cd1d1eca21dc6a3510f97b63d6462683c118c6443c0c18c331ea234fc54d8e7b13da1af44e68bd71b01443e5b389eb221e2a647c590af139a0fd47d089cd16ce2cbc4e08d1b0782375c6cc8bbf11d63b147ce8e7b0d7a37143c18caf05a6410a887cb6713d60f046318f51153627b44e68fa1139a2d9c59789c11bae36644758f9d1cf61af45eb8d80a21b27346c0838f1c9944265b381531879410e8218c669f4322d42d58e7b1f4132165978bdb1a362a7454f8abd157e2c445878c4d195a31546398c7f1f162d9c85790e10a2e01647c88ea7186230cc67d8dd7172e2f7c4758bbf14c63b146428db09b4b42b45818c271621298e4d78d0a9fb718547ed50e1939a049c28b8dc4a20b273481150c3a186441453a90e0a1e71b1410d8dfb1b020e3c6cc50cf973e433a870cc99183a31347658c0121c242bc24c90aaa1f30474694507d979a2f8483e50bd930642f2870cc99183a442c5ff90e116c62d7457f8c43095e3cf2870cc99183a442c5ff85fd13a62cec4e090e11a86279c5818b2d143e43e42d183f503062e7c8798a7b1e7543e657f8fb31f4a37146c088b10eea4164177849314362cac7278a3314ca43e2725c98d185a27966208ece9f4b1af46e58e7d219543ce2d190f30f063e92879d0f30b4617f44e98b2d13ca287c4f38dc50cbe1af44bb80591cc639947278e4d1d4e331c6eb8d9911d6392c06180b503e233045318fa4a1e7168c2fe89d31382372c6e287831f49298e09f8d6e9c972cec3fd8ead1c96390473f8f0d14c6297c5328b531a5217dc3a482c121e620d445b8da4a1e73c446e78a2f1b4d442e2fe89d316762cb450f8b67221634fc0a58e7b1c82393c72686bd116a37148798d990eea1fec8848d28a2172d9c2fe89d313822cb44f08dcb1b8a1c1c78288751cf6397c45a9100a21328cc7884dcb965a278432f80591cbe3a9c8805105993229d488250cfa19e3d02883cef3219f0b545bd5105a20a2a645878ecb1ebe3132882d0c31eda43648828499215544168579105219e2bfc4e68b2f2156350c28b90230d7a25dc02c8e7b1c9a3a9c5978b2918862e5c194824b152242b48268695135e0d5c6ab9107095e29ec86890c9178e2d9c5c48cfb1bae3c9c47583e11a9a027c73a51079652310c8838bcd215a2d9c7c88f0719f6375c6218be717be23ac8268d4d00161df46e551079e7a4342882ccdf183a3132881c231173e2fca880cd991bae23ac4ed50ff832a00a456450fd820a3c0a87dce7b116a36627d2cfa5095e3e4c7a050f980363b7a5eecb6718793e7669f8f0513b61c1c7ce857096532d742788dd69b9731f46d650cf939a33e466f8c1d189933e6093883d19f13b765488b8111f23c9a7c8cb671a7e13c473d88b51bad3f565b18fd51e01430e86190e121be3e4453a8c9921563b747b690d9152242bc37187691baa07246058d609dbb32648558aff1a8642b47b690d916062df454890af0dc61da48598f671baa) (ReplayFast.packedGroup 6 0x435c89e90af19d6313464c8c1c99d7326459790ab13aa337c870851719f2016457f8ea71652310c66e90d1095e3cf2897cc111bf136fe6dd8dbf0b222a5a7fdcc99183945466c08dc506a61c1c70a8d271e09337687086bd1cf62d9c61e513d99324362689cd1315722c0c68d8bdb227a2a6464c8c1d189a3b2c85c8c0119ba32ec8a890af1ff642ac65d8c790dc6129c400912f00b62b9c1fa8d1315722c0c68d8bdb217e34c478d889f15fe371c4948bd7085a330c6758afd149a44cc8004ffb9a262ae45818d1b17b642ac6128cbb13ae287c64c8c1d189a27cc7fd8cbb16ce42645268cea9ff72ffc8918ffa99bb344c55c8b031a362f6c6008a991932307462690b9215632ec66e914b215e453c57f84a719760a044a5863f1532307462690b91666344c55c8b0317ee2d842168b1697ef2ffc7d890511f5a310c5ef8b7f0736432c5ac8d4b1e0627ec0068cb916862fdc5fc8a67006e350266eccbb1296344c55c8b031a362f6c64c8c1d189a27cc612914917fe448c57f8b631f76357466e513d9a262ae45818d1b17b644f465d90ef2282054c31f894b193230747b68c4d151a337c3b486e321663754868801103922c84605913715fe20f45b08f031e0231e44ff913917522e6c62188c1224a2c142328afaa2a7129c02d83f5174a42cc2d18c13155a0d946298dc715ea163285fcb3317be35143178723001a42fa8a8d0ab228a452c612514f8dc6129c8558ba11ac626bc5908bf116fe3dd46a5514d92d20f2477a514b966642ac4eb8d1b17b63dd46fd8d4b02d2450c1f2909515fd450e36289d7228545260a98b671879451e78b8bc6a28b1b1459989d70bfa37ec8a1ce070fd6360289ccb7d17e2192469f8c42a283252c0a9913d1a262ae45818d1b17b643bc86f8c99183a3db46268a8d19be1da46aa8aff0b02440c6ea90d1039234fc605904d188544f665d894b227a344c55c8b031a362f6c8778c9921b230747b690af189a2df466f914121a2168c60f8c11135e3eb43248c431ac244e457f51419a262ae45818d1b17b643bc64c8c1d189a337c7b68b7d02a61b148828d3f0896310c57f913f82d2439289eccbb0d8a344c55c8b031a362f6c86f8c9921b230748578c4d21c2337a89dca4d1c2544e622590caa2632e6c8985137974233c289acbdf0c5e32e45ba8ff4962f31e457e8ccf1976252c5fc8b17161144ce0ed8b1717e929fe53f8bf0a26319245f84ffb95fe3eec7fd8ceaa25f1a1463c5129973e30b2855ca752155363e66488010cda40744b78d64a24b2d6c892506997ae05342628c8120d232ba67fc59d19fd44964608d18a1872a0c6d650aba15612648618bdb1a3618cc1e08c63224a31a42bc8ec7215e42ac6c786c5139a18cc1e090a49b1f2f6c4e68cad18aa363c89489c5138627d45ed8d1b224221dc6fb512992ee44a2896c233053a3ed2895c44b07ca3ed2890c74f0dce394a6c7cae915d633246c75129953e2a7468d863307822f5c88b8c2b225237da852cbd7098a4292650cb11189a30c4619904d21ca26bc5c48d5721cd3b8635e8e7b1879363e4e689c313ea346c68e8ddf0c660f045eb8877029a13146c08df7195e197c35e8e631d023b046639081196d27b63a791298dce3ed2589c0f501123e0a72fcb6b222336644758dd698bf2e846188c33209a2a6e4d78b211aae36d45c490e69bef2bac5748cc91f4734746a38c9d18f53e7e0a589771f3d44968618bdb1a3618cc1e08c6318d215e476391251b4a42ac5818fa30782318c6348579195a31547b08bdb1a3634746fb8a9b02d23d6462683c118c631a42bc8cad17be317c67b84b122220f046318c690af232b47ac8c4d1a36347472f8ba5173631cc6188d3f02a63d9443b8d469cbf2f7c72f8d1b1a3a3d9443b8d4695372a6c6568c551ec205a44e68a51144228945118b3b1a3634746ef8ba118be1e2c432862f1abe2cdc5899129063e27b45a58b451b1e0a0447385e11c923444595845b1aee07146c987751d063b847608831194233524f6c9cd1eb2346c68e8ddf13da1b140a98d770e0e3c1469c912118e527b67608b37162627345108a25144633546508b751b1e17847248d1108b635dc6c98783106227b2894cfa71a8d2a6e67b84b115361e2c432862f1a8e357c59b8b131f4d2a6e6318c690af232b47ac8c4d1a36347454d9129174a2e6c6398c311a7e054c7b288771a8d44a668d8d1d1cbe3d9443b8d469bef27346fb86c517ae36026fbcd1b1a3a3cdc4e68a271446377c7608bd7029a13146fb8d809f47126485750b5873642d479a4d259cce1aac1cd8d3f1a4a3c0a76fc6e31eb231342bc8d1d1bbe0f046318d311ea23d546b48ba117522e6c5df895519ee30c47628ec1073634fc460815310ea3b7c72d871916093b7e6508cd49e2732543de8db2a21b2e942d18ef320a232547a887bd1ea939865bf8db295373d646268cad22232d845ac8c73186241443248f5116fa3eb272fcc551eb2054c72f81691eaa1ef464a91111535397e7e19051187631ca7ceca910e96412262fcc6317423c6c7a88f55063a302c67849ed995e018465b4a9b98e63e862d18ef29bef32dc657865f1cca41a278dc4a71ac6336c6b4504996fa412478d511b98d215e2763cc01222a279c4f08cad1606315454f8c7ea24b449424c90aa994313345298a511942)))) (q (q (q (ReplayFast.packedGroup 6 0x32647b68d43215a2c0c8558a8d0dc61da46ea90b320be43428b3ca8d0dc61da46ea81c918163582576ca8d2165339e64f8d4718f632746408ca3148e322442286b51612339c6c4505f96fa1a6c4d980111e4e2c848988c431a7e052c8ab8d4b010a39d269bcb610dc6353c06c87691baa00445909131188634fc69288751d12351c2c48d3718f5456e5cf915a9af302c414b8d789a6f2f5c21683c91902330c52390532001457e5469102a25f437c8978c99215633ac8af8f6d151a34dc5318f6c9a6f440c868515f95fe20847dd8c1d1899373e0c58b99220d298e531858117a22d9c5468b2f01ea280c4ff904b188634fc4608875029639ec72d9157116a0ed45828cfb0822068c6e7512f99d6303664c8f6d165e350c8568b03215627544e289c3181a2a348818fa521a1303657f8b6d16c630340a282ef09261e5475a8b2b22ae3a9c5e68d4b1b322f7c86b90d1225e2ca4734512f97022cec4e28c431e5a2e640c58e55220e2d5c353912f180e02146dd4c0d9aaa309c66f508f85de3ad461e4fa594c616045468b2f1f22412c6214a6399be3074626504b8ed2412c8264ceb99d6298c5ed8d1b0c660f046318c690af23b1c8578ac113ce2f6c68d8b0313c218cc1e08c6318d215e46568c55157e2aec6d28cdf166642ac4eb89f102d23e9489586e719ee37dc5d0908f12ee428c4bf8cae9f4b18cc1e08c6313ce2f6c68d8b03157e2aec6348579195a313459990ab13ae3e945ed8d1b1b4a15e44eb8c0d0c660f044f38bdb1a362c0c55f8abb13ae2f5c6c086bd12ee39ec8ab8d3f22be30c2606ccf716c241045eb8d809f4b31cc5d28cf3109e3e944bb8bd71b01298e8778ceaa11f455c7d28d5f211e11ba7d2d1571c9a357c5e6886518b5410659989d713ce25dc82085c51c9d2b0685589e11a3618cc1e08c6318d215e476390af195a31544f88f7b0bfa279c5818cdf22ca31cc5608abf157a2aec6d28c4d166627044eb8fa50b4618cc1e08c6318d215e46568c551ef642ac5cf8a63221e33cc61984550eae0d944278b5d181a34dc4bb805922ae39347538d5f179a417c6cc4d37a14634dc6574fa599ee2d8c7d28bd71b0134de0918d369b9705a43c58d6894c72e7c8678c1114c543de5cd90f6a2cb2ccc59d89d7143e17f45b3916516ce270435e8dcb1cf634fa8b2cdc50e0e1dd47829151a2a24466726814a99d733ac5ed8d1b0c660f046318c690af23b1c857911913d62f6c68d86330782318c6348579195a315463f8f5122ca30947ac8da521562bb48b383c116fa2f6c7ac8c4d1eca294c5288a27144215e44ea90a3195e45b4091816916fa3d646268d1b07822e84872824f1862230469f88750296396c8ab8d5f19a21ef418e8c0b1a162f241c48da9177e255458281a31d8945b667b916d22ee2df45ed8d1b1a3a377c5e683751f0a31444328bb91d823354647808515c236ec63b811ea2ef45c41d78e7b1a7e3eac6188bc322e5459e8b38c72a23333ac5ed8d1b0c660f046318c690af242ac5818a9d161e32b462a8c7f22322f6c68d86330782318c63485791d8e42bc85589d522ee2f6c68d86330782318c63485791d8e42bc5818cad1622313455f8abb215636944bb91571abe45844bb91570d7a39ec2bc8ce91a7e33dc8af8c30a2c34584639517797ae30aa88ccbdb1a362c0c54e8b0f0af232b462a8c7f1ef62f6c68d85791d8e42bc5818cad162227546d28cf921c233dc35e8e7b21ae44646394dbd9b7a11bc6dd51759d6e0bba8b3c169144228944ea8c6322ce357c0068b37165617846b38bdf221945ce5cd8649227145c65eb8898a2df2754726814b187545b64ea90a4a2d7455c0a58c3a95db2f6c68d86330782318c6348579195a3d648558da512ee45a4639915718c62f6c6af916782d2219488651698d7a39ec0b485791eb2313469f8c3122d230ec67b516996fa43928b2cbdb0c660f046318c690af232b47b28f5914a629444fa90ab22ca18cc1e090ab1a36318c6348da522d2459c68d8d1d112e351c59789d515da39340a590d6a2cf27545eb8d80a2d331cc8b4858522ce33da8b4d0ab13aa2f5c6c05167973e33cc0058d3895db346c68e8bcd001a0dd46af8c5117020ee40788bb91b7611bc08f8dbd15da2ac463b51019a7e44028b2cb2f13aa2f6c68d8d1d1bbe1af44bb8e7b22ae39346af8bcd06ea2e046288bb921ae3b046398cd50052323c0428ae11ada179408f8dbea2c70cc428f8cc0a2c322545d28cf30f7a33428afc64917422f6c6af8b7f02d221946d9817d063a301c7508db9171630cc87350d796ce30f2675cceb21ae32646a190af2156450457f90ad160645548688ba5112a168c7798c950f7a45628aec0291be533ce64a8cf3185a00a474f515b9a163a4e00589af192a33cc61680291d25410632f86bd1cfa35746604c1b95222df447c9041183545668ac913319be3074626515992ee455c6688d4aa2af27540068b371c9945566748cdf183a313289cc16921ba227c5f850a3822a428a8a0cba1162e434444a85a31de630444d78d60962f3db45be90ad13aa27144e1816921ca310c69f88751cf639a435e8bd718552fde4e289c31a7e21d473d8e690d7a44128a5cb6d13aa2cec523875b1a52124c7844f9d8f163e72899c44b220933a65b0883d08963c04674910499d7326486c50d79932) (ReplayFast.packedGroup 6 0x3d646568c4d18e634fc8518c31169a32ba535cf5116062c446268cad18e634fc8518f87186232bc5bf8b4d973619241949138a09730c46265109a28218cc1e08c6322022b0488486330782318c8a08da5193242ac8808a9d18d215e46568c551ef62c446268abf15762b044ea894b1916412c6398b4d228e29aa5a6c6330782318c6348579195a440485591411b4a2b0454e8c551ef62cbc574894b169a450431983c118c631a42bc8cad1622440485589d51b4a32645608a9d15762afc6268c551ef6322c8258c730b461da42c0910f173e1a9c1b28c0722cd2d3667b8b631aaa357463f8bf9161e2d347f78bf501b23e8a884cb031eb23d447a286330782318c5468c690af232b488490ff18e5451e8878b9f182226bc69c5001948e4002619cc070b461da42c08e73217a38ec476875d18b536e62a78bb31b71459e7388cd3165e086c1e08dfb1f0e2f3462d916717be16442a78b5d1a2e30c46198bbf217a451a825c7690b022cbc2bc8cad18aa252c0a9821b07822d9c69f90851bf63e1c6188bc3179a459c53587690b0230cc826904b00161a545568c0718b610b45ef90eb177e370a535ccf711fa35547da51679bae36648888bbf17be3b1462d877d180e3782560cda519322f6c31983c118c631a42bc8ec70d8a42bc56091671b4a32645ed86330782318c6348d1d215627543628d13153a2c0c7ac8f45165e3f7c6af90a31bf632bc1ba857912961b145358b2f170231346568bab14e6086c2c58ceb18e62e1425785a3221e2e7c3538365192a43745df8f3d18623ca45ae8df11b86375c5dc80a912fe3122535ccf70b0a29ac82c5167961e32b462a8f7b21c231fa675c15321ad45068a08d1b17b633ac86f90ef19323db4880916715fe457c57690d0a2bf054c61d50c1907a43028a0cd1b17b643bc89e90af19323db467590df215644048a08aff1296054c3628b7d22be27547c78d3f21462f0c62191731985457e8688fad0c92310c865844b184e337a6fbc16921ba0d94863503f822a40fa675cd1b17b644f464c910119d642bc4a58df721de32648558f6d22be43445318c0c9bef2bfc6aa8cdf183a313287fc5810ed2375400881c91822168c87f8c3499d7346c5ed8c990d8a438466f8c1d1899417e4f38e4f1c12124c8298f0aa203440482f86330782318c63490ab19d643bc06c89e717b6346c5818d4f1bbe3b0466a8ae90af232b462a89e119be313460e8b3313e227546fb893122ee2f6c68d8b031bee2ba465686e30c660f045d08ca1229633248be8bdaa29731cc6098c11135e35828bbccf7225a45dc727849320c5440682f86330782318c634857913e233ac8808cad18aa3dec4f38b032296022480d514b81b237da880d05f1a362f6c877501ba156279c6a78b031bbe3b045748cc91666287c4ea8b3b12623834704901b085a32da752cd271d4e3a944e08b67220146065c68e389e7708c42d18b9f1e75406e75c8a470b4241e480d8d88a0bf33ac82f8bdb1a3618cc1e08c6318d2460468e8ddf2156452c5288a531ea23b0466a8c8f16fa2a347ac8c4d0af232b43718bdb13aa0f046458769216637547b38c73002202145908d5f1f0a44c459b91191861452e67580d920be2f6c68d8b03153a2c3c31983c118c631a42bc8cad18aa31fc68e8ddf1d8233545748cc919d636948558df72296417c5ed8d1b160618cc1e08c6318d215e46568b1119d6460463b8ceb20be2f6c68d8b031bee18cc1e08c6318d215e48c090ab17422f6c68d8b0315d21b8c3198ca117b633241e0917c98ef31cc5d08c13182226bc6b0514b99ee44b48bb8fed05de3ae441e8d1b1a3a377c760914b085a32da88cd1191a7d45f668d8d1d1bbe3b045eb842d079232dc6578a470d6a460c01e9124a30721d474490790b1236228c0d05f17b6346c31983c118c631a42bc8da519d6460482f8bdb1a3618cc1e08c6318d215e46d28d1d1bbe33ac8558a5114a63d6479b8f511e8a32b47608cd5191e460c31983c118c631a45ed8d1b1b4a42ac2bc917d19ee05ac5ed8d1b1a3a377c7608f37215627546459174a3073e9c14c9183151a31346568bdb220631cc2c08c76a30733dc2c0917ea3032c0c54e8ae9161e33246568c5518fe3dec8c08bdb1a362c0c8c186330782318c8558c690af203d43198bdb1a362c0c5888cad0b02313455f8abd0ed23d0407a8f909e8331cc2d18f3d1e8230c41b28b5d19d1460e06c8df6a30333dc8c090ab1a3634746ef8b0315d233246aa82ef1d72208441e8ec119aa45dc8a5842d196d460606c8df6a2ff1da45468bdb1ece2e3c5c08bf31abe45ac639517d951a3d646268cad17b6440c639858118ed45ee7ae8e8d0d5931de3b48a8d209630c469f814b22ae357c5c080851ecd36c65268e82a297291c2d0914b058236228aece1f0c564182604c0111812304461a819522b945d65eb842d196e291c3ad907122ea405a8b0cbbf0fe245827c8cb2f0ed22f6c68d8b671f2230c42c0832922f2375c8888d99177e3b146d8877d18ed45e65b388b51cf630f26d8cbdf130e3b1442a8db099d32cbc68d8d1d1bbe3b043198bd71a360f0421683c9196e32bc52386b5211a375c8888bbf22c33b143be8e7298ef39e43774c75920231d2897cb631e093e9e7d38d46a0bf33ac82f912ea2ef0cc428f8c8ea2db291c2d08d88a0bf)) (q (ReplayFast.packedGroup 6 0x27cc8b88bdb1a3634744f98ceb1eca44246a38bdd12fe32ba8b8d0bb02d23c6c84a9084a23f447c639506b99ee41ac5ed8c8b2292272c5138a2113aa45c461f8d2712c141ae639906b13aa27045978585224e2f5c6c0506ba17635ce1fa84a70b46225486383651ce62f3c5138a2317b627546b98123195d35ce08a8783214635cc732865ea24f2d8c02c8ea72222449c6eb4ce7915212c47ae8d811d0e1ab285fd1011ec6054c61d514996da346c68e89d52292428c7d58caf096225fc8a751498d7a39ec61f514fa202457c7b1514d96da2cbc2c28fab1d4a0162842cbdf1abe3e1459b911da23a359a5eec9d521461af473d8bdca2132cbc4ea889711523a9402c8d80a0bb4174780512f9cf644ba8a8d151215629ac64c9109183a31347658b331b4a27546899085229a3cec79a8afea29b42148a88a6b1932442460e8c4d1d9642b46a78da5215627cc5ff914d193236948a791491849453657f8b61209e382461280d916c2252c880914d094e16042308a9f217e333c6988bf90f7a05f418e889f161238f475190bd03263a7c57d8bb51752339a79ac2310b462f144a58461215a353c79a8c25094e41ac7d68fb120a23e5460f8ab11726310c3c5890702121a9c5ac90b51da2318279ac2310b46252c2308b6311fa381c8098f3517c2352c62183a51b9e1a9c1b28e331ce545365eb842d079232046618801148e1ad401e8c4699cf19d46ce5085a2a242ac6458a6b1932442460e8c4d1d9611846d28a99153e421464f8c99215a353c6d290ab19ce27fc61286e31ac6339478d83571cde20fc8a64ce795fe2d847048ce6a10b2ffc2d18f3b15fe42148568b631c1242b46738d4ea10b3094253906b1f5a414460f8ab117262dfc35383651882304484286111e423ef2842ce351ad63cac6fc4f3b83063cea673c0d9085a0f246738cc29c132ccc4ea82331262382c7048e7d22c63c2a827cb611666275447e908f1d4a413c7808e0f014e17148428cc110e927fe6d290ad1a9e27fc5238bd70792330c35a8dc3011a00f462349ff9666275406c842d1b86320488090eb811224c4707510198f6351a6e1cb671a4e30f2884ca6b19322a6485c8c1d18993c4e6138eca9a8b2cbc6fd515194d642c464c8da5215627548a88a1f166630748b284a722822bfc1f290412146330c7d58df717fd45465358c99153242e460e8c4c9bef168c6fb4fab93aa37143ba870716762d848a88faaa08325dc820915716aa2d846a58bff16fe351444a85a31e26441a8a0c4a7183a369485589d5174233646b1818317fe26bc5908d571866052c4bb8d3f2146310c661832921ce2e2489c4c33a2ae352c5bf8d451b69459664c8c1d189a3b2c5998a1f2156275459d8a99152e30948b28bff22462bfc5b190411b8a22c43ba905905de124c50d8b2b01f2393a54bcecb217217f46124e339c662a0c3be8a971865459e4a68d1898373b740be816918362e446684a6b94d6459c8a091091b86440431983c10dc62e946098c950f7a369464c8cd11f0d370e64590aaa067263445c8e3aa2cf44248a086330782318c634857914d61b8c6d28c9917b6347485591010c7e344c2c5876922ce3d445818abb157e2ba458880d9189a32b462a8c732066370c81991410c660f046318f5116062c446268a6b18d215e488480d915d2369464c8bdb2156440400690eb166e00345818b11189a03645748c8b0dc6369468e85790c660f044ff8a0319422cdc0068b0313aa0a0431f863316b623046d18b0516863e8c5ef896919723b142418419118a1c645fc8c909f4703645f68b0315d22afc3718733086618cc1e08bd7079242746578fa317ea2fe446290831d8a2f3c4aa8daf22fa35a27d1c63307823e8a650cc310c920ca46508a03140a280437182810e66252c5b0829d1e063e9c89a87690f7a36a48748bcf195e2f5c83a51359ad218bc89a8ff50832064c7f44ca19736328467b50eb98ae287c4fd8ff921d60a0459b83c118c631a42bc8cad18aa3d4468e8153225a3e9c6a3913518f643fc140876917a21b8c5e081530c920ca46b487bd113e340c6d490bd1baa0aac4198cef15623b546878b571dc543fe6189125085a00f464050eb99ee2e84855800d05022cdc58180d917a21b8c6d28c9917b618cc1e08c6318d215e431f8ca116b623048758b3b13aa2c0c57486330782047415a8e1317f229345fa8fa2a1d743ac87f8bdf12d232e47628b431a3e01d46d150ff8dc635a418e8c0b1ac1370e6af8b7f10ca370c37190fe9b8733dc5b0912d1f4e351c7fc8c7b1b8605f46038c5b17ae10b44768c811892291c58a4dc3a26233446b48c3117522efc4aa88c107363fd458287191d8943ae1408bc10c7e2efc4aa8da3160a3b145a187191dc622b465c517d98ba1bba7d1d17d1f4540ce8a086330782318c7a88b03162231345358c69221242ac64586e31b4a32648199100a1ff2e84668831d18163582819c5791296054c7c38d3f16fe30c4872903319ed459e371857902a62a745468b7d160637547ac8011195a31345908c73226234fc6184c57961e315c63f4b4d88de31746d94a6ba156322c31983c118c631a42bc91411d8e42bc8848da5193244040b48a6b174a168c60b8c950f7a33447c34a6b99162f6c4ea81530d8a18cc1e08c6314d627540a986c50c660f0454e8b7d1606) (ReplayFast.packedGroup 6 0x2df43718a8d0af232b47ac8c4d1a3a0f043b48b171baa31cc00881c91642302c8988edf226e30c467b8b5b1a4a45ac81a90be9ccf2d8c59791791cce375c88889db110a39ec61e508f94d62bac7fd8b031a3a369431983c118c631a42bc8cad1eb21da48558c990b022a346ea908f1eb215e46568581151a2f6c4f5917f0ed237540e48c0b097e3bf28bfccf722fe45ac8978d5f01e242fa847cc730b463022897cb6322f2423c8974ac194d62bac7fd8b031eb218cc1e08c6318d215e465690ab1a3a369464c89e7222a27ac62b90af15823d147b2916918e6168c8638c950f7a2e9444a8c8b17b627545108a25221a3344842516997b627548b490a322e232bc4bf90be9ecb2df45758b030af2369431983c119ee2e846568f59097e342c00589af192a2c847b28c8b13aa3d646268ba117b605a466890e51abe3e146188b3722313d9686a8c72958318cc1e08c6314d62bac7fd8b03165e2f044f38c690af2445485789eb1b4a42ac4ea89c715823d948b28a6b15d63fec5818f590c660f046318c690af232b48558d1d1b4a32646a38c7314d612fc8ad516599ee16148938bd71b01351e5ed89d513d644245b38d47187e428c4bf8cae9ff7346c5ed8a6b227a3fec8b290af193242b48558ae72282309c68d8bdb0dc6129c64c87c1174244dc4d78b211aae2fc479d8b891a6e30cc873814b1a7e310a613caff22a634dc6138b6116da353c4ea8b3b1c1203648af8fa7099a2fd45268e93014e04746908f8e9d273a4c1778eb518753a4e8af8b61085a3a4a8a0cd1b17b629ac89e8ffb22ca42bc64c90ad1a9e42ac4ea89f315322b9c6898f13165e450457f8b63183a313476590b91f76413c69b8e091e6a3832613ca99184e42e2706c4cd1c1a2fd406c8fa69c1b2db44ea8b3b149a171482e8e0d023a286a8a0d0ab14d6346c7fd8bdb227a45948579141143e1f0464c89d515ce456c69b8b6713fe327c84c8a4d17f945065ed8a9921723d7c62651659a362f6c64c90ab13aa3fec8b284a722822bfc5b68a6316660f9460e9041207e3eac6618df71a6d298e68d8bdb1ff62a6485c8f5f189945067fd8d1b17b6459464c9140a2cb346c5ed8ffb1532459485c8f5f18992bb65908dea9a6f30745ff4f139e2630927fdcd1b17b643bc64c8f6d227a3fec8578d3721a2440c57f8b1721be2d8c64c90ef1eda440c57f90c10b4608c43b490ad138a270c57690df165e298c0a287951d4e28b46a688211cd135365358aeb1faa44445df8d4d0efa39cc6f18365159200a461a4b17951a42ca531cc9921de3db48818aff1aaa309c66f4d379a362f6c89e8ffb215e1da48778c991eda2a3485585811a6e346c5ed913d1ff642bc8778c991eda42ac5b38a6315fe423c6aa8cdf183a313269bd0df16fa375400881c91642302c898913718862bfc7b68b7d151a42b469f8153193e34da6acd04d172e3562749cf011e061aac7495155964244c27cdc4191f353e9654686e31ecd440e546910294c7298c7d24e93993e44047d38c8919013fee68d8bdb193242ac7fd90df02d23a4c68d8bdb21de32647fd90df2156455458b8afe9d2743445d28e9319e62bfc3de91589ff732647fd90d119ba29ac85589d519f22bfc25f915a99bb337c60e8c4c9ff73fec6268cdd19bd3a4e5d28e93226d3b1e5c98bf0a2a33cec6394a6ba15629ac31983c118c631a42bc915117b6346c763906b215e2a7c5818cad18aa279c6d289f31a0218cc1e08c63215645445358c690af22f6c68d8ec7153e2c0c6568f5920d642bc2c08b2f1916294c5fc8da51a2645ec63985a322de18cc1e08c6318d229ac8a88bdb1a3636942bc8ec720d642bc54f8b031eb232b4855917b18e63cec67b8b63165e322c4ea816b1d6618cc1e08c6318d229ac8a88bdb1a3636942bc8ec720d642bc54f8b031eb232b4855917b18e63cec67b816b16c62db45978c8b14a234744ea8b3b138a27044f9800d06ea453c10d894b222236646eb90b513b6024444286cd1dae3cbc70b514f82d6377c79b91751d813ace7468eb316561ab43ca85ab1eba405c0cc8d98a2df03646244d01a176322c2bc8cad1eb228845128bdb18c6447467b8d0118e645bc4e58bd71eba0ebc73d8c3aa2df1b8c2538c8b07ea3d646268bdb1a3634745b0916f1f0a21946988b230f7a227c5568e971d3642f406c842d0792453c77b8d2518620c84194858c997b060c65e8ba121c5340637184a707ea168c680905106ca1d747394c4994a22f6c68d8d1d13aa162c8808fa71ec62fd46fd8f87176e2f341ba8c4900522b844f28c34a2f72f6c68d8d1d13e62d9c8bc917b211e44bc06c914ea2f70f0467b818319162f5c59789d518c645ec5b38bdb1a3634744ea8bcd06ea3e146288153187931465298a511bbe3cdc7b28c511d8233545dc8c8f15c2435c0a58e4520e2291c7ca8cb6a25f2d9c59789c102d634948888dd71e02276c053912f11093e5677e87d71da21a5261fc6bd1cf630f2835ca6b20d64542675cbb51da145c645484b11b0144766b189af16422e8425389d502d2425478d8bf11abe2f7c59c800d2239447e8808f6302a630f2835c6330782318c6348579153e2f6c68d8b03195a31544f38f591b4a27cc855906b215618cc1e08c6318d215e454f8bdb1a362c0c6568f59223e322c6568c5513ce28845128bdb13aa))) (q (q (ReplayFast.packedGroup 6 0x2bac80e8b3b22c220044ea85a122da41dc1608bf91c262dbc5fa4cb79a3a350c55c8a6b193a3fe42c58aeb15d232b42bc842d190212646a48a47196e41c47fa84850a9e3ff265bcd1d157229ac7fc842d190232b42bc84991a92291c6348c9d22c220042c58aeb15d232dc80e8ebf17ae311c35a821715f13ff67fe8ebea0e334747fc8645190132de68e8ff9190235245239161100225bc6bf511d8b52447e16c8b009ccf27d4733513b96da45844a58aeb15d22c247818bf9023a44ec5fa4e6789b23ee26a1c42d1a852b265d28eeea0232cdc0069010983345845758ae9116640ec7f4501196ea20b48084d438932350a653c03d1afd3ff668e8ae915d6327480e9161100231a46a48c210b423ff483b8fe89a87347455c8a6b1ff2320464e916110021ccc2c58d4315d62ba44b78ca7147628e406c8ebf203a45b47618bd70792343457c8bf517f21d1c71588b11b1540265758ae92011329e68e8ab914d63fe4640896f194e32748b088010b16313c5758ae917ae359480e8ebf1832311c5238a451a922fd467b87d317f1306655e8abb1eae30646db4ca79a3a3fe46408c9d22c220045758ae91fea31245228bf517f22f5c65351758b520ef46bf4c498c8a45844008aeb15d225bc6a78d7f17ea16a45fc4f93985a31ca880c4751e0d3cde0448fb49a273bfc3ab8dd89d8313645d48d9c9bbf05ac80b50ab8462168c61a50d79daa213a560cc01157229e454f8a9d1fed458668e8aeb15d2332464e5001908a40027abcba31a71353e3398f789a371a946ce4cbf980236f46268eca9a5b324c63c858a93d327844f48ecb217230048818d2c96532cbc5944c7b951e2a347618ac5a1de32647b64d1d9a3a2b145358c7b197d33b64ce8ac78ed631545638c8319d9347668e8d1b17b6353c856cf572159329663c8a7994f2329453550699cd2197a4f2cbb1131a27947c04d17997645ac6318cdf189a36f46318c690af2337c6568c73173e443c60889af19e1315e7888ebb06f93cf67698f22a1a33b4427d4cbba15e145c4f0916b18c629ac65f8b2f139a438463486c512ee01642668cbb1c9a3a9c2c58bcd165243448578b2f0a2e438402c8ea7165229ac79e8bdb139a2cbc87089771c9a1b1465d858b00b23a9c720865f1cca398c64f851717a2270c65f8a291e22331c63d8c571a2e281c83450d199ee2bfc8688f6d18862f6c5c28a9d17562a441298d1b192612bc6e786a706ca310476e8d5f038a312c571802918f638e47678c9d065a2ec48b08cf516d6375a4e3c65f1cca1b1464f84c520d20a5c6574f3d9932434462184af1e7945ae631916b138e2f6c56090d6a2d7309486f8bdb18d215e47ee8e3f215e45ac53590ab0e9e377c4e686c52149377e65d858b10ee3afa74ecb8715c63a72855ccbf024e27346e286c50d7a327c73d90ed18f605346404da58d7a39ec61e4dbd983a31a467b511ba23645aa560cc0116ce318c5358b2f18d215e456081531cf632ec8b588b50b16278467d8cad17be31547c58a911452312c2f58c571abe2e0447c8bb91b792b065b38c3c98af040c43b8ebe9ae7221c6d6516b98fe32b462a50d7938642bc88589c521ae21d473d86bd21c239a24e3cc99138e445486c8cdf215e441435e8e7b21ad445686c8cdf0a2e42ba4e3cc1d189929ae53a8a6aa1fb3d646268b99174e30c47a7839b21f943365bf8daa9f070a741198f829ffb29347fe4e5d899a397467a8ae721992c0e5bc9060a00f35748038f0a9f832d647e04d2b93a234aa7fdcb651aba3c2c0118cc0a11317cc844514393aa2ccc1f291431bf529ae5358aeb1ff62c0c7ac86330782318c6348579195a271c63989e7222a31548b585a31ae6315c56090af22a63d845b18b2f046211846d28c99215627546268d1d1bbe3b045fd8a271442344c5eb80d9085a3cdc10d84330472291c640910102d6375c5df8f929e6f036459789d5099a3cdc624816b22e945ae64590aa9f272d8c10d894b2222432c7628c310efa3e4c6e749c7a15629ac4e38aeb1ff62c0c31983c118c631a42bc8cad18aa315c4f39115158242bc6b98da519322f6c68e8ae722d6357c5648b6113d6399c0b580d9223d2b267b08b7f0dc6129c2308a9910ca34c40be831d113e301c71a8499217a036456489df11da2ee46dd4d739ff629ac31983c118c62bac58189e718d215e488a8ac1215e315c6568f591b4a33dc6b98ffb14d618cc1e08c6315d62c0c63485791b4a33dc62b8cad18aa32645ed90ab1442289488e8ffb14d618cc1e08c6315d62c0c4f38c690af2445456090af1a3a42ac6458bd713aa10b465b815321ad32de6ef8ec11e6e32dc5239071075e39ec86b511da23a3d826b9cf3b18e52b0662b8a6b15d63fec58186330782318c6348579195a31546d28c99215627547ac89eb1a3a271c5608d730c660f048558a6b1ff634746d28aeb1606318c6348c990af232b462a8c5717b63d645108a2522b631cc8a68bdb13d644245b38bdd223e25fc657514da23a3d826b9ccf71ae627ac8a68f61094e2f6c8b58d5f00b60fd44ea8c6302d2452443289cb1ad2339c44f9067217d35ce6398d731ec22cbc2c2912717ae3602560cc8b2155456e62b8a6b0f82456a85acb592169315e7fd86330782318c5358aeb160631a42bc89eb13ce315c5608da519322f6c855908f1e8a) (ReplayFast.packedGroup 6 0x40f6058903c9c972e9c5d88e4a9e9334746a48ff91e92347465b915b16222ae46a490af158231546348a6b193a4584400858b15d62ba480e915b15723524535858b200e2b1c5888cb7215e2b0462a8ab914f22a7c54e8f831f7e2e7c679800b2051401e43b8ebea03b407468e8b11193a45844a58aeb15d22d545cf90071f7d40762628af90d6a21dc75f901d0c2a45346c48645143a290c7fa8c4b176217ac7254f49829a32028adcd1d158e2ae45888a6b193a29e42c58aeb15d22a7c54e915b18aa3d2475f8f69203a19b46c78feb17ce19147fa8f771a3a2ae4535858b1d7e2ba45758c9d203a363c8b08801146e45b27bbcd491eee45844008a19146e36227bbcf77112e1b9c3a78ec9161a30b444a8cf30c5e31043de8d69110e10848614f77a2c21b146c04f699a3a3fe47b48c809fd745844a58b55173e3efc2588f0a9ed334748b0894b14d62ae42c58f491d7e456c62a8f691f7e12c45748c9d15d63fac784811117f22fd47bb814d1a913da65888b9f1ed226bc8144f499e922af463491610d8a40227a4c8771a9140264e8897f207e2be27b4cab914d62c447b48c1118592af68ad8c5516222af42af8495192a32d42d190c720122b1c54f8a9d1e9140268148fbe957b2af455d88691b6d3d262c2844b07ca3d228adcd1d157229ac7fc858b22b632048048c1713da1e7475f4c1797ae3ff24f6cab914f22a7c54e89eca013402458885a3157235245358a790b162a7c54e8fb51ef6225460b8c950f7a2724838902693932c4454e8ab914f22a7c7da8f7b174a225463491611b562dfc7ba8c20a0132f5c7fe515b9a3a2ae45888a6b193a29e42c58abd15762a7c54e915b201229ac55c8a790b162a7c54e8877204d40265eb89cd22c21b146c0515b9a92168c0c38a471ffa456c7da8ebf1ef641c444a8c17192a157c6db502793da3afa7dacab914f22a7c54e85170bfa3ed2588cc83196e29ac588902718e631646568ac10af242bc6348bd7139a45843628ab914f2162c54f8a9d1aee36046158c7f161e1b9c75f897f0f062be24facf75184140c65229030983327d460c507f96d6225c83f50279a3a32745758ae9204e27248045027a04e3fd2792c24b1dfd27d64fa87d71f7128be5178a331e492d365d48abf15762dfc5a68db898332b6c76a5009a01232dc8578a6b22c2054c60c8d1d139a2ae47fc91610b162f9c01e8c81199a2d545a48dfb179a28bc7338c4a999b45840a98c3c9833139478a4e6797622b6c868d0d11b3940265638d1d1582315465685791ff22a7c54e90091fe22ea47338c81007a347455c8c6914d632748b088010b162bac5748bd718322f5c5d886751b3a13ec6668887218933368b08801199a352260ccc4b1486361c623901d1d7e25fc35a8af89ccf347455c8cad0af231a463183c1175228245358c9d0b162bac5748e67029a35244ea89451d7e30645d88adb1d821a940038c37196a37643ab8eff1f7e2d847f5913a9833318c1e089f51f7140265b3916102a630f26c7cd1d193a2bac5748d8e9393347464e8aeb15d227247fa9009169230645b38a6b1e6e2b1c65b8a6b22c21b1455c858b153e2a7463484850a9e18bc75f8c211fe242bc4e68d431a0e3d2279bc579195a315479b4c199a3a320c5758ae9193a27247fa8b1118e63164656857918d2306453591611572162c7ef9147090a3afa60cc54f184140268048c8322c2054c61e8c58a01334745758ae9193a27247fa9161162240248b08153187940266398cad0af231a48048f750a9e30824e4cc8314d645841408ab914f2162c54f8a9d139232b42bc8c6918322da45b58c591ef61e2c75f9147202221946104c1999062ae44e48cad0af231a46318cb714d6458410d8a790b162a7c54e8c1922c2054c6874c1998b22b04857900920e2306475f8b5116ea308443285911ef631bc44b91109833347455c8bdf14d632748b083670b1641c475f8c191851409e5b4916102a630f2804ccb7158242bc5ef8a6b22c2086c55c8a790b162a7c54e91471d7e1e2c7bd8b2f1b3245843628ab914f22a7c54e85fd21c23ed28a3cab91a922b0465b90af18d229e454f8a9d228e27b47fec9cd22c21b146c05147922a131457c4d438dce426a838cc6922c20ee47ef8c20939345840a98b1118e62da461e4cb79a3a3fe465b842d19013da62c583371ed13cde5ef916104362ae453c858b153e2a74242862f1d7e3dec5978b671b3233ec79b4f259676054c7838f1516962d140f38f251392384a65bcb11196e41c4639916102a643b2838cd1d20e2350c5ef8ab914d632748b083670b162bac57491471d7e3ff45228bf517f244742428ff49ffb34747fe8a6b1572162c8a38ebf20e232dc64e91611002054c6278b1115d62ba44b78c491afe3fd480482f31efa352464a857919ee002c8134ffd9a3a29ac55c858b228e3afc6a18c9d15d62ba45238c49090a3fd28a3cd1d15d22bac64e901d20e22f5c8a6d161100225bc6b250719a3a32dc64e8b1115d62ba48388a8f0c8a3fd401e8c7304622e9c5f950719a3a2ae45358beb1a8632742c58aeb15d241c47fa914d1a3a2ba45758ab9193a40746a18beb20e23fd48a38a6b1572162c6a484850a9e291c7fe5147996e31548b0894b14f2313c5888a9f153a18bc7bd8ddf19ee00f48a38c72a29b121475f515b95d2)) (q (ReplayFast.packedGroup 6 0x28a46254a61984a3b2c6268c73186230b408b8c950d4a121467e4a19990232245228e249c533b2c60090ae942731547668e3f184a2c348578ecb151a2fcc6394c3995b630e280bca7718aa3b3471f90df139a2754761863d215d3f9e5358ffb1626054c64f8f6310ea330464e8ca31fe231e469387951d6a3f9c5358153193e31e480b8a7714d6054c64f8c9d13c231e41198ebf142638a46448c8119463fec6528ff116263d8c69683c118c631a42bc8cad165a136456d900d09b22ec442f8b1f090a367280bca2918953f9e8658fe702a6327469387951d123224522901720a93f9e6408a4920a63afc7f18fe716962d247128a191c1d29265358c9f18f213645148c4aa0a729dc5358153193e32947b18d2d0782318c6348579195a2cb463c905314d6054c64f8c7915b628a462550539452312c82986a5186e09bc6ec505394ee2ec464f8f631a5a0f046318c690af232948298d9f184a045c825d04b1d9538a653b8a6b1a4e1e540a98c9f1ec621d46608a5b193a328c7fd8d2d0782318c634857918f213347448f031c5228745248a451896320413784d91bb20b6c42f8c41163e402c8298fba94b72d2c52d8f029427054c4fb89e31ec621d466089c316da198c191839b1afa284c5a78a611a39284e7448a1302953fee0a98f6310ea330464e8d270f2a1334744814b16da397467a8fc116ca2dc47fd8d7d1e06280c50889f713f6284e72a8a131c5128460a98f63138621d44e28e68a02f2d2c7144c3989b23b0461c8dd8965b2ea45d38ca7984a31cc7654b1382a63d8c43a8cc11a4e1e545b18b13194e296c7854ca782a63d8c43a8cc1194e2cb45b18d270f2a052c43a8b6d2196405c6be8a5f1caa28447074ca782a6270c7b18d270f2a3ad46aa8ca69627054c4e18f631d6a208447e8ca7938a380a4fccb3b165e3952829c2e31d813fc65358153193e327463c8ff11d7e414c4a28c80a0a7054c8298b39099a32745fa89c513862d845048d27011a1e547b1814b16da2f2c6448a451e0627e4694884d194d3fc64e289c316c2054c7b18eb51fce0a741198e029faf31e47eb4b3995ce328c64e505394d62d84693879502a6327c43a8f631612414c640916318f2251475f515b9a0e42ba7f4ca21144e12ca529ca5114a63fa27a4c2c916d23c1a6dfc84f051636fa71eca231442364a6a5cafb1e9e34b259ac723166a32e255bca6b1586312c6a88bfb18f13cce2118c4515ba37628b8cd3f186134765e58d1c942b2d2c61e501993d640624fcca1513f143ce4e690f29e871b8c7a14d1597962fac68a4f9b94a23e6a6acc24b1ab13aa63e387eb1d512fce1188bf296332fac58c49d193a245c27aecf5d215943ae4eb8b2d21d542465d290909e3b2cfc78e49dd93ba3cca6bec9dd1af93ca654a8f2895172a2c55b4bd9944a2f6257ecafd0b1531e663c858a9d8b3b146a55081922a4202642c9cd1909402e656900aa1532df48544f67951a3d9a760cbb11d813e965be8fa495732ae471e4ea5965e3a92873cb9b21cd2c8e2308b22a0af185482b4fdb81623f6a88ec64522392a7e2c28a9ea1372cd484d50a393a2428a81fc9d1207d30be5268c2ea03f0e3480f4ff596ce30f2581c419160535164e68d449eff29d47bf4fb58dce381a84bd0971b653fde7fb8c009f1b2df41f08f8c9617324c585858aa2c33ff485c8cad18e53ff64f08cad18e6337a6a7ca451a9d29ae53b8a6aa25726bc58f8d9c96232d940c98b089d9338fc6768a991d913f4e5cc8fd2989f09bc6224a798562364a7e3ca8f1f8d2b060c18a8f0c263dba65bcb651e052a764ad8ac89df33be466d8db497872e6c6ab8b210f5636d45c48bc31ab531662728f1497872f0c78a4d1d9a4e1e540a58b6d13f243e47814d2d957234b24e3c9c71a3931b655c89eb053a31b2563cab90c6631b47e68ebe9aa32ae46a84c81990234727b1cf631a392a8655c8aa09bcb2ae46f24ec9958e3b22641cc8318b1379e55c8de69beb2ae46fa4df9957237e273acab91ce9311655c8e3c9bd32ae46f44e37957238da649cab9192533b66768c44993b327468e4aeb89822ae653b8ab8953f27345b1902a95732ae454f8aeb0af232b462a8a9d196e2b048578a79189e2c4467b912b17ae3ff2588cb11173e2bac2bc8cad18aa2b0465b90af157229e454f8a9d22c23ed47bd88951fea002c64a85a31de545865758579195a31545608cb7215e2f5c7fe4ff5a0522c42803cae315d317ac7684aeb9a3a2b1c5758ae9157229ac64e90071fea31a48b08f49196e456c7ba8c21215e318c10d858b153e2a7459c83b910ca164475f8ff118de2c4c5978e5e967334745638b11196e456c2578aeb15d232748038ff518d245847a489d5215e2b0462a8c630c7e2a7c54e8b391a3a2bac5748ab914d632748038ff518d245847a48f751842318c1e08b111ff2162c55f8abb179a0dd462d8c4b109e00a45dc8ed5183228746248c80967337ec59c8b4116922cbc5998ff118462e947648d2316222ae453c8cf29a471ef46d98bbf0c92255458d8c6f0e321d9c6914fd197723f42803cac7157231a48b08f49196e456c7ba8c2113aa42bc5888a79157e2aec54f8a9d174e153c80388370a9e12bc5d38abf15762dfc5a68db91502407442750079fe22cbc6fd8bcd18b633cc427501d992a3bc268dcc951a35) (ReplayFast.packedGroup 6 0x8cc85780d91d7d312653b89f3193e3f841e08c6318d215e46568c9d194a31246398bff1d962c9c60e8c0113a632645ed8ec3029a126464090af19120f9485286bd1cfa41b2691cc9f007a05346404c49962630ea60cca77193e3f841e08c6318d215e46528ac51efe3b0c6268dbd183231245388a731bca32542d184af186930668b08c19007a05346404c4994ee327c7f083c118c63294634857917ce30644fe916098332c4c5b08f0698b70e34522808d12de35fa88fc091223d2aee5b38f06a1f72d9c87d8f06957f349c0468d7e9ff32b7c670505397ce327c64e84cd007a320456f8ce1174607b467a50f9993e00f40a68c809433327c64e8cc900162a545da8fd695d32b8c5d88ae8a0ab327c4c68fd6952b2b7c55a8c9f186e37643388fd71d3a022c76a4ce184de3f146708dd895272a4c54a8b949517396c5af8f63006e10446d38b4316e235046604e9594862dcc6bf8da71d62023274cce991d2a07e42e58a8a982b2b8c5dc8ece93fb327c0148fd6a0b70cdc7eb506d92ee197c5b68f631e163c24836905a9a3b29ac64f8c79193a3f8c6448ebf0f3a3202507c2ef1d7232746448a4512de35fa6ffc29d1fd9273e6be8e549ff725bc6b25017993e3294373874f164d402e5248bb11da932f62538cbc98471dd47548e129fdf2ccc1198fee9fc3327c7b18d2c98d729dc6418fc322c234b463585789ee33dc45354a138cea3f5c5738ccf17f2327c4008a4717ce2f5c58c4d5197f628a46a84f93a15e29d47fb4fb799022bf45fd8c929faf3f5c5354ff194b2332464e4ca9970e1a6c0e48e75175a2ed46544b1394ee29ac0a98c9f193a2c4c52c8cc9194a3d8c69683c118c631a42bc8cad18aa3b347f88c791a4e1e542668875162233d47db916319123afc6408f93142235545968a1308963f8414c8c230e5e42ba509ca6b14ee054c64f8ca51fe2133464e8b131a4e1e545888cf51ec634b41e08c6318d215e46568f93142235545968fb7191232045248c7910ea458c75f8a5919922ebc02c8d5d142629dc5358f9302a6327c64e8b1314b233247db8c8919022b7463c88751ec6458c75f84cd1a4e1e545888cf5175e34b41e08c6318d215e435284fb192a3cac14c900b2171284e6ce82e31426405c5eb8fd89f2729ac53b8153099a327c64e8b131a4e1e545888cf51f6e32246408a4914b2332456e8c7910ea3d8c8b18ebf175e04446528ff11cf63e4c53b8a6b02a6133464f8c9d1626349c3ca8b1119ea3edc6448c81149231e443a8f6322c63afc52c8cc9175e329469683c118c631a42bc8cad18aa3b347f888fd07ca2cb468d8ffb1c7e1cbc8574f939aba41645aa8b491f26273c7058be1208a3c7c2a384fb1bb2367c56b8e9f1daa2f346ff4f9394ee054c5248c9f1ec634b41e08c6318d215e46568c55194a346c7fd8fe798aa3b3471f872f215d3ede5358a7702a6133464f8c9d1626349c3ca8b1119ea04447b18d2d0782318c6348579195a3fc463c8ca5011a2c247e08f0916aa2d8c7db8a7714d62c4c0888d270f2a3c245848b6316aa054c64f8c9d14b233242668b1119ea2ebc7b18d2d0782318c6348579195a3fc463c8ca5011a21d472c8e8913c227cc14e8a051402112c75f8fe7077a38c45f68f9317ce35fc5078a4103ad3f9e6408a4914263f8417182991b3a42e43528c9520153ede508823307ca3afc7db8be7149232041de8d7f148e290c625898d17fe31cc60e8ecb1932300476182f3215d3ede53b8a6b02a6327c64e8b1314b2332463c8a1104663afc1f289e3175e32947b18d2d0782318c6348579195a31547668ff11a363fec71f8fbb215e31346398c311f6e30b4230818b0d4e325460286a5156236743088f2a9ff70b8c6ce800718ba129c6e54d1b93e23ff47fb8f7b215e0b8c68d90909f2731547668d9f0d4a001c64a8c5d1f260b8c87a8c2322c2424485750f596fa43d47aa4f93984a3e4c7654fe194ee2ebc64f8f631a5a0f046318c690af232b46528a491426411c1718fe0962729dc5358153193e3d8c69683c118c631a42bc8cad1fe231e464e8ca51a4e1e5443a8ca319822c4c7fd8b2d1fce2f8452f8fc11a3a054c7b1887519823f9c5328a5f193a349c3ca814b16da27f453b8a6b1a4e1e540a98c9f1ec621d46608fe714be3f045328ca51fe22c4c69683c118c631a42bc8cad1ff62cb464e8ca318aa3b3463c808d13c220f47f68c1508963afc82a8a7717c231a42bc8ca505c628645f3896f1afd415671f8c25161a42bc7658a8d17e631ca4feca1113f627f47849055168e43e268ecc811492347453581531492327c63c80c320a63afa68eca111fda0a742258a131d7e0b8c50cca19215e298485c8a8d0dc64122530ccad189a31cc6189091022e32543528cfc943332b462a8c011f163b2c6268c731862045c67e800718ba22547aa4fe782a6327c7b188751982327469387951d6a3f9c508883d14b6286453b8a6b1fce28440a98c9f1ec634b41e08c6318d215e46568ca51fe22c4c7fd8b2d193a328c63c8a61053a112c75f8a1305c609bc61c8a29189529865358a7702a63fec5248c9f193a328c69387951ec621d47f38a11194a3fc45898d2d0782318c6348579195a2cb463c90cb1fda458c75f8a6114d6054c64f8c7910ea3d8c69387951fda458c75f8ffb193a328c171826f1872))))) (q (q (q (q (ReplayFast.packedGroup 6 0x345a4f4cde117422df479386951a7133e66f08c9f194a307469b8c4d173e3dfc66f8cf9220627a460c8c9500163ecc88a90e100b23a9c5948c430496319a7d9ca771bc2358486f4c199a6e443c6f0ca7714d6327c63c8c9d1bc22bfc60c8fb31fc6322475f89451901306653b8c9f194a378489e90af14ee378457f8c99183234dc5898c3a98f72e040788f66983329dc64f8fe10782318c6528c19153231ec3b482311baa00444fe8c1121553ca67948b949bc329dc60c8fe10782318c6348ec319f233dc6f08a771fc20f046318ec317b62a6464f8c9d194a270c7f18cbb22360a747f681451cc6399466390571fc20f04631814d1d85415e6409057098a32ba6f0ca6b193e31e443b8ebe938f1b8c8574e998cea3f5a834cc9f0fae3f5a65dcfe10782318c7618c01197612c44e689f120d23a645eb8fd89d3312c44e689f120d232747f189c513863d8c72984931e1222c45eb8d7a997712648575093948a19148498e269f4b300485787691f4939f62648ffa9f4b30046128fa5215d41a664e8fe3138a270c7b186bd20d239f46ff507b96fa41ec8634cf99fc20f046318ec3093229ac7f083c118c63b0c67c85eb15c62a4454c8c9f18f2329465d8f1316fa3a6464f8ca5153230746268cdf21b242bc4e6915b193e329486c90af183a313454c8fe10782318c7618cdf17b6270c32f8e63198e271a74ccebf0e963a6478c4cf9993e3f5a65dca77193e329486c90af139a30746268cdf1fc20f047b18bc119f232ea60cca77193e32947f083c118c631a460c89f31bc229ac53b8c1907ea327c7f083c118c631e464e84cd1892168c4fe84af186a1a9c1b28c9518821ef45078aa913fa168c2578c3506ca334c35383f5193e0c841d28b9921922f1c7398b8b1fae41b464f8fd7193a13343228cf5022e332457088331da141b66408adb10663b42554caa9094e2e947398cc51fae3afc7f1906d14ee3f841e08c630bd6042480e506da0da2b6c7678b930eba36ca836cc810c8a33d4574862f20392aa65078c19189227f42d184af186a325435283650d4e2e145398c9f193a13345548feb20da29dc7f083c118c6363c0a68ec31f6610b4858506d9902191467a8ba720da3fc45d68baf172a3ba42a78d9ca0db3f841e08c63193e41b47618ae91fad41b653b8a6b099a327c64e8b3917ea32244f98ca518f2326489e8fb3183a3c4c8588c4d165e2c9c83689d320be030c06c8ebe9bc32bfc6de8cf7197e2f6c7618c4d164e274c6f08c4306420e9473590af200e2ffc691cfe1078213946918f151a4e01648524fa9912a3ea2803cb990652327c4fe91070d4e0d9466990c91fae2e2c8034e6b9fc20f0463184991d853ebe5cd8fae9bc33f841e08c631d8637845ed50d3951e42ca63ac08918e9378664f8ca51bc23c4c8698e6b13fa2ffc69f88751a4e3ad40468879229939ae7358de121a617ac57189f3193e32946268b271666274c7f083c1193a13346148bff0b4612bc7258c35093233d43538c41215e33ac60a8a9717ea357c6a782691c9e23fa735c14d190130a68858499215d434e64f8fd6a10312bc61a4de1993e37845f389fd17fe449443a8d271d6a023443c914d1fad37865358fe10782327c63c89c31ec637842d18bff1a46449443a8d271cc60234663814d0932131443b8c81215e32bc8408ebe9bc3327c7eb84a702d20fd47f083c11bc200dc2f58ae3094e05a41fa8fe1078232742668ceb15d23b445fa8cf516ae2e445c98bb916be10446af90d302d23f841e08c9f1ce643745e7877d195e354c43584d118520f2c7358d231f5a2ffa614cc290ce6053464050d3913e2fc26f0c6a71bc22f3c091877d195e354c43581a321a600dc69f8d231c35434e8698bfea29b2f9c64f8c9d1ec6133433a87d719ea32045458d4f0b52330270dce891c3540767618d31203934764768ed0941f306462489fd0b4612bc61a86a7193e283c68e8ceb1fad347668e89f3193e32742668bf5029a3204522914d139e2ba47eb49cf993a133467a89cf196d283e53b8c19189227cc64f8ca51fc20f046318c79193a13347618c99227a30746268b2720da283c62489fd0b4612bc61a8c950f7a0d946698c9f193a32942668b5516c62d945ac8f1319ea310c253862f0642425a507ca0f14ee327c59c811113e632947f083c118c63b0c64c8c1d189a2c9c59989d318f244f483689fd0b4612bc61a86a7193a41745f08d051cba32248238c809a0b29dc64f8c79194a3f841e08c631d8644f44f98c99183a3134593906d167235743ca8eb105de3ae4599811113a641745f08493028a34144fe85a3095e30d43538b6d167632742668f6919ea411c6408bd71ff5283e5fa8d8f1f663c2c8588a0f085a32027f5ca771fc20f046318c690af2327c6528b6316b2412e8258c2499d72b942f58cea9b1f29ac64f8c79193a3f8c6448ebf128a32027b4ca6b193e2ce47f083c118f23da45ab8b7516e6357c62588ed15c23b424e7c4cd193a33d45fa8b7116ca39745b689ce9ed339546d3892d1af945365b6811d03223e0c6bf49cf967627144e18f63028a124c3ca8e691d622ccc54589ce9f072cec4e289c31ec6180447f8e6913a634a280ecfb321613ebe1948321094e2a3c3718faf1f8d36e619091311712439a7d7cf430d362e247d74b4d894e372a836ca6b07ca) (ReplayFast.packedGroup 6 0x35fc52181691896338c6dc8ecf229a30c2508cc3d19f13e7e67c8de1193e2f9c01e8a1919013b8653b8bf713e62a6467c90af1dc23e7c85c8a11189a448c7af505394ee133464f8c9d17ea33246888de1174233e47f083c118c6329489e8ec320a63c1c6938c5b190241a47fc4bf794ee344467c8de1193e3f841e08c6318d215e46568c55193a32942668bf7180244f47fb8ecb1d8631347d986951f1a33245fa90531a163c1c7f083c118c63b0c6f08cf920a6327c6938c5b029a32025fbcd11215e3f841e08c6317ee3b0c5ed89cd1a4633e2685ca7719f237847f083c118c631a42bc8c9d099a2da45ad8cf518620ca432481171ab13e7e4e68b3b143e2ccc3738dc51b023e7c3ba8e4d1a16393a5fbca7719f2378464f8ca51ec6326456290ef183a2df4626901717ee310c0b490e49a2329dc67c8fe10782318c64f8ca51ec6344453b8b3b193e32947f083c118c631a42bc8cad18aa3b3454c911314ee27cc54c8cf9138a327c7f083c118c631a42bc8cad18aa32944e18f631cfe29dc5978de1030627cc67c8fe10782318c64e84cd13a6442c04490b11d4a3b0c7078be101862fd457290151fc20f046318ec319f22cbc04890f921f5405667a8ba3208a405273fcf8b1c0a42bc44b8ea4a2273c4c5868e3f1932287c4e98b33215e1b9c891814b1a4e393c72680591b8a36043ba8d0a9a2345ac7618c99227a437c60e90af16ce31344e68ee122b6337a685cea91a51448e7f083c118c63b0c67c90f918b133e653b8a6b1bc2327c7f083c118c631a42bc8cad18f2327465284cd19f22a644f9912316aa2e845cf8ba318e633d47658b27180230945998d0b215e2a5c6888a771a163f841e08c631bc2448c5cf8bff183a32647618bdb174233e40c18efd0d2a444c1ab4d119d7e02446888d989a1729dc5358fe10782318c64f8de122462e7c5ff8c1d19323b0c63c8d0b14ee133464f8c9d1bc2448c5d18cf51fc20f046318b9f17fe307464c8ec319f218f464089f3194a31a42bc8cad18e62c9c4e98ba11d96309404490031cfd342e1798ebea24729dc5358cf91532378464f8fe10782318c6348579195a315463c8ca522463afc6858cd90112225c85c8f8b22a1336653b8a6b1a16327c63c91231d7e336467c8a991bc232947f083c118c631a42bc8cad18aa3b345868c251c7e1b9c7659151a2a242ba685cd0b001632546f0910f14d629dc68583571cde26bc58f8d570016302c34a9043193e31e48918ebf19b2378467c818313e63f841e08c6318d215e46568ca518e62ffc7658b271802309463e911114ee29f453d8c9f183a32645ed8b331fc20f0464e84cd1a222a1453b8fe10782318c6348579193e32742668b6b16ba33d46188bc7022e33247eb867519d52a166cc8bdf0122040c67a8d5f1766367433a8fd6a22312648574c7d94d629dc64f8b3318fa340c63c8ebf1fc20f046318c690af232742668fc7215e34448888a8506523f5c6188b5d1b322f7c0488b2b19e9444653b8c1d193237840c183f51fc20f046318c690af23274266911116d62d7467a8c31074a35646f682b9022e43a477a4b2b8cea17ac6d6511197b644446eb8d53177e1df46f14d119666274c50f8b3b116a16ac3848d111656393c6c08dc51d521dd47414d0b9bc233e40c18d0a9cff2dac0488b2f0c8a366445a85ab1d0239fc75d8b2b1cfa34ec6e08b731e21410e53b8de119f2060c7f083c118c63b0c64c8d37208632540058efea087443c6f0512394ee378467c91231bc233e40c18c670016325465a83570d2a33641fa8fe10782318c64f8c9d17b63b0c17991130b463bcc53d904308f6332457284471e422ed47eb51239932448c69b511394ee3f846f08cf903060fd48898d5313e62a6464f83c118c631a42bc8cad194a31cc5ff8ecb164e300461289d3166642bc54b8c851b8e0e946188b5d222216ac6889116990b3274266847b19922b942239045190a33d42d58e5e99b329dc5358de119f2327c7f083c118c631a42bc8cad18f233646b18c7317fe26bc60e8b21193241945a68ebea0cb41945358fe10782318c7618de11ac626bc590800b19ca327c63c8c9d222a33246518a95169a3afa832cfe10782318c7618bdb13e6327c6528b271666274c7658c011bc2358c4d78b2119ca2f8c7f083c1093205a466890af1e36357c80b8bdf05be41946c84a959bc2327c64e84cd1166135467a8c81175e292454a511594d6378464f8c79193a1334573847b17ea3afc4c4838d222a33d267cca7714d6378464f8fe10782318c6348579195a31e46528cf919323b0c60c8de11dba32548874edd801640a46f04c19a2c231cc5ff8ecb19be300460c8ebf1dba29dc7f083c118c63b0c5ed8de1179631a42bc8c9f193a32947b184cd17822cbc68b80f521261da47f083c118c63b0c548800b1a0616046ea5093a09a424c6188b55174613c43b38cf50122365c2018d790cd232ba849cd391bc13b766128ba11f6626bc59090f50c5e29dc7f083c118c63b0c7d98de1174226bc59090f517be2a445be86951e4e2f842668c9d1f1a2fd46648bdb1dba357c634857919ea26248498b5f186205a4898509396f23f841e08c631d86378464f9093190241a47fc5115990229247fc4fb39ac2378260cca7718022a446f08bcb193e3f841e08ca51ec61d2c4f48c2505e6)) (q (ReplayFast.packedGroup 6 0x346c7f382e31b3a001c62e90511a6231cc7144c2f993a37842668f0b1e1230bc0888b3917e9418e6f08f63126208cc8314b4f8d3600446698b211b7134d63718769151a375274acba31f893a9e67b8f12a1bf2e7c56e8337185a3254620800b05b63bfc688c7571bb1299e6e08a671b1934567f083c118c631a42bc8c9f194a2e845cb904a9baf327c59c84cd193a312c67a8dd71bc2291c68a8d11194a437c64f8b39099a32746258cf51bae31e46048ebf1bc2291c1de85a91afe023475888ff0c0234546888fe10782318c63485791d4e287c16c8e951b4e34d463a8b5716ea2b846af881d169e36f46188da716ae3cac34a904c969f23b440e8ae116722d3c5ff89fd1ed23b5425786a71b7e2e3c7d04ea79672133464e8c4b19ea30246f08a47077a16a46bf860113863d8c4e28e6912220b6475350df97b6326457f8c431a6e2e5c679800b20512dce5b983751679375e6f08a47077a16a46bf808d1d622a2c3004ea797a22ce42d48de1148e35fc0468eb11d5a3a9c75c8b011b4e34d47168b7507b6281c5028dd71b9130266f08a4716720ef42668c9d189633d42d48d7f0c02270c7b18c091672133464e8c4b19ea378449889d713c2287c52383bd0b5235fc0468eb10c0223fc5998f831c9e0b6488e82cd023a35d2604c9c51cd224442f982d91ae92d3e5a782d91b4d312e6888c9f167237845238d151b4a312c5d78c791d3230245e690df077a37845238c9f18f232944e18f6317be121453c8ebf17b6168483b908d1932180478989c5139633ec67c8d98a1bf3674352837518ea2b8476a4c099d322ebc6f08a47193e2ce463c8ca518122e9c8858d9d090a29e475f8bdb0b4241dc64c88ff1e2627545978e4c9813327c59c83bd1fc20f046318c690af232b46528c731d96302461249e99bc2327c6528d851b3624c42f98b26a2d7270c7b180f519f136967f083c118c62e8c5d38dbd17fd33e60448e68a2171a9464a8e991f0129e66f08a471fc20f0464f8c7917be12142a786531d7e357c6a984d50b4241dc24180ed1d7229e2604cb2f1bc227545238e8d0b122f5c6234e99993e3a62625cc9f1d3234445d48baf0c5e36743528c95167237845238d151fc20f046318c4b000e32d46b04c4b9b7a3e045ff4d1582223452535ca6b179a2ea45d78de1193e31e41ba8c4b15c218bc33a90d094ef29dc6044ac594ee2b1265fca77197d36f653b8dbca06729dc819513d94ee44f2679ca7719e543be53b90ee964b2c945354d4994ee352275fcebf14d531a653b8c689be729dc6f94cef94ee33ba71dca771c753a7e53b8e9e98eb312c5354c9994ee326257fca7715fd435e5358de1193e31e45e683751b76435c6254d119bc2291c59c83bd1a222f5c6234d11811a349c7834de194d6327c63c8de11a223afc63a818322163bf416b869519f22b945da8fd699f329ac67c8c9f18f2344475f8c7522161e74640803d13e632742668bf516de29146d2808d1f06349c0f38f149b4b29ac64f8c791a223afc63a910b0f3a32042668c9d17ea291467c803d17ae25bc6234ae595ca3caa63aca7717ae31d464f8cf91bc232947f083c118c636945358a7718ea378464f8c791a223afc67c8a7314e23f841e08ca51ec60b5c8b58d610d2a38dc54889e89b4b3b0c64c913d158a43bc60e90af189a27345938c2b1b4a2d9c5ad90df18862df489f510b9fc20f046318ec322153fee0c18efca21729ac53b8c9f193230746268c75194a44f48578de118f2344475f8cf91532060c85c8efd221626bc7898b21169931d65358c9f18f2344406c8ebea247339441f8f1a9a233444693912319f2327c01e8c75190141e660e8c4d164d344664f8d1119f241e401e842d190141e6891808d193e3d8c43a8c75190241e45eb8ffaa24733e455d9125224629dc5fb8d111bc2327c6528c99158a437c62186e316fa439263ac42d1a212fde53b8d1119f23f841e08c63193e3d8c5fb8c991d8618f4640803d224621d46939079011a2f5c7fd4bf797ee27cc67c8c9f194a3d8c60e8f13189a2cbc5938a1f13a631d40448ea51c1e0b7c0618e1d1d12310c1d28de1193e33e46528bf71e2627cc60e8c4d164e287c4e98c7501123a945978e0f05be3d8c0618e1d1d12310c82689af163e355c65a8329172e133464e8bf517c22d9c0c18b3b1ab62e2c59f8e7b172e327c64e84cd17be024467a8f211b3a2b2c7eb4e7b9b3222d473d8a151d093a265b38b2f167634fc88c82b502963ad47448e410b563c446eb8d99146a28cc0f8840713f238542fb82c11c612fde6f081831a221da464f86e3094e358c78d8ce31ede002c55886f50f763b547eb4d1194ee33e46f08c9f194a32742668d1117422fdc4f98183094e358c34a89af196a355c5908ee116922da45ad8cf5216229dc6f084cd193a33e47708b6919ea2d6c6888bf7094e2e847f083c118c631a42bc9065189a18bc62f50b1993242c460e8c43139a31341948d5b164e405c6ac8b8b1712045c6da8cc91fae05445708ecf20fa4112770ca7714d634446f08bf71ac63f841e08c63193e3294770913d1d86414c5738f9f00162ce454a8c011d9631345728c690af232b462a8a991f162ccc4e989af1642355c65a84a718f2284443a814b1a4e3ad4726808d10f22f348a68fe10782318c7618de120d228628a6cc81077a) (ReplayFast.packedGroup 6 0x270c7b18dff20c6394a80cce5d149232746e58fe31ffa27146f089c31ec613345f0862b0f6a24c45fa8e571ca62b7482381110be637fc14e90190a8e13ec0a28bdf19fa2fb46ba8be91bb1397664e8dcb1fc63ff44e28de113863d8c2668cf51cba3a2c82a8e53107a3dac3158e570be635ea7b5cdcb193a3f8c2668cf5138a397441e8e8b1ffa3dac2f98d7b8aa60b647184f6b993a37847b18b391ed6395a82acdcb1ffa37844eb893104662ccc7274c8998ba2d326e5cc9f18f23afc6e58c9f193a32244a28c809c8f391c7248fe1078232746f084cd17662ebc6af8bf5001a2cdc7cd4ddb85323c7a6e5cc9f18f23afc64f8dcb128a32025ecce471c9232e42688bd91bb538664768ed49cbb133464e8cf516ca3ff46f089c31ec639745888f0b107a395c7298a4d16e227ec7284dcb9ffa32746f089c31ec613345238dcb0b123ae47458e1920aa372c2c48e8b1f8237845238ffd16da327c7f083c118c631a42bc8cad194a2cec4ea8d7b1a5230bc5898b61007a459c7814c2f98e62ffc6178ecb186227846aa8c01161e30945ce8649090a42bc5be8db51afa1ef2617cdcb0b123a2c4e28c2f1ffa2cec6f08a4716da275469490551412270c4e28f631ca627ec5998de113aa291c7f083c118c631a42bc8cad193a13345a58b611ca231cc5fa8fbb14d63a32504c11d1e05386667a8e5d162220f472b8b711c4a17144e28e529afb340c69a4c2f9ffa270c7b18c2ea0ab372c2c48e8b1ffa270c7b189c5185e372c2c48d7b1676271482a8ba7178a3a2c6f08a471ffa270c7b18d7d14e629c482a8ba713e6355470c82e31412001c62e90f51541386664f8ca51fc20f046318c690af232b462a8ecd1ef638fc8578a8d17e535f67298b331afa27144e18f631ca627ec82a8c9d099a2d2c7288bf5175e38626bec8fd0c02327c2c48e8b1f8235f47fe8b6d1fc20f046318c690af232b462a8c9d194a3c0c5848e551792328c5ab8e291a3530be7f68c2f1ca535ee7fe8b3b1bc2291c5b689d51a5227144e18f63030e35ec1f2844b1ca535ee7458e871af614ec7844dcb9bc2291c4b78bd71b1129e67f083c1193a37842668b5717662ebc6af8bf50832394270ccba7090a442c6ce4ffd993e32746f088ff1ffa32045238c891c322f9c4b78d7e9c33124c64f8c9d1ffa32046448fc11c3229e46528fe10782318c6348579195a31547668c791b9627cc6aa883d1bfe3fb4225904b1e063afc5b08feb05c628240038c5d21ea3f841e08c6318d215e46568c5501b23e4a7f5cb0d184a38fc7f58ecb215e0ca463982310ed22a346024dcb8926327c64e8ffd190232246f08fe10782318c6348579195a315453c89c5194a270c7b189ef1c022cec4ea8dcb11fe327c7fe8c811fc20f046318a79194a2c9c6268c1d193231a42bc8cad1bc23274644900117b632bc2498fc11862275459d89c3138a3d8c70089ef0c9236c46fb8d2f1e05372e7ad8b631b623c0a504c2e3193e36745d88fd69ffb38645248a79138a2c4c5b68c9d1bc2270c7b184cd1ffa28245b08dcb022220f459c8e0117ea27545268e83129a3c126e5cffd16c2124c6e58f029c3329e44e284931bc2270c7b18e5d107a27bc7008b3b13aa36c2825cfe10782318c6348579193e32945d48b9d2095372e64f8c79193a3f8c4a28ebe9ffb3ff464f8fe10782318c6348579195a29e44e2849316da31e46528de113863d8c6e58b631aaa2c9c4f78e051c0239a459d89d5165e313463989dd18622e646168e19192a2d5c3528db120b239740b589f69b97327c63c8dcb22ba251475f49f79b3a121475f4db196da37847b18111023a36c470f515d94f227142498c9d1bc2270c7b18fe31bfe3c2c78489ef169604448ae4dcb9ffa29e42498c9f1fc20f046318c690af232b462a8c79193a32946e589451d7e3f8c6ff8f39164e3d6c8578c4d18e629c45398c31174a30b464a8fb1162e379272ecc9d099a33d472e8cb69b97327c7f083c118c631a42bc8cad18aa31e4652844b09622c9c7ad8ebf189a31cc6188ba5185a192464a87bd1b953ff664f849318f242d44a28ebe94f329e464f8c9d1912320463c8fe3128a3afa53cc9f111fe124c5898c9f1fc20f046318c690af232b462a8c79193a32942668fc120c63afc61788fd07ca29e47818b0917922ce46518bf51ffa29e44fb89fb13c62db464e8de1099a38a467a8b7120c23cc459d8e8e9ffb3dfc7c98f7b1ffa327c6a7872f19013ff667a82e31ffa3f841e08c6318d215e45e2905514c13ff661e8ffc9c5311ec1f289e11fc20f046318c690af238a46268fe7186138a664f8ca51d963eec60082e3215e129c5764fe787ca23f464f8ca51fc20f046318c690af232b462a8ecd022e3f9c1718e99169a38a467e4fe79c7e03648574aed88c22bb46984a7987ca23f44f889e11fc20f046318c690af2327c64e8ca5099a2d545b28b6119ea29e42668c9f193a2d9467a8b6116aa0f9447e8de116723f9c6408a47077a2f5c6c44a79999229e47658cdf1f76300423d82e3215e11846989153094e227c5ff8dc712f230c253ccc9f1fc20f046318c690af232b462a8ca5189a31cc6189055022e29e43528c951ed23e4c8488f7a94f3121467e4f6992f2001c73b818b074a2f1a714cc5d000d3f9e5d78c9f1fc20f046318c690af232b462a8ca51492))) (q (q (ReplayFast.packedGroup 6 0x3b2c6188c25114a19245be8ef89b7f391c814800b1913327c6528cf29a4f02346938d0e9c8f328c5bb8de1148e372c7f083c118c632742668dbd167627547238cf50c8a2f4464484cd193a391c67a86451bc2372c4ea8b3b1fc20f046318c6919ee328c5238dbf16aa2e646eb8c4317ea2dbc6948e2d0c0202347588a8a9b7f372c57f8fe10782318c2668c9f193a391c67a8645194a36f46268ecb1bc2275459d8bdb18d233dc6518c7916ee3afc5238dbf13fa12bc64f8ca516d62d7c7898c430c92062c7788c950f7a33126dfcdd717ea2dbc6948e2d0c0202347588fe1078237845b88e5117c210642e28d5f161e2e044fe84af193e3f5c4768bb9151636fc6218c95157d32265ff8b691bae2fd45b78b711a52394420c8e2d011a349c7568eb11576369c6e086191b9138b652382c11afd2afe0c58ef09c8f372c57f8bdb1fc20f046318c6919ee391c55f8c9f1b963f841e08c631b7a31346348cf718f22ddc75f8ca5000e2d6c2428e2d191237846518a471576349c0468bd71b0d32267898ba918ba322255fcc9f18f22ddc75f8ca31bc2291c6e58ca5090a3a646ce8ba91b4a3c4c01e8abb12de2afa5adc03d1c59322664490f51efd3fc65f384851b39312e6e58b551b4a00f46254ca3993e31e45bb8ebf1b963f841e08c63193a13346518ff10b5233d45d78b5b17ce00f46d28eb91b7a2ffc242910b1b392d6e6518ff11bae133464f8c9d0b5233d463c8b771d7e372c5ad8a131eae38b275ccdcb1b4a2ebc7ab84851b39284e74c8ff11bae2d545d784851b393d5e0038cb51ead2d6e5aa8b5b16ce2ebc7f083c118c631a464f8ca51bc2284c2428d9d000e317475c8cf718863c4c32481691ad13ae60038cb51a71328e7b18c9f1cae32746518c7916ee3afc6e58a2918ea3ae401e8c9f193a328c63c8b771d7e372c7b18e57145231d475c896f1bc2291c8768d27011a2f5c6234e87996a3a52716cfe10782318c6de910b17fd3ae62668c9d0ce633d45d88fe10782318c6d28e99090a36743528007192a32d47e28dbd185a2ffa5bbcf6316ee13541c68e5696ef37842d08b771ec618ac72b89c3138a24c472983bd148e41dc2f98eb9122238b415884cd193a2fd474380f51b3630244e189c51ec637844988e5301ea16843158e57148e41dc3008e59168e2d143218d290eea4222604ca3918113a1e6f085a1138627147b18b771262394c523862b1cae41dc2c48e871cb2275c4e289c31ec644847ec49d793e6133464e8bf5175a120c5f08dcb1fc20f044eb8bdb1abe2edc7b649d79bc216847b18c9f0c56395c4e189c51262394c52390771cb2162474389f317c2329464c8ac5183a313476589d71f493db664f8ca51fc20f046318c690af232b462a8ecd1eda3e4c8578b811c7e32fc5d0886502d23344824817d155e43947944f6d9fc20f046318c69193e32947b6858114e629c464f8ca51fc20f046318c690af232b462a8ecd1ece2c3471b8ba102fa33427b6cdbd19ee31347b68ecb1f493d9e2c08b810ed23d9a4ebd0171fb139664ea8de096ef37842d08a471ec62ddc72b90770b1227144e18e591ca6275c6998de1138627147b18e591ca6287c2d08a4716ee395c83b8f83138627147b18e591ca637844eb85a1148e2ddc72b90770c020ef47228e431cca460c51f8747023a35d28c1cc87191608e2732c9c3138a3d8c72c8e53011237842d08a4716ee395c83b8eb90c0239941de91830b12133464e8bf51c86372c5008c870e8e362c29d8e2d05b216ec51c8dd721da3a42500cde1148e168472289c3138a3d8c72c8e5313ae322c11c4d33966634ca72ccde10b42291c7b18b771cae41dc75c82b10c02399472c83bd1c8a390c4e189110be6360c7168a01148228fc6c581d7190e322c506823896ef2ddc6f085a1148e39444b78d890b122d448318de113aa13dc74650639bc216845238e5112de362475c82b1011a3ab43008b7916e2390c4e19063140a39944e2903d052e0c046c1916b1b99418e6438c8b20c52dde6f08a471ca22d2c5bb8f630b4225bc8c18c071bc216845238e5116ee25bc6c48eb9056218047328e81193e31e463a84cd193a2dc467a8b7916ae2d4452b8e431b9627144e18f6317ce00f451d8da51c16394c7ed8c8720c628145ef8d9d15d213ea603cd191b123ae41588e81099a32745b88cf516f22d5c5a88a571b9627144e18e531d32382a68cc4e51a3128166c28a051b25418e72289d50471382e6d28c9f18f231d45f28e451c863f841e08de1138627c44eb8e0b0112418c6438c0717be364c40b86531fc5301e6ce86a5000e13ec65a8c071c6a415464f8fe10782318c6348ca51bc23f444ef83e9179a36ec5bf8cf11d4d41566af8bdb1932442c69b5063993e31e463a8e45194a3f841e08c6318d2378411c84b315c62f3476a800b0d4a36743178f131a7233da7f1c54f1d89372e64f8c9d1bc2372c7f1906305de415480c8dcb1ffa27146f089c31ec6393c745809d0f2a3ab480c8e5d17de32746e58fe31ffa39147218de113863d8c41e829d1606372c14e809d203232747f185f317ae360a581ce57160641845a88f6b08860a5c5038c8717ae361479f84f71faa373279fcc8b1e7d3dae80c8c9d1b963f8c5eb8d829c9f394c4eb82331666393a82aceb9190225bc8b65063993a372c7f18ffd138a) (ReplayFast.packedGroup 6 0x52c36189771a1e34dc88f8c9f16ee2514640511f9d7e447c7898ba51a212d0664f8b77190241a464f8b77190231e46f08e51149631d456e8b411bb219c43ab8bd9128a327c63c8b7719022b745a08dd90eae37846458e51149631d45da8c6b008a3c847738d6a97b32ed45c38bad16623cac34a8efc96632a9471c86951df931ae65a8efc9683327c5bb8c8118f237847288a4b18ea2ed456e85471da22f347738c9f18f237847288a4b18ea2ed45bb8c8115ba151c7958be105b632d459c82d91fc20f045a08bdb1abe31ac6f088b3105a2c043618e49202131ae75f82991ff62dd464f8fe10782318c6348579195a315465290291ac231ac7bd8d0f16622f640a54b41993e31e46f08e51149631d45da8b7719022b742a38f2b05b632d459c8c99183a437c5ff8d0f02962d0464f8ca505323fec5624b419d7e35845a04e51993e31e46f08e5116e631d47308e4916723f841e08eb51d7e404472d8ba1168232645ed8ee71abd396e7288e491bc2327c63c8eb51d7e40445b98c75176a2ddc6408e6115ba2ce47f083c11cb6344c4768d5f17b6326460e8eb1029a2ed456e8c9f194a3c4c0b48d6100161a544d78ed51c6a3cac59086f511da3d546b54ee7976a2e1c64f8b7719022b745d69069029a23b476a8ed11da635b478f8547010a376421686711dce37ba5a0cc9f194a30747898eb1989a3ac2689ced51da2002c2a38d129cb7327c5bb906919013ad664f8b77128a3202730ce51193e2ddc6408add1b963f841e08c6318d231e46f08dbd19ee2bfc6268bdb20d2329c5b98c75176e2a0e4a28ebe976f392464f8b391fc20f046528de12022357c5db8eb11e2605a443288ed1ada0c740648dad15063982758c8b3138a37844e18f631d61329e64f8b391fc20f046318dcb15fe2f6c6de8c4d194a31a467b8b771902271463c8de113863d8c5c78b91194e2d545c88b8f193e2ddc6408b391fc20f046318dcb15fe41a46f089d517b631a467b8dbd15ba31e45cd8ba518862ffc49688c1224a21d475a8e5b10f235045a18b4114ce369c5ef88b31d7e455c7268d5f103a435a653cf13194e3afc4598eb1a23e02441e58eb122d61d8c87589e91ca61ed47cc4ca7965e41a456e8de113aa3f841e091571c9a357c40e83b921ad394664f8b391b963f841e08c6318d231e4652814b0d86394475f911f194e34546de8cf71e262e6c5d28c43224a2ffa653cc9f16721b0c63c8e511d7e447c4bb814b1a1e344268acc9f1fc20f046318c690af232b46528d15173e2e848928ca69a23327c5bb8c8120d22b746e58ca51fc20f046318c690af232b462a8ecd1a22300465f8e3f1d962a746394d11993e2ddc6408f5717b6372c7f083c118c637846888c9f16ee32047f083c118c631a42bc8cad194a312c6128ecb18e6437c7eb4d119b7a313468850179bc2372c4ea8fe10782318c6de8c4d1152405c6c04b19993e2ddc6408fe1078234446f04c4b993e2ddc64090691eae2f6c56e8fe10782318c6348579195a378454e8c731a2310b403090af195e405c81f4a9d953a3254620800b05b6344477f511f9166447a7abcc9f16ee32046e58c9915fe34dc86f8fd69ca3327c5bb894519012dde64e8de1099a291c5bb88ff1ca22ce47ab8de11ca22ce45238b7711fe312c5eb8b189eaf33d43229174989739446258baf193e2ce463c8f5709aa3afc5ad8ff09eaf394459c83bd16ee23fc6f08a4717ae36225adcdcb1eae2d6a728cb7711fe378464f8c79193a13345fa8e510ce619146514e5199ea394464f8c9d19922ddc0a58dcb194a3a6464e8cc916ee23fc6f08a471b963f841e08bdb17ae25fc65786b5188e00f46d28e47000e3a1c5ad4e9999322bfc5d18d39135e2c8474c803d157644947898c4305c622945e190f515893a665d18e991679394675f85a112de3432723cc9f1fe22ec47eb4ca396ee23fc6f08a4712de35fa59ecc9916792dde64f8c79193a13345bb8ebf1946391c7288be7007a191467a8ba31d72332472b84cd193a191467a8de1148e2f6c53c8db69caf326459e4e51899a327c64e8e511ec6395c77c8cf518f22ddc75f8a131c8d2cf669b8c2d192a002c8144a139eae284a728ce47099a327c64e8ef919ea31e45bb8ebf14ae33247288b571b6d39466f08a471ca20dd459e4e51899a327c64e8ef919ea31e463a8bb11bc2291c6518e5117c2295c6648e4717462ddc75f84851a7a3f126dbcba3090a3a646ce8e87000d34f65d189af18162c7c4398d3d15e636da77ccca31bc2291c7bc8c9f18f22ddc75f8e47194637845238c9d099a3be464f8c7916ee3afc7238fe10782318c6348579195a327465284cd1bae271464e8de113863d8c52b84190b8a33247298d271b82327c63c8b771d7e391c5aa8b6b16be36fc81b90291912002a81bcc9f1fc20f046318c690af232b46528c731a6e3b2c64c9037184937066518de108322dc45b7808d1d6218045bb8da71b82186454589c5011a3cb475689f917a237226ebcbf51bae2d545b58b6916be317c8148c890015317e6398bff1d9630c461286490f16317a77ccef917ea375c5aa8d29205232240054d29993e3f841e08c6318d215e46568ca516d62da45af8c7317fe3b2c6188c250c921e2c62f4ef996e239426dfce47193e27cc7f083c118c631a42bc8cad194a36fc6398bff22c2)) (q (ReplayFast.packedGroup 6 0x3f844a58c81199e2ff45738afd17f23afc0888b1120b22bec6128baf05c6129c3718d3102fa227c62e8f2b15aa2b2c6f94fe59fc220047f24a5394a6327287ecc9d16aa43f2801d003193932ae6558c9c9e9b3d3464e4f4f9e9e3272807c089201d2cf65cb8f24997f2d9478549c79e72271c7ad4eed9fc21b1453a8ecb19be30047768c24992f05a48984ef3992e3bca805d0d5162e32546e54a039e16280c7814eeda1c242ba56ec3e115c933265d98b5d8a9e3672601c24b18053cf65be86e31b552b4e3248fac95ab2b545698e72953719241258a9b209929fe3718b7d151a34e400589af1a062c8453f8dd49d3b3a7404582351e793a766f78e9d1da617fc78f51799fc2252c6aa4f059fc2054c7825025989a3f840a98cad204937f67f0815316d23c126d2cadb1fad33d67f0894b16c623f47038a5f1e15292659780c30112274c7034e49973a045c6cf4a879fc2054c7fa4b438c5e3b026a0c2d906ce18fc01b8b5f1a822d0c6d34a8995122a1c71c4d4b9a9632725bbc4bf1df9433e5cf90cf07123bfa6e5ca7114e637925c0cb8116fe2c326f0cbb5088e3caa7f9cc9d14a634b45858ff3199d35466a88fd6994b19d46a88fd6a1973f844a590ca9de729cc5388f551ad242e42538a8118e638dc3538ef293eb3f8467b8dbd13ea352283dca910e9641ea7f0cfe10782318c6348c9f193a32946f08dcb16ee32047248a4919ea369461b8dfd1b7a33dc8bc8c4d1e26001c27d8c5d1c6a2d746648bad15ba2ebc8238dd90b0e19c47eb8b871daa251471c8aa51efe35ac77680711a612d7664f8b77190209bc6d28c37193e2ddc6408e491492376456d8fd69bfb39245d18dfd000e32d469c4dfd9c922e8c64f8b771902369461b8a49193a37f46648b5d1b3e2ec47eb4dfd9c922e8c6fe8c9f16ee32046d28add0dea402c7eb4da59c92002c3529179174634e28bcccf5193e39246e58fe10782318c6348ca519ee3c4c5d4862f1bf92b5e56b8d9e99eb327c5bb8c811c9229246e58fe10782318c6348cf519ee45e456e8da5193e2ddc6408dcb19ea3f841e08c631b7a31346528cbf167a2f6c63c8b67187e2c644a28ebe9b4b369469b8c2d192a1a947eb8dfd0dea392a8bccc9d199245e464f8b77190239245248fd715b609bc6ec51799b9633d45978de113aa3f841e08c6318d233dc64f8b77190239245248c790a8e45e45c88b9d1b4a310c88c8bcd06ea31d456d8ed0a2f3217c58f82db1882372c67a8b2f193e3f841e08c631b7a31346528c6919ee2ddc6408e49149231e46168dfd1a6e2f7c5b3917919f636642428b2701123afa67ace49174634e47248ba3193e2ddc6408ab5149237840058695135e30dc71a8b1f1bfa33d456e8baf208e37642c386111fae19c43ab8b871da62cc47ab4cf59c922e8c4d78b1f001630dc64f8b771902292464e8cc916ba367c5d88fd69eaf01c46b54b5d993e2ddc6408e4914922bc47eb8adb1bb137f664f8b77190239245248dfc967b327c5bb8c811c9229246e58aff17462cf47248dcb15fe2e8c64f8b77190232645248c9d16ce2d747ab8d371886332461688a519e92cf659e8bdf17ea26bc58f8dfc97eb39245d18d38967b327c64c8c1d189a2ddc6408ca5165e44f463c8b3d1c92372c57f8ba3193e2ddc6408c99149232745fa917916812fd67ab8d37199230b464a800b1d292cf675f8b3d22f233ec6cc8b270bfa1cbc8574b3d9c92372c57f8ba3193e2ddc6408a49167937f66ce8bb11fad33d664a800b1dfd2d0664f8c99183a31346528b2f19f636640448b269c93327c5bb8c811b9639245a08c9f16ee32042668c9d19ea37f45fa908b08b62dc47124b4199322bfc69b8b41173e2cf25b8cc9f18f22f5c5b889451d7d2dc65b88de1149a271431589890122388c8b58d849c4b2f6c84589771bc227542668c9f193a33d46fe8bf516e229345bb8c811b9632947f083c118c631a42bc8cad18aa3b3463c8e251c92327c7f083c118c631a42bc8cad194a3a9c6398ecb1802429a712cebf0c5626247128e271d6e335c8088d5f17ae41a40a6842d00c20fa46578bcd06ea428c63a90af15b62ee465f8e3f1742344a724d08b0296133464e8d0f19e9429e5ed908b12ee37844ea8c9f16ee32047f083c1214d3a9e6e58ea7193e2ddc6408b4117b6422c4bb8de113aa372c7f083c118c632946168c95001634e465f90a69d4f3f841e08c6318d2327c6528ba5173e3a9a853c72f214e42ba5a0cc9f20b5422e6f084cd193e327467a8dfd17ea2ddc6408c792116251475f508b949a422a6fecc9f1fc20f046318dfd168225dc5bb8c811b9631e46528e491ca2405c64f8b7721be320280bccbf215e405c4a28ebe9ca3392464f8fe10782318c72881ed1eae37f45ed8b4112ee2ddc6408dcb18d215e46568c79194a2ffc6398dbd1d9605347738c011f0a357c8578f63184a2e846888eb51d7d392664f8b77085a32026fecc9f1fad3d8e59b8b6b054e37844ea870912ee27144e18f6321c237f46cc85fd1cd12d0664f8fe1078239440f68f5717b631e45a08ebf1c9237847eb8ee72022357a5a0cc9f16ee25146404e51993e2ddc6408add1b963f841e08c6318d231e46f08e51149631d45a08dbd19ee2bfc6268bdb20d22ce46538bb715052ce67f083c118c6327c6528dcb168231a467b8b3918f2) (ReplayFast.packedGroup 6 0x29d4194904d074a2e5c0c18c99227a3cec69b8d99135e355c6ad8b891e862a1c7894ef79a7e310a7b7c6e31edd37d62538d631e36338c00583570f7637d256ccad911863bda826ca75227a1da464c8ac5151a41340058d0308fa3752826caf5220634dc8268d3f1885366657a904d1a7e310a89eca7521ee44f48578d99139a2f5c6c0507994ea20f483c4ea996623c047848b651ec63afc198851f1e99366653a913d193236647548aff17423d2457a90f714ea3f8489e90af1b3232647548aff1a7e310c19486491ab241340058695049626bc6ab90e7145e273460e8c4d18ae2e2c5d08a9b1676308c5f38bd7185635dc59387070eea287c5998dfd1c2637ec50e8bcd1daa31d459282e31ec53d2669b90d5192a002c69c4a2f94ea3f8457a8c37139a28ac5178f491d3e37ec48b8ad10eda2d247998afb22023202611caf518b1315e87b8a751a0e1b9c5934ea994ea42bc1f2844b164e30746264d9994ea43dc64c8f13227a42bc60e8c4d1d8a27345eb8d80a1e739dc7f09145165e273459d8b6b21e636641538c571d51371687b8fe11666274c6fd8b3b143e1b9c7038d811846371275acf631d7d344653a8ba9174e320c7ad4f6395f631e2773ca7513ce27ac79c4fa19fc236142a982d918d22be429787471c5622c48348a3b160220b44768c2095e32b6c19b8ba71762392c7c08c951882304435282db1b3e37645788ff31e4629a42ff8d489de722545d28ef31f4141fe73b8b2f20fd3ed67f089cd12622ccc7da4cbf966212c465f501795f62ee463c8c749ca343dc0c38c2aa0d32d0457c886b1b15335e6678eb796ce2fe2713cadf1bb1380652a8e00a14f002c0c18efe9d4f287c86d4fc394ea324c6568c551f853fa65fa8fe8a2d72ebc6ce50d994ea3f8486c8f131a8a42ba6c2c3671fc1388e4008fe096e3238c7f04e258bba3f82845c2811fc12d063998fe097eb10cc7f04b3192963f8277ac63f1fc12bd60a98fe09cef086c7f050f78d8a3f82848c9dd16a5374e65a8d60a103168c8404a6f828a04346c18a6f1e113a865d18d38993f2bf463c8d651002327a64ecb9f193a29d47508b9f1ba53a867c0898d117233ba64ec3571a71374e64a800b1a7136b61b784211b5a048c6e950f196c230f2754ca1f0d8a36046e28e070eea384c75490f09d8b29d428b85fd164d35a65d08f551ad2129c7bf4c3f974234e264dcc9b1ddd2b4e7bf8b7d15a5376e53a8b3b1fc21b1485c8ecb143e274c60090af152e384c3ba8dc49beb29d41fa90bd1d3e1bd476a4de59ac626bc5908d310c5e352a7fdcac7131242a45854b3597b6318c6af8f851d862dd459a4b1994e629c40058b191ff62e446f28b771bea2b846ed4b19801634e27abcc791d7d2f561e08c631b792a8e19685a71ce529a65d68bb1170e2b0c5d38e4b131a30b43538365192a304471a8f2b14d239c43528d9d1b3e168c03887591962121408484af1ad62a945518def172a0cb41838e7294d30c345725119989a3f844a58ccf17f22c246568c3116c23ec46394d6d991627547f084331ada384406c8ebf085a2bf282cd05907d13846523884507d12bb67f0894b199e2bec5888bf89adb322c5e6837501b23f844a58ebf164a31e46678bfd15ce2b845da8bf916221f4c57d8afd175213646b68ed521a2256478f81391ad5296e4fd8233167627547f08b6d1296293c5268e13023a296c710802303b62bb475f842d15f941662aa86ea95db129c3978c81199e2bec5fc82e300b611ec5764fed94ea27547f08fed20b220f45938b330b8a381a82cca751fda432c76589d51fc2252c78490591e02297c6128b5516922d8470390b9164e02c43718b7d153234d4805801117fe2c845f89131177e25546188e110af202046348c6f18c53fb653a8ecb1fc2252c7f68a752232432c4ea8fe1129627847f78b332026337c7038a6914ea3b2c5f08bd51eb22d545b28b6116c63d5c6124a699e0237ec5b689d516763f8407c811d1c253fb685c8b2722f23fb46128a6916fa2a345f08f191a0634d2534ca690eb62c62534ca751fc2252c593883d1e022d5485c8ecb22f230943718b7d1eb229a45df8bf10f7a340c69a4a699fc2252c41e8f0116ca2d5437180b11fda27542198a691c2230fc7a68081148e21146458d3507d200440068b211eaa0b8c09c804f158e3b127abc6e3094e11847ab86e3094e32727abcdd5155a2ac47ab87bd02fa0c7464a8e971d4242445ff8db90782318c634857918620ca41908bc721ce16345788c4517163caa6dccd4b208a2c2a7abc6e3094e11846988bf117122dfc7ab84a706520c846dc90f704be39dc6ab8e97133237ac2c6883f15ea1ddc77a4f57988632645ed8d5f07822b1c1718d4a993b00445a78b2118222fc48488b7f17fe30846188ad598d215e288cc9d51fc244644228b191666381c3f58dfaa23329d45f38ecb1fc23d644a58fe5223229d476589d51fc227847f78b3319be381c5f08ad5193a1cbc63c8ebea23342e45939179107a3fb40588c251e022df43718b5516ca30fc5df8bf10f7a340c69a4b1994ea3b2c7ac8fe1129642e45939179107a3fb40588c251e022df43718b5516ca30fc5df8bf10f7a340c69a4c3f94d238446608297047e1bc264ecb671fc2252c3978ccf17f22c4464e8afa96cf2b9c5fe4c9d89b23dc256aca7508c2)))) (q (q (q (ReplayFast.packedGroup 6 0x2cd41e08ac71d862b1c81d90a916153b0e7618c2105be3fec6c9508b94ca422c59a505997ea4162708cbf51c213ffe7118ffe949329247f04b319662280a65bcb31196d271e53a89c6a01f403c7f04d419a823f828bace2322e9458653a91609f832cc47e0517195ea45c26a9cd5317b5456e87b915aa06340c47f04b2794ea2c9a62ccaf518b12c465988b109c7b2dc471e4dff966237fa7f7cfef1fc13e6e8458f9aa023422c808516d9c4645b253bca7514ed377e5988dde9b0b361488e4d2b97ea34aa7eeca751fb943f659890fca07b2d0481e4d4f9c46353a8a1d1431fc12a7e54f8fe0a24b2bd489250019c46400285acb312169426e84d8fe09a7f2bd469f4a9794ea2a5a679ca7519e5274687b89d0a26743dc89950e1a1ee4382851d0f7214542965ed90f721493dee53a8f7a9a8b35147f05145a28a3f8279cca751e71441687b9104a07f43dc81f502ba0563f82876caf521d941be8378fe0a13b2fd484e4a539c4641da81cd0391fc13f6e5a08fda9f933f247f05023a1ee408a80fd01f1fc13f6687b8fd89b5b40ec7f05013a0263f827facaf51a7d37ee6fd8fe09bbb3dd47f04e079c0e3f826afcd5f17b52c265988b089abb2cc46ae4e779d86299266fca7519bd37ce53a8df29d3f29d474f4e2b9c563f82687caf51a1d32be6578bda98ff29d463f4ecb94ea3b2a766ca751d993e2e53a8f8a9eb729d47ad4f799c463de27cbce771f2d33ee73b8cfa9b2b2dc46ca4f7397ea3dca710ce211fc1384e7098fe09f0b3e145324f8794ca3e1c7f04d07a1ee341a615d0f7185530f657a8c3c9deb2bd461e4b0796622c1a686ce231a19332e8458cca98772bd461d4b059dea2c12712ce251bb931c67128c709e2b2bd478a4b1d96622c72784cb311e113c0e5988f0295972fd411c4f5d97ea1baa580cd851601369e6c28da69acf422c6b34d8d9b0a36326c5cb411b1536267118d889b0f388c6c34d8396e2360a6c0d0f71b012b365fa83e89acb388c6b24d7f9c4635fa6bbd0f71aed35c65a08d709a332bd401e8d1894a329445718d5094a335242bc8a51159a3d747ac4acd97ae388c5538b0b12de34327aeccad1eba31ca528cbd71c4635245f58aa714a2388c2d18d490af232b462a8be517d62a9c50e8bbd139a35445668acb12de34346c48b0b20063fd47e588950c5e31046d64a5194a22c2c4b78d0c94a315e46568c5514a23d645298ee71f9e31348578c1d22a63d845628cf71e76440c7e14ac5966244f46ef5153a2a6402a7facff51ec12a9e5708d509feb43dc44b8d809e03388c1de87d31afd3d7657a90eca0b7002c6818ab108fa3752843cb3116ca32dc08e8b091f822db48438fe115ea31a42bc8cad16da2cec4ea8f891c2631e46a88fb7143a324c6878f5917f631cc626905b18623f4c3538c4118220b6c7ae8bb51bf237627aecbf51da22f345eb8f5ca10f3f845268b3b210d38ee53a8adb1c7537e61378df899db2cbc5998cec9973129c44a8de29693422c5a58b491971413633a8ae8993333dc69b4affa2863f825edcbdb14c944f67a5875b1901436e7f089d506ea37ec59990da94cb2cc453a8a65179244f457f8c99209a3c047fa8d37154e29d464c8ff51a6e299489e832117322b145468bf2954f310c5538a8d21652a9e56289f300b62a9c8598ab1151e3c4c64a8c4118221ef46fc823113e62ab48288fad1d8e42a43088f22955b3eec60e8c4c9e2743547dd8c1d18993fd653a8a65227a32647fa8af51a7d3fd66218321158a45547fa8f1294cb44f457f8c99209a299455690ad216634dc4608f04a16729d486590b31e2645e47dd8c1d18993e267f08b6d1f1142b664c8c43227a2bfc8268a6514162ab48568f0b1aaa29d43b490c120f223f478986e3169e3752785cb311fc2413459d8b6d1aba3c2c780907914ba2ccc4e98fef163a147c8b18e131c3a3b6c4ee8a3116a541365ac904d188529965328fb11d7e036489e4cd7807a3202763cb911d8d3ec657a8c991f62335c2d18d3f1a6d335e5988af51f622bfc7e090cb1932335c57e8f8f227a1da457f8c4f166229d489e876919322bfc5888c1d1ec631347be8ba706ca32545f98c530d4a2a342c68ac5084627cc6778b431f75313e63c8a5700463d8c7be86a706ca314c627858c9f1f34fc69b4cd796623f040ed87d318f3335c63c4fb19932299457f913d215a355453a8b3115ea310c053883d218230746268a5d1e163eec7d88f8f1a6d3fd657a8ff49aab2cc453a8aff1932310c89e8c1d189a35545988a75193230746268aff1e02310c4f090ef1f763ec469b8af51e0e28f47824d55964e42e46aa8f1322ab1b8c69a8b7d22aa004252ecfe1023a2cec5b6907913a6384c5998c430222198c52e8e07198238744ee8e1716ae03e46fd4b5795ea29d45188b570d122f8452e8a1d1e1a3b6c5ba86911e9a34645ce8d3718261a9c1b28c951e5640cc73a86a51c9129965988fe119322cec57f8b6d227a42b485a8c43209a42dc088811d20f22ccc4e98fef04662c747098e071e1629948b18e1d1db627745188e16a09b29d45b18b611e2634dc7d8900aa16f2cc485b4affa27a10b457a8aff227a32648268f3b1a6e3bdc64c904d227a3cec69b8d99135e355c0058e9b1d2e302c0c1876906520e945cb8bc71bda2bcc6ad8aad01a6163456c8da89ab7) (ReplayFast.packedGroup 6 0x24c40b484a707ea27cc55891251fca2fd47118a43138a270c64589d506ea16841f48fe920ee18ac4988e009fcb3f946888e1118ea2ea43178be7179a2ec48685125990244942168c811e3a343c57d5125a24a310c5cd8329177a18bc84e8d310f7a0c746d48ea305563672591cb230c5e3f945decc811a1e2bea78ecbe7085a32045eb8ba90c5e34c418e8ea31b3a42765d98baf1abe3e1484e8bfc9cdb2cec5eb842d15fa291c5298e1318f20b046864af1958e3afc1e083c9085a32bc57e803d1a213ad666f8eb51d96300485789cd17ae30aa6d9c6490c5e36ca75aceb515e23dfc69a8011163e2c844d98e350d3639b46298a731a06455478e8bc1177a3b2c7d287690dc62df45d58c8b205e2ea45f88f3d150204e41718bd315ce2ebc77d8ca9172a3d4c555858d159e2b5a817cc8b15e23dfc69a81c917822ef47658fa517c21a6c3b486e3151a2eac66f89e118d240bc3978dd307822a8c6348cdf1efe2bc4371876917822ef47658fa5191640bc39791550af232646878bff1b7a30c45988b11216a008c50b4aa39ec63afc55189d514960dd45eb8acc954731d45c38adb1566159465780b10a5e0a5c4358d8b179e0c047348aa29d6b126473b4a1798f23afa6e9cd4b158e374c67b8d0f1a6d40be4ea8be11eb240bc50b8eb51c223f941e080f11f09285e4ea8be11eb22bf46408c930782285c07882991f0a2ff45269058a05f27547ac902f1eb23ad41e08a4717c2270c5658f63206238f463c4acb9596321c17484891d56400c7ac8eb50782291c07882991abe3e1459b8f9b195638f452a50039d7e16848018d89146e361a565ca4713aa2b2c7ae85a11f0a31ec75f502f95fa320464983c1142e03c414c8d5f1f0a2ff45eb909c942f320457d8afd1d7e285c80880851abd38f6588917519ee02ac69b4eb597c2324c6a59031161631e414c85a9077a45b45634fe5908a3f94800833520063ad2734c9551aa534464228fe4942f2bf46408ebf15f636b45fe4af199be3b2c6128af117fe45e46de4af19d962a1c6124c9996d22d9464c506f8f9213ec6ce8d9f0eb232c2580cb011b0a19cc63c4f1594a6361c69fc38d18f144e65398a71174230fc53f86951bca38da689cadb1a25332e59b8cca96e332b462a4ccb8832332a713c4d91aa13a7664a86a51b3a2ec46a84fc9939a2cec0c38a471f912fae5f58fb7029a274256fc4d915be376426c8bb1170e2b7c338826f1fe62eb474e4bdb95be2e145ed8ba7185a1a9c6208c1105b6389c6a886711bf2392c5d690470f6638e271dc9eb1c75374e7ac8b271c7734b47a58dfe93a32f5c4e88d490af232b462a8beb1f6e38ec56389cd1fb237145878b271eb6313460e8dd3139a12c46c04dd399ee374c5a18d5093a32b1c4e88ac711522c3c4e68fd91f6a2fac7db8e3b16e244e457b8d3f1ba62d0c6a84d3f9eb631546418cad1a7e15e46bb90a3163631a4383877515f23c947828f150b9a002c8378be7186e28746ec5139958e22a45878b711f6a27347ec8b27189a30746458beb1f6e38ec67b8fbf196636f462a8f5b22722bc46a85139a14627d48128af916fe0ca432491389687001c5a14beb958e38ec5f58a17227a34447348fbf139a19b47ec8dc5164e2f9c71e902f1fc138f66a8898d18e539a63368dc5139a3f645878fbf18aa3d6c5938b711aa22ec48768c73185a3254352862f1b39344671d8ca51c7634445d88d509a232b1c50b866d161e2fac89e8b71139a3f646e28e3b140634e40058c951f0243b4641862f1eb5285e563866d161e27347ec8dc5164e313460e8e3b1aa22ec44b78d651a1a45b46c48be7007a28e45288a171a2239a45118a211c7a360c5ef84b114062792734cac7139a3f646e28b27189a307471d89c51386324c7348a6f139a2b1c7ec89c51b8a270c4f7850d192631e47298e051c762fbc7878b371c621a8c6fd4e31966e273459d8d81112e12c40948e31056a42443898dd094df31e45378b27193a352457486951d4132762bc8cad193a31ca537c9e5096229ba501d12b1d412c3e4e688971b01279667b8fbf1a9231cc2f589e49c772b1c6a58e3b17ae352c56389cd1fb22c3c22b8a0318d205346a490a300c22be2587c9cd158e3f646e28b271a96343c65f8b0f1f7e31cc501907f18aa3d6c5168ac89c773edc336900312de19146b24ac997b62b243538c691a96354471d814d1a9240446108d1d97723472587d07f197e2dc44e68fd9140637146878af719062c3c63489cd064a2be43c18d76961f41fc7ad8c691a9240446108b7f10ca05a465e8c7f161e34e466d8f54a1bf1f5c6a84af79aa20cdc56d91290d4e3254620800b05b63bfc6ec8af721be31125b8cdc5139a3f645b88b9f172e2e8487b8f5b163634fc6414b71964e3efc6598c551eb62e945cd9024940715e46568c5520fe37145938f5b189a307467b8a031592343c63950f798aa2e846e28f5a959322545648bdb866e3542501cc95001635827ecc74f1fb13fee0148d509b2727348524ec7966627342578ba521aa129c3538c951b8a37ec3de8bcd198a3dc457180291d8e3b42854c9cd17ae360281dcd511c96352a753d0af22f23ce25b6cb6d19ee3a9a85ec4af21793b0e0ed87d318f12cd67df8fc116352bd62578c950f7a2e947aa50f195ea43c2532ca651fc22dfc7ac88e30502)) (q (ReplayFast.packedGroup 6 0x354c32280bd16012b3654b83c118c62bc459d8ecb159a309478c8f7f2172287c4e984991cee291c8078e130582036481c8ba3181e26bc58f8bd71ffe2f9c6648f72a073291c75f8f63207231e42d48f789ee7318c73b8d5f1f0a3dca78cc581151a2bc452981c91a06302c78c8a8d16ee294a78ccf19171e34e25bbc1c9181626cc5468af1156a34e477e8b77171a133c6228aef156540c675f8f63206231e2566caf1174229fc3718a970782318c5788f7f21722b046b18cbd1cee002c5bf8a471a06357c7c28acd20252a5e5788ecb152e309483491390dc61da47288cdb15e23b2c54b8c2520d22e8453f4cdb9efe42e46b18ce503063c6c65e8cb517c63dbc5ef8ab117ae448c53250699d96300485789cd1d962a5c61290691b0219b466d8ac6952f41a47ac8af11d9630045e08b2f152e44145248ac705e62a5a882d0af139a35145198eed220a354454c902d164e2b8c6ed86951c0e43cc5228be11b7129267658c01161e42bc24c8a96961f19b45874a979d96300454b8beb215e2b1c52489fb151a2bc43b48ab514a216046ea89b30392302c77e8d39099e4602524ca97158e2cbc8348af11eb23dfc85c81831a12274c8078e0705be292434a8e7714a22f84610907316152a5e5e080d91dda2a6454b50699d9630048348ec51aee42bc06c8ac6a0d341a47658c01184a336c5638beb14a242bc0b48af1174229fc6fa8f7e99b705a4578878b1ac2336c6b44d7781ea35da728ca8f0ed22bc43718f6f14a62b0425f89b31efe3e347f950699d96300483490af13aa39447e48a1f164d41a67659069184a291c7ac8c9315e244e43228d4f22e941a67658c011d8a42bc4fdcf59192628e406c8ac6959b2f5c4ea8acd14a627ec54690b89a7f135469f4d7781122c9a64fce390ce23762529c7691ba928e62d0896f1472291c2d08a529bf72ccc6fd4a3b9ad6411a519cecb180242bc6128eed1a8a2a645198dda9fb72b1c8088c209473343463c4af19d9630045788f5918c60f046498a3913e22c9c7ed90af139a2f5c6154fdb97ae318c1e080d9079210b45638af915fa3f6c4358a3b193e343426a8c789b572df45d4862f1b5545d68ba8c7894733d645788c630782324c85c8ecb180228e48578af118c60f045f589d317ae25fc57c87831aed28e663183c117ae03641e4842d158e2be457e86591a1a31e43a384d5193e28ec51c9069116238aa54bcecb2172274c60090af152e2f5c6c04d9397d642ba8bcca471a912bc67658c0115e245e46c98e77095e2bd46129145215e1da47da8dd501b22a3475f900f21713ed625785a314ed2bd67658c0115ea3afc7da90af162e278485c4d939d96300424c90af1eb245e464983c11b2545e65788ecb22f2436481190d91d96300424c90af1d8a42a2811cc25174a22543c58f9d20a23dfa86cd17915e23b2c60090d901b242ba7ecc96f1ffd436673b8ecb228a309457ad0d5192a1ef444a8ba50f162bd42538cc495eb435457a8f7ea28b43848a28b26a2f32bc47658c0122f2436473b8fb5215e278486c8ecb180245e473b8fb5215e1da457884af0b4642e45468a771ba927863b485a31d9627848078cdf184a129c828875d1f513ed64ea8fb511523f6459350d9a2f2436454c90b91d96300424c8dc5215d4366578917921b2337c7658c01201642bc3a79022a1b31264776517995e231a48bc8cf721b23ad48635023939a408a863cf7f19be2b1c1e085a31dda431c5be8af517be25a4432862f1aa6357c7b18b7515a63eb46218bbf0ece2d7c38c8d8d147a2c1275acf7f0ed2168c546823114ee375286cd0d9153242e459989d31bf62f3475a8a9921722b1c7b88e4b1eae2b8456d8ae317fa2bf481c8e769c97168c11883c1005230d424c86a71a3a3e1a75acf631d6a392c7b850d9953242e47658c01215e436454c90b9158e0f048288ddd1d8e39da86ccc25152e43646ed8bcd143a28cc59290f31c963d8a75acba715622fca6eecddd10ca357a8bccaf122f23ad48bc8ecb1802428c5ef9179158e0f047cb84a717be2a6485c90d31f5a39dc5bf908b1fc23d8a851d0af21463dd454c90b91f763b1c73b4eb5a0a2428a8bccf7f19be3b2c60090a3162e44cc85750a39d963094851917919bd3dd61f2844b164d3eee5ef8ac7078221946af800d1996404c5938c790c5e117c7544f979d9630945b18b2f19f63eec7cb4af195e212647ba8eb5153242e47658c01215e371456383c115e2274c8524f7590ee2bc27f0ca9921723fbc56383c10272357c7ba8fe095e339dc75a8a99217231a47658c0115e230948a290af01b22a6485c8ecb184a403c75f90a319ee2a1c69b50a39d96309454c90b91666274c4f98b631f7633d46ae8c7895e32bc473b8c691d6a2a645b68ecb180203644bf8945215e428c7e48afca1473b2c60090af1cee3d6464983c1214632ba578ce771d6a2a646348b6d1d9630045788e7718d23ad454c8b6d21723fd48a18cf69feb2fac1e090b91f6a3afc59989d31a6e3fd486d8f871f9237ec6218f57164a219457e8bcd1736343c57d90a11ccd2bc68578af1153242e47f78ac71d7e0f0454c90b91fde0f242168caf15fa3fb452d900113f635b2578ccf71a6e3d6454c90b913a62bc47368c9307820f242168caf16463d6454c90b913a62bc47368c9307820f24657842d17ae) (ReplayFast.packedGroup 6 0x1a9427d8b1f186e3b546ec8e391bf227648238a3b01a601c48664ec18c5e3b025f2cbe5128a2b1a5f2d0951d42389c5f28d131586354456d8d6b1aa209bc7f98bad0ce22b6c5c38ea11bde42545618d5115b62ec46898e2718222c7c769909f0dea36745aa8b9d1e0a340c6394def885a37ba6b5cdd905b635ac6208d03213e31cc8128c3b196528ee71a8a3a9bdf3b946f74d6b9762151c42f8c371c6a347458f8d6b1c923c7c7f94ac395863542689cd5117462ad47508e2717de2b0c5c38bb115b6344c6708ff3201a3c946058aa6a01b4034794904711022e0a553cde91a962a9c5d190a7194a41146a84ea19d4235425ecce3b1e96377c7ad4ea1a12a25145638e2715b63a846ec826f105619c43ab8ff317b230e43538fcb17d22d545ce8d03187a31ca5f4cc4d212a389c56d8ea11bb220ac1378ff318721a9c7e584fb0eae19c45ec8bd70b9a2fa45d88945158e27c46ce8d9f0eb231bc5d88e2715b63a846ec826f1fe630e427d8d9d17be20ac3538fcb14ae2f5c4a28ac71b2a34b46498f4b18f22eac5844c6f9b7a3efc6318af918aa31cc3178c6f060240f45438f5a9d432b6c5d88945158e389c2a3885f163e3a848688cad1a063efc2bc8b9d18d235246ce8d1d17be29a461050d1a12a151c7138bb115b63b4416d8c411f0231cc37a8adb1762389c868826f1bb2217c58f8d9d16aa30f2868cadb1762389c7f990d11762389c42f8b1f1b3a2d5478250d19bb230e427d8d9d16aa30f2750c2db196a3a8261cd047154a38e25d5d0df16fa2eac3178ba91aa22e1c5d88adb18723b045a190d110560a9427d8595106639e43248f289d933b2471f8e3b1d953c162728f0494d300344e289c314d2120c71d8b491ace332c85b8a2502223802534c2332025340e6818fbe9ddf2ed478f4e399aa22b6c5c3826f0ce23fcc5d68e38a13f427c5d38bb115b63f4c777900d02f23b4284fcba717622b6c6ce90d10d4a165484f4d8797622b8c2f5848521a145b652385a10eb645b451b8d869e4735440148f229ef33b9c8574f239e463edc5238d5112de420464a86a51ef2352c5d88ba71b3a1214563875b22d93de60828f7895c32b845344f5d9442289c7ae4f239aa22e1c56d814d0b4612bc61a86a71882304416d8dd90ce237e45d68bb51e4637bc552842d1dd52dd65768f03148a2d9a683cd0718422dd46d351798c8a32b47df857922f23c0a898cb691a31271e24c90aea10f421c73b49eba1be27ac4f38adb1a3a05f43538d0f1fa6320c7668f61138e2e048984b07989a30742bc8cf7197e37fc6ef90b5160e3ce47ad8c31138a270c8578a7114e645547d78aea961337fc6ef8b0902222d847848c8304663d6a806c547201a41ba781cb65020a3c0c0c88d7e9a0742d458d4d0797da02f45e3885518dd2c9e3e98b089b8b076c5228d7e95e3044463c50459746060c77f89af163e1a548228e3515322ebc6ce8ed500e212146758d6a9bd329c45398de898032b547664d5d96c623f46ae4ad595aa3152765ccb31fb93136626909495ab2b546565095a12a3b2c6008af1215e371459389cd1a0d2bc684a8be515e2340c5d086e317ae3dfc5668d351a053dfe7bf90b908c22b0465e8ce514fe3dbc6078f1b16fe2f8c5588cb517be29946f283c11f0d2b366818af10392302c61f4a7f83062bc284acd0315e242540e48c0b187d425684a8a7f158e0f045668ebf15fa340c3718af11742448c69a863d17ae3dfc85c8cbd19ca303c78d8a5316fe2f8c65a8bdf15623dcc5328a4b1ec62d0c5925123a12a2bc468186e31a6a294c7bf8a8f224639dc5638c6494ff340c3718af1174229fc8918f7ea12b3b2c60090af212a337c4e68bd71855332e0068ccaa12b42546818af11ac626bc590800b139a2a6485c8dfb179a129c56681c502d22d346718ebf164a2bf456d87d71da942566818af11ac626bc590909507822d345f550959a062bc46af81692129340e7658c01184a340c85c89d31eb242bc7628bd71b013d665668f59085a2bf27accecb184a340c85c8f5919260f0463180d91d7e403c24c8e769a073b2c6128c011a0627c45938ecb21c23092681d0af1a0610b44f88b2716d62cbc5668afd19f63d6464983c1054e02446af8ebf01e23d9a681ca8d15e2340c5668af117462bec2168c809a0734e40058d030b02294a566cacd143e2a647768af1152e0f047658c01159a42bc50f81691f922c0452c8a4f16de297c6b089af164235a46d5878b20612dbe52289cd16762dbc7098c6316662df45488c1b1e4e357c5f08b791c412cce73b82c1166529665808fc9152e0f046318ecb18022b348578a1f14b22c0450f816915e235844d78b211ad236ac3c58ebf1ec616a463c4a5994b22a5c1e08c63143e05a45788ba11f3a39dc800897f195d296675f8c7914b22f047c68c44978339dc1de8a471667061c6c44b01943e27c45938ecb18022b3485789cd0cda30aa7e4caf117421a5469c4a1fa172287c7658c01159a42bc54b83c118c63f247658b0121722ccc7bf8ecb18022b3485789cd15e22f047628d45161e28cc6ed8e0721e628745228be103063bf434a8f19208a2ff443b8f569e333d8c6558ebf1bc231d2580cb0118493f267e48e7696033dfc5788d63135e2c847658c01159a42bc85c8dc5152e05a45a68f1b1d7e2f7c31789691ec6))) (q (q (ReplayFast.packedGroup 6 0x45c659e917099c3318c73b8ce116aa3bd2670ca2d17ce3bfc00586951d3e2b8c8268ceb15f631146708cd6a25330745f39129212a318c60e8be718d215e40c18cad18e62e7c6168c950016319a894cc6318d215e46e59161192a44a260ecc59170a3072814c00b20512e165c28de9181640a260ed09518c631a42bc8cad18e52e162d18b9f03063bfc0058c95220d3ede6e59161192a4352631cc6320df0f04781cf03093241bc7db8b85183a320c8378fb71a323c0c43b8ee69a13060c6844c1d983a44c46a54d199a3230746968b751f7e324c656857918d2352c3228f031aa22b8c6a78b0b18f216a46a08d8516362cf434a8de115ca2b1c2fc882d1841346684a8c1d1a962e146398b691a3141be0a68f02983b425460e906f1e0632946a88ae90a8e2e147df8c7315be43b47db506fa0de32945148ab71aa22ec474a506f994a3c0c5748d509d2b1a545d18b3d1d2a41ba60ecc1d1f6e05347814c1d9aa242545c28c1d007a31cc6418be717963c0c8698c931d862cd45ce8d87183a2e1401e8c8321a6324c7618f03158e38ec58e8f3917d6126485750d39e0621dc8694c1d970a3c0c60e8c831aca324c43b90d389323b9a6b2c96f1d862f5c6b24c1d96c234625c2cb8510ee3c0a5bacd4b0c8a2dd25c2cb85183a3efc62a90d319263fec56390810d4e33dc7db8a4517ae34fa522cf03148a2c2c6758d509a7f34fc78a8a371b11307660e8ffb1b262b1c85a89c718aa2c6c7e98cf71f6e3c0c89e8ddf138a270c646836504a631a45c28beb095e12648578e531446289c7a3864921ba2be430a86b51ade35c45dd8bcf1bc535be5a08d6e9ca7377c71d8c93163a394c7018ec91d7a192466390dd15f2185435a8d0d18f204447178b4114d938be3a38e2e938f2b1c71d8f03227a33dc7db90d319262c7479c8beb138d434e78184991dcd33de0a68f02a27b053489e4c1d989a2b1c5c28c1d19ee434c6968f4b19262d0c6a58579216a30c46568c551c763c0c5f58bdb1f6e2c7479c8bd9215e3ebc8054b1d963a08cc5a58f09203e2bc2869cc4d1686352c2bc8cad18aa2e1460e8cf7158e3c0c77390d317b62b147b04b43989a15e46568c55158e2e1460e8cf71e06115c5a18b071ec2434c7734d9399163c0a773cee71b252e167fd8b8495cb2ed45724b859e0635445718b9f156a2e147e28b9f001632546164fc59dfe3f141c481831fe62dec5da86a718222a4c5448add1bcd3c0e7818a2b1aa13c0e7818f5d196a001c0328a1d1a962e8c6528c03156e35445d88d9d1b3e194c6588e9519e6002a7aed0951eba324c8678c73195a15e46a48f03143a352c5d18ca517ca3edc6a88bb11472280c2428ac69ebb42545f28fb7219e31cc65685791a92291c6348f03143a352c5d18ca51aa227545d88f5d140600342a78c20943b42548678be51f6e191450e8ffb21023c0c5cf8c95001634e250ecc73195a15e46a48bd71fb13c0e84a8c4d219e2f947db8c1d1e0628745238d511cee3524631857919ee32b46398ffb22f2313484a8be51f6e3c0c52390cf1a9215e46568c7318aa307467b8a4518da313484a90cf17ca3edc7818a471a9215e46568c73174e2fbc7fd8c55183a33dc73b8d51143a28944f38a21210240ec74e8bcd11da2b1c6108ac51ace3d845ef8ef298db34b46498b0b16ce3b0c63c8fc1164e04445b18f0918da121463984af14ea31cc5968837193645aa636cc6d158e12c41198f391eb642bc88c900aa2f3352c3228105196e2d948bc8b751f822f2435383651a5a30c468e8cd321fa094c6835179a12a2f947db91791a1e42046394f03989a42548678be5183a3c0c8678be51f6e3b046598f2312de45b46418ac713ea28845138ee71a56036485749f599263b0c5eb8d889e0739dc6a4857919ee32b47818c5518e6352c7fd8ba713ea42546268f031a96433c6568c73174e3fec62a8be51f6e3b0c7e08c311fa63a745638dff1bbe3ee4317854f1eb6308411989d321353ee67818d4b1ff62e9c7e98c950d4a3f347dc49f59926279c8408e9d158e2b147b0862f1de53ee67dc8bb11b393a762428e9c9e072f947db86451e053b0684a90cf195a31cc5f28fb71d8231346a88c1d174e2ec44c68f2319e627d43528b5c9d83352c3228bd71fb1433e5f290ed1f6d32d665a8c41219d2f9684a8be51a96343c7608d4921be15e46568c7315ee0b6c620908095ef42546268ec11a9230745f28d4b1aa2343c2bc8cad18e62bdc67b8c5521be2b6c6ec826f085a25145768ac71a5a115c65f8f789d8342545f28d4b1aa2343c56d8ec115ee31cc6418cad0af231a486f8c6b0a8e30dc68e8b191fb531ae635842d128a333c4e88f791a5931ae84a8be51a9635446878ec115ee31cc656857921be2b6c6ec826f0b9a1d5c4a28ff317f22b1c5da8c6b11663e847674af7973e2bda760cc4d212a2f946a58d511a1e3b0484a8c5d17ca352c6a88d0f162225145638dad08ae31e48438cbf19263c8c6398b35202227ac6104ec19f7e36f463990df2102437c56d86a71a3a30848088ec098bb42545f28d4b1a1e31746a88adb066e3a843538c951882304416d8dd91c7237e47778aa5085a3baa750c5a31aa20cdc2578c3498bb31cc7df8b43128a2b1a5a1c4571bbd3b064a28ac697cb35445f28ec1128a2f945a18c5d15b62ec45d48ea11c4e) (ReplayFast.packedGroup 6 0x42be8578f3920422e945be8f571b7a20f40b48c690af242d414e8c311d5219245d44b7da05236f40b48b7d18d215e45984afb9d6e2bea64bd02921aa32543de8b7d192d39de4f88e771fba31a42bc8cad18aa31cc4e690291b7a435464a87bd0b4641ec44a8ba516fa31a42bc814d166232024e6cf39215e27348378e7696632cc45b28b5915f636cc6184b319b7a40a45988eb71b562bea640cdbd1eae32043ad8dfe9fbb31a42bc8fdd195a31527eec9f11b7a31a42bc8fdd1d4e38fc7ad9133215d3a9e6de89f1153e3a9a6decdbd173e2bf4516910e95fb2bf462c8ba102d234e44d78b2119a23e1a62ccc5921da2bf44ea8a9918d215e47ee8a291a1e2a1c7b18afb195a309471f8c751902315463f8adb0fae10b47b18c7522b63e1c58c90171c31316657e8c5917ce2e8c6348579178a27647c39025176644ac59e4afd945a43b45148afd029a320457d8b691de92bf60a68afd18ea41345d886751d29443e5cf8d0f1cee443c6788e7717463a7c69c4cf195f60534640510fa1da2e7a58ccafb16323d5a5cfcc690af232b46de8c73173e443c64a800b19e12a6654c902893e327c4814d0291a1e3072814d029162231a42bc8cad18e53ade01181931d6d2c4660e8b1114e6041422b80231d6e32044a28f5694e7168c2578a7314e230745f78c690af232dc7e08bc918622e646e786a706ca304471b8cd31ce20fd41d28bc7217a39cc6f58af30efa3c5a75bceb7199d40a66de8c690af232b46399029192a443a60ecc1d21e22b1260ecc1d1b792b165148ac517ce29cc5388c690af2318c8558a7114e6318c6468f7d0d4e38dc7e3862f20a13f1e6318769191a29c45398f7d0d4e38dc06c8fc71cee27cc64a86a51f9a2b145e88c69183a15e46568dbd18aa2c945e88ba717ce2ec46ce8b5d17be12146af8ccb22da2ff45b38ae0964b2c948b68fef1e96377c85d50ab995a31cc85586a71c6e126473b8c1d1b7a3d3c57d89f317a203648b6cf571fde45b47028eaf1b413f1e7be8c11002229c453986a71c6e08c47e34c63958a31a42bc8c63183a2b147668c411cee29c45398be71f021a9c71b83f51f9a31a42bc900516d9318e6568c73183a36f457d8be718c63d8c63a8be715c630746de8afb14e629c46348579210217ac35383651da238dc6758cd317222e2c55c814d00b632046268fc118620e948644c639cee318c5d285a314e629c425790810d4e0d9464a8e370f7a0fd42538cc51f51318e6318c1d1b7a33b457f90ae988329c45398be71f021a9c71b8c4118d215e48268dbd1ae637ca766cc690af232b46394ac598d215e45628ecd17f63d447a78cad07ea31cc7e68a2b1fad3b3663485791d9a28a463485791b963edc63485792009372e63485791b9630745128c690af232b46de8ae918e528965b68e769d9b32b47668c729f9b168c5d38fcd144a288c63a8bb1131a3e041b28c950d4a367c6ce8bed0eb22f7c7818c711c4a2efc5e784af1ce52b166348579158a30746468c531efa29c453986a71c6e18bc8284c5394523df4608801114e229cc3538e3704623f1c73b8dbd13aa29c45398f7d0d4e38dc4f98c950d4a0d9462985a3174e2cec6348579106e2f5c6678a47085a2dc475f4ac5995a31cc57d8ac5183a36f457d8a8f0c7a32044b78dc51e9a2c9c5aa8bf2958b2f5c73b4b5d974e20dc5ae4ebf95fa31d45d88d9d090a3afc7f78ac52175291e5238f891a223c045058caf19fe2fe25ebcbd7085a32025ebcbd71fb132366348579195a31ca766cafb1d9a28ac7eb4ecd8b4629c45398ecd21aa1a9c71b8c8d07ea32e464a87bd06ca22545d28c1d1b7a2bec6628c1d1b7a168c61a8e76998b2f3c2538cc521ba1df47ab8caf1e063fbc40b886b0a5e2b546c58783215d3b3657d8ecd14563f5a766cc690af232b462a8ecd183a36f467690af1f16168c61a4f8b95fe39da676cc690af232b462a8ecd19da38fc7c58d5d13a633d47a64c359ec631d457d84af005230d43538ceb195613140a68caf190219646e25005894e32b4639889521aa32543de86a517532ea431788372009372e6e59161192a2e9c2d1910696db275459d8c69183a2db46de8c6315fe42bc56a8ced1c7e33d45b18d5d11fa387c70e90cb20263cc476c8b5295ff275457f8b0d16c616148154ae98b462e9c41b91070d4e31045748df31ae7168c5d391071882108441b86a715d20d9425783f5058e42f46b983a5090a30c485a8b2498c7318c6004ad598c62b547c54c4d989a32ac6a581db17a9409681290949e073c0c6a94dbd98c636f4626506fa0de4292798c9c51e61357e8378d5e9cef318c73b4e05938a270c7024c6998c631a2639cc7321293d466318f50995f41bc6574c31986231327c3d06f1f0d307660e8de922513a7e0058695209a3a7a6f4cc6318d215e46f48c2d19ae34243b48ba3163d335e57d842d19ad37a66f48c0b187e32b462a8a871ef52c7e4d78b1f00161a545f38a2d1d3e416c5d88ed10dea33f2616cc2d1bd2302c6318c4d18d215e48b84c2d985a322c0c18be7156a28a45168b8720de2e8c77f800b135e3a7c58f8bb11b3a153c7c34b879ec62bec63a8cd7170e369461b8efc99fb367467e8baf176231142988e9e93b341bc2a78f86986f002c34a8c3713b2327a616cc63189a31a42bc8c2d03063382616cde91816)) (q (ReplayFast.packedGroup 2 0x27c45b08dbc93e327c46348579205232b46395029a05208c42d18a8d14ee160452949f193e240a47ee81691cee31a42bc8cad18aa31cc86a8ba5192a1ef435290af205236f486a8c950f7a2e940b48c690af2325c6de8c690af242d42588c31207e19246fb8cae992f325c6188fc11b563d543c58afb1ead) (ReplayFast.packedGroup 0 0x36f461e89f09b7b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000020200040180010000008000040480000000040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000020200040180010000008000040480000000040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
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
  exact peel_all [5,8,34,47,48,58,66,103,106,114,135,160,175,176,186,201,209,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b51,b53,b57,b67,b80,b87,b88,b93,b100,b104,b117,b121,b128]) rfl
