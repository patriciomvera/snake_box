import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 86322064891931)) (leaf 46843117578)) (.fork (leaf 1124119076801860423673539772486) (leaf 62129856700463))) (.fork (.fork (leaf 4506097) (leaf 5218911)) (.fork (leaf 70926889525345) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 106115288703129)) (leaf 4489727)) (.fork (leaf 99509359501333) (leaf 134702322327605))) (.fork (.fork (leaf 4538769) (leaf 136903761928345)) (.fork (leaf 53778831) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 125909316690019)) (leaf 653)) (.fork (leaf 1079557465668652625655670014100) (leaf 62127843418185))) (.fork (.fork (leaf 54352341) (leaf 117110136316053)) (.fork (leaf 4424161) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 139104127393965)) (.fork (leaf 58399683) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 7194383321030331514884) (leaf 140204578693311)) (.fork (leaf 105015105675311) (leaf 96211495673871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 643)) (leaf 4473241)) (.fork (leaf 464852542219) (leaf 41743278143))) (.fork (.fork (leaf 42334217805837) (leaf 136905641074869)) (.fork (leaf 635) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4489665)) (leaf 4473301)) (.fork (leaf 110511187435657) (leaf 34638307647519))) (.fork (.fork (leaf 4587973) (leaf 1228113899115955196763739390064)) (.fork (leaf 58384717) (leaf 53221707))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 51129505521691)) (leaf 4391251)) (.fork (leaf 69823216672815) (leaf 99513654517813))) (.fork (.fork (leaf 4571523) (leaf 460288582399)) (.fork (leaf 68726792233005) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4506085)) (.fork (leaf 4424129) (leaf 56629748359175))) (.fork (.fork (leaf 53205321) (leaf 4456897)) (.fork (leaf 693292364427837485998026178568) (leaf 46734412161093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(monoC true 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 443777786579)) (leaf 47833655336967)) (.fork (leaf 57662313) (leaf 136905775554793))) (.fork (.fork (leaf 4563499) (leaf 15976151900248694787)) (.fork (leaf 4440461) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4473333)) (leaf 4505997)) (.fork (leaf 130303739076653) (leaf 131404458745903))) (.fork (.fork (leaf 70926889525313) (leaf 58384695)) (.fork (leaf 4497955) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 62129454243913)) (leaf 4596271)) (.fork (leaf 131403384741935) (leaf 29140078338053))) (.fork (.fork (leaf 96214717030447) (leaf 467805692693)) (.fork (leaf 69825364418591) (leaf 131403384938543)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 54680061)) (.fork (leaf 112711552868493) (leaf 127008962797667))) (.fork (.fork (leaf 47834058006599) (leaf 112711552966797)) (.fork (leaf 443509318355) (leaf 139104664461493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 99509896421429)) (leaf 62128917192777)) (.fork (leaf 44) (leaf 4587991))) (.fork (.fork (leaf 4407727) (leaf 990414902064898750246649135120)) (.fork (leaf 123709622493385) (leaf 4473337)))) (.fork (.fork (.fork (leaf 58384713) (leaf 1138976170883411369896696709196)) (.fork (leaf 69826572574823) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 67626206978075) (leaf 133)) (.fork (leaf 134702322458677) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1188490447982663666200514658400)) (leaf 4596271)) (.fork (leaf 693292364427837485998026178580) (leaf 58384719))) (.fork (.fork (leaf 4424185) (leaf 693292364427729395758477246472)) (.fork (leaf 53331750395977) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 57269049)) (.fork (leaf 4555201) (leaf 70926620958809))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 437737251523)) (.fork (leaf 4530727) (leaf 4440501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 106115557138605)) (leaf 1158785629363639204299945443412)) (.fork (leaf 647) (leaf 4342033))) (.fork (.fork (leaf 136903762026649) (leaf 62128917192781)) (.fork (leaf 458812007165) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4587999)) (leaf 56138415)) (.fork (leaf 4506093) (leaf 53328528793617))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4588013)) (.fork (leaf 57645927) (leaf 127008827564131))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 58384705)) (leaf 53332689952847)) (.fork (leaf 53330676293663) (leaf 55810695))) (.fork (.fork (leaf 476933612333) (leaf 69825498701855)) (.fork (leaf 940910596906454227163330347068) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 125909315919971)) (.fork (leaf 16079734143533146123) (leaf 4407683))) (.fork (.fork (leaf 136905775554777) (leaf 55990941)) (.fork (leaf 70926620958785) (leaf 4571575))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4440525)) (leaf 1188499817268446144018875940960)) (.fork (leaf 990414902064898750246514917392) (leaf 53328528777233))) (.fork (.fork (leaf 435992208065) (leaf 132507191861423)) (.fork (leaf 437603017411) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4555257)) (leaf 1084509830362490931463398277174)) (.fork (leaf 1228113899115946189564484649072) (leaf 4571565))) (.fork (.fork (leaf 140202833862871) (leaf 4571545)) (.fork (leaf 124808194449539) (leaf 16084304263614980227))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 87421711769627)) (leaf 841863303177095435342177665044)) (.fork (leaf 136905775308983) (leaf 140203907735759))) (.fork (.fork (leaf 17044108140551) (leaf 124805778268291)) (.fork (leaf 124801482793059) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4424189) (leaf 435857973953)) (.fork (leaf 4497955) (leaf 53385567))) (.fork (.fork (leaf 123709622509781) (leaf 451160662759)) (.fork (leaf 35737953542169) (leaf 58384737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4555261)) (leaf 436126442177)) (.fork (leaf 4530727) (leaf 4440549))) (.fork (.fork (leaf 51809779796) (leaf 4555191)) (.fork (leaf 4424149) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 138003542139035)) (leaf 473980461859)) (.fork (leaf 52212482138) (leaf 85218258280459))) (.fork (.fork (leaf 4424109) (leaf 66528037642343)) (.fork (leaf 464718308107) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 66528305913909)) (leaf 1109271653573455062324326301760)) (.fork (leaf 68727060930605) (leaf 472235418401))) (.fork (.fork (leaf 4407775) (leaf 698225385127853240133640929290)) (.fork (leaf 434515632827) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 673) (leaf 4407803)) (.fork (leaf 583) (leaf 95118829920301))) (.fork (.fork (leaf 42334217707533) (leaf 134702322065461)) (.fork (leaf 4555181) (leaf 4407755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 120406926254107)) (leaf 70927023743073)) (.fork (leaf 117111747322053) (leaf 56335047))) (.fork (.fork (leaf 4588009) (leaf 172)) (.fork (leaf 86322065793051) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 136903762026697)) (.fork (leaf 1188499817268455153417153937504) (leaf 43433863553039))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 62128917192721)) (.fork (leaf 35736342749201) (leaf 1242968575382764907675556167798))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1262776220732490710621275799678)) (leaf 123709890928845)) (.fork (leaf 439213826761) (leaf 50467438656))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4424141)) (.fork (leaf 457066963705) (leaf 1138976170440675999679115264076)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 812149115899509319876720771140)) (.fork (leaf 138003407855771) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 44535388905489) (leaf 136904298930389)) (.fork (leaf 136904835801289) (leaf 35736342732825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 812149115899509319876720754696)) (leaf 58384685)) (.fork (leaf 457201197817) (leaf 139104127590573))) (.fork (.fork (leaf 67626072629275) (leaf 54335955)) (.fork (leaf 4506055) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 657)) (leaf 70926889394241)) (.fork (leaf 4432411) (leaf 123709890863261))) (.fork (.fork (leaf 138003407790235) (leaf 4473289)) (.fork (leaf 66528440279095) (leaf 1218209169838954549289179250796))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 137997098901595)) (leaf 111610833232003)) (.fork (leaf 139103322218653) (leaf 125906229502117))) (.fork (.fork (leaf 62127843418129) (leaf 14844413698051)) (.fork (leaf 58384647) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 52828443) (leaf 463241732871)) (.fork (leaf 70927023611969) (leaf 68725987057749))) (.fork (.fork (leaf 4489697) (leaf 4407751)) (.fork (leaf 4588031) (leaf 15971647750865510403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 140202699514015)) (leaf 673482905652376172523805573128)) (.fork (leaf 48051224604) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 68725718491165)) (.fork (leaf 123710025162959) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 140204577906811)) (leaf 455590388467)) (.fork (leaf 121509793800269) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 17043571204103) (leaf 128107668906121)) (.fork (leaf 4440531) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 62129856897071)) (leaf 58384743)) (.fork (leaf 1143928535577249675705230868558) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4440523) (leaf 96217938927759)) (.fork (leaf 1010224360840251973481320841240) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 4506029) (leaf 24740957888517)) (.fork (leaf 46734143692805) (leaf 42280214599))) (.fork (.fork (leaf 4358513) (leaf 1193447346517305449837751713954)) (.fork (leaf 1084509830362490931464203714614) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 124806046703747)) (leaf 629)) (.fork (leaf 575) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 136905775456473) (leaf 4522391)) (.fork (leaf 473846227747) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4243805)) (leaf 1143928535577245169356555534414)) (.fork (leaf 1158785629363652716749034520660) (leaf 136905775325399))) (.fork (.fork (leaf 44964896879) (leaf 70927023825007)) (.fork (leaf 4587977) (leaf 43435608825863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 437468783299)) (leaf 56892171)) (.fork (leaf 35737416622125) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 106115288719541) (leaf 26941189365777)) (.fork (leaf 767577834835439090877182820374) (leaf 4522495)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 58384669)) (.fork (leaf 4424181) (leaf 137997233135739))) (.fork (.fork (leaf 4473237) (leaf 134702322573365)) (.fork (leaf 53331750412361) (leaf 99509359386645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 18144022454287)) (leaf 58383297)) (.fork (leaf 95115071037453) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4309357) (leaf 1247920940039705221737177612408)) (.fork (leaf 69826572574767) (leaf 26)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 470758843163)) (.fork (leaf 53331750035473) (leaf 53689057392))) (.fork (.fork (leaf 107211712913411) (leaf 54483429)) (.fork (leaf 139103322218701) (leaf 4538831))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 931005867666333557036501762104)) (leaf 4571537)) (.fork (leaf 1005271995260933923337441165334) (leaf 4473299))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 43085619283)) (.fork (leaf 54494462076) (leaf 970595771292620742025836265480)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1064700371882249584611865968782)) (.fork (leaf 101716973494325) (leaf 4374811))) (.fork (.fork (leaf 70927023349823) (leaf 1138976170883411369896294056012)) (.fork (leaf 136904298930377) (leaf 121510330736797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 69823216607263)) (leaf 121510330736837)) (.fork (leaf 4587981) (leaf 4456929))) (.fork (.fork (leaf 69826438094895) (leaf 70927023808625)) (.fork (leaf 665) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 53975463)) (leaf 871577492225609516479488393296)) (.fork (leaf 464449839883) (leaf 4538781))) (.fork (.fork (leaf 66526426882073) (leaf 46732801155093)) (.fork (leaf 68725718556749) (leaf 4538849))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1158785629363652716749034913876)) (leaf 861672762837928402911926845468)) (.fork (leaf 4571549) (leaf 43354087511))) (.fork (.fork (leaf 48934106603593) (leaf 139103053717709)) (.fork (leaf 24740152582149) (leaf 4440477)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 792339655980340863884071403552)) (.fork (leaf 136901614297269) (leaf 56695539))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 44025258081)) (.fork (leaf 56171187) (leaf 85221748859011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 57629541)) (leaf 445254361817)) (.fork (leaf 1247920940039705221736103870584) (leaf 87421577519247))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 48185458718)) (.fork (leaf 68727329169461) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (leaf 54860307) (leaf 123710025162911)) (.fork (leaf 4506031) (leaf 4465183))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4227345)) (.fork (leaf 98416693764227) (leaf 4424089))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4260113)) (leaf 1153833264669796396540917596242)) (.fork (leaf 58022805) (leaf 47782756376))) (.fork (.fork (leaf 48453926946) (leaf 4522493)) (.fork (leaf 54303183) (leaf 55630449)))) (.fork (.fork (.fork (leaf 4538837) (leaf 822053845287149898848545570828)) (.fork (leaf 130) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4473321) (leaf 4522489)) (.fork (leaf 439079592649) (leaf 125908377215173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 693292363247137775041065943048)) (leaf 822024830477183337389646970892)) (.fork (leaf 140203907735727) (leaf 55417431))) (.fork (.fork (leaf 4588005) (leaf 85221614641283)) (.fork (leaf 52883652708) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 56924943)) (leaf 846815668756404478836625424406)) (.fork (leaf 95117218521101) (leaf 460154348287))) (.fork (.fork (leaf 4440533) (leaf 53401953)) (.fork (leaf 54876693) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4489631)) (leaf 990414901474535384244131266576)) (.fork (leaf 56187573) (leaf 51132995575837))) (.fork (.fork (leaf 53926305) (leaf 1208304440598833875863278518376)) (.fork (leaf 822053845287203943693542785036) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 54139323) (leaf 1119161876109595754168954421316)) (.fork (leaf 56908557) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 623) (leaf 466194883345)) (.fork (leaf 4587989) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 29139004465157)) (leaf 136905372803301)) (.fork (leaf 51132995575877) (leaf 54319569))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 18144022437911)) (.fork (leaf 80814775779332) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 1129071441495734758279361364040)) (.fork (leaf 62127843385361) (leaf 66524816023605))) (.fork (.fork (leaf 120407060602907) (leaf 478410187567)) (.fork (leaf 4522397) (leaf 53332287348821))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 85218258296859)) (leaf 911196409186092209084383756336)) (.fork (leaf 4588017) (leaf 116008879808643))) (.fork (.fork (leaf 49796268086) (leaf 68725987057741)) (.fork (leaf 645) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 53598585) (leaf 56351433)) (.fork (leaf 48934106505241) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 58203051) (leaf 51129237069837)) (.fork (leaf 120407194820635) (leaf 62125695688749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 128107668906183)) (leaf 4588001)) (.fork (leaf 4473239) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 470893077275) (leaf 113811198828687)) (.fork (leaf 85214231748619) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 871577492225609516479219892256)) (leaf 1163737994057491022557568221270)) (.fork (leaf 136904298930329) (leaf 69825498701903))) (.fork (.fork (leaf 134702591025205) (leaf 18144022454295)) (.fork (leaf 4506061) (leaf 4211019))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 54843921)) (leaf 4456927)) (.fork (leaf 53332689936415) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4587983) (leaf 452771472107)) (.fork (leaf 54532587) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 87421577486363)) (.fork (leaf 96218744217647) (leaf 4555249))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 70926889590897)) (.fork (leaf 66526426865737) (leaf 70927023808609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 66524279119897)) (leaf 461765157637)) (.fork (leaf 99515801968661) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 42145980485) (leaf 472369652513)) (.fork (leaf 35737953558581) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4456849)) (leaf 118211393167559)) (.fork (leaf 437334549187) (leaf 54155709))) (.fork (.fork (leaf 55614063) (leaf 18143888236557)) (.fork (leaf 98) (leaf 53328528744465))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1129071441495734758279226654792)) (leaf 4456953)) (.fork (leaf 443643552467) (leaf 4505987))) (.fork (.fork (leaf 52228882915343) (leaf 681)) (.fork (leaf 812149115899509316028228730888) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 55433817)) (.fork (leaf 48856629288) (leaf 100615985504407))) (.fork (.fork (leaf 53330676293661) (leaf 55530236715013)) (.fork (leaf 1005271996146377638875499642902) (leaf 990414902064898750246649167888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 53331750412305)) (leaf 454248047345)) (.fork (leaf 68725718556701) (leaf 58384657))) (.fork (.fork (leaf 54696447) (leaf 136904835915977)) (.fork (leaf 56628003266567) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 473711993635)) (leaf 54122937)) (.fork (leaf 4588027) (leaf 48933972287513))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1158778375661147563935220793428)) (.fork (leaf 52229017165851) (leaf 121510330671253))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 633)) (leaf 4571547)) (.fork (leaf 66526426865689) (leaf 4538829))) (.fork (.fork (leaf 70927023808577) (leaf 66526963769417)) (.fork (leaf 615) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4301323)) (.fork (leaf 53959077) (leaf 54712833))) (.fork (.fork (leaf 4473317) (leaf 442032743119)) (.fork (leaf 1143928535060736335292688089166) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4465183)) (leaf 4407799)) (.fork (leaf 140204578660475) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 62125695672337) (leaf 55024167)) (.fork (leaf 80823433846787) (leaf 58384753)))) (.fork (.fork (.fork (leaf 154) (leaf 4456945)) (.fork (leaf 4538777) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 123709622493337) (leaf 1188499817268455153417690808416)) (.fork (leaf 40669405231) (leaf 445120127705))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 54499815)) (leaf 61029942616163)) (.fork (leaf 53823291506) (leaf 226))) (.fork (.fork (leaf 122) (leaf 55777923)) (.fork (leaf 58186665) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 39033669476355)) (.fork (leaf 4506001) (leaf 136904298930391))) (.fork (.fork (leaf 106115691372719) (leaf 70925010083873)) (.fork (leaf 53332555767885) (leaf 5021876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4366867)) (leaf 4358525)) (.fork (leaf 53795217) (leaf 734096635537178628))) (.fork (.fork (leaf 107213323526147) (leaf 476799378221)) (.fork (leaf 871577492225609516479488393248) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 980510172086854270676569718796)) (leaf 136901614280857)) (.fork (leaf 120406926319643) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 56711925)) (.fork (leaf 4407731) (leaf 46574649350))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 130304812884013)) (leaf 134705544077493)) (.fork (leaf 911196409186092210184164016208) (leaf 4473271))) (.fork (.fork (leaf 131404458746027) (leaf 5021748)) (.fork (leaf 55401045) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 4489629) (leaf 46440415236)) (.fork (leaf 458543538941) (leaf 4342045))) (.fork (.fork (leaf 58384665) (leaf 871577492225609515379708264480)) (.fork (leaf 1208304440598833875861399470184) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 69827109511223)) (leaf 985462536780692576485103419406)) (.fork (leaf 137997233119323) (leaf 4334095))) (.fork (.fork (leaf 53330676293657) (leaf 1109271653573446052925511303232)) (.fork (leaf 121509793341517) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 58384767)) (leaf 31339772813337)) (.fork (leaf 4407711) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 53565813) (leaf 56498907)) (.fork (leaf 134705812644067) (leaf 4555241))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 56515293)) (leaf 95115071070253)) (.fork (leaf 124805644050563) (leaf 4407707))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 475322802985)) (.fork (leaf 5014110) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 35736342700049)) (.fork (leaf 58384761) (leaf 53332555735117))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 139105066262651)) (.fork (leaf 140202833862815) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 135804250415303)) (leaf 53330676293649)) (.fork (leaf 1134023806189555049689116655690) (leaf 4440469))) (.fork (.fork (leaf 56630687899719) (leaf 43488321625)) (.fork (leaf 66527500755017) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 86322065875085)) (leaf 4440493)) (.fork (leaf 118208171548823) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 139105067245789) (leaf 42414448713)) (.fork (leaf 46732801122309) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1228113899115955198962762645616)) (leaf 42336097181701)) (.fork (leaf 1208302022488926717672722595944) (leaf 4440499))) (.fork (.fork (leaf 94018647187587) (leaf 62129722466349)) (.fork (leaf 35736342732817) (leaf 56154801)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4268551)) (.fork (leaf 101716972740661) (leaf 4555259))) (.fork (.fork (leaf 4571573) (leaf 4587979)) (.fork (leaf 4440573) (leaf 4522395))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 464584073995)) (leaf 85214231765019)) (.fork (leaf 50601672770) (leaf 5014111))) (.fork (.fork (leaf 56367819) (leaf 742796666782183246296282071052)) (.fork (leaf 56531679) (leaf 119311441764563)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 89620063739907)) (.fork (leaf 931005867408065628105368862776) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 130307497500845) (leaf 4522487)) (.fork (leaf 911196408632676376074215096368) (leaf 58219437))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 70926889590881)) (leaf 18144022437905)) (.fork (leaf 69827109511271) (leaf 128108474425541))) (.fork (.fork (leaf 4571585) (leaf 69827109511255)) (.fork (leaf 4456887) (leaf 4489713)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4506089)) (.fork (leaf 121506572230797) (leaf 140200686117023))) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 89619526868995)) (.fork (leaf 4440557) (leaf 53332287234073))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1010224360840251973481320742936)) (leaf 4522491)) (.fork (leaf 4522423) (leaf 463107498759))) (.fork (.fork (leaf 99509627953203) (leaf 4506063)) (.fork (leaf 136905372803273) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 33538661785629)) (leaf 85218258313243)) (.fork (leaf 4456905) (leaf 432904823479))) (.fork (.fork (leaf 112706183635021) (leaf 70927023743087)) (.fork (leaf 827006209981051255601953816590) (leaf 87421577420827))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 836910939368709853920291733522)) (leaf 53942691)) (.fork (leaf 53008689) (leaf 54628696190))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4424117)) (.fork (leaf 72019286728707) (leaf 52642485)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 14844816416771)) (.fork (leaf 85214097530891) (leaf 123709622395033))) (.fork (.fork (leaf 54663675) (leaf 136904835899593)) (.fork (leaf 123710025179351) (leaf 457335431929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 2 1 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53762445)) (leaf 140200686117039)) (.fork (leaf 127008828317795) (leaf 53188935))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 38655893521)) (.fork (leaf 970605443289509498214958530568) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 841863304062557166928214392852)) (leaf 25839664226311)) (.fork (leaf 68727597867061) (leaf 62127843434569))) (.fork (.fork (leaf 42682916941) (leaf 4276553)) (.fork (leaf 70926889607285) (leaf 62126769446957))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 132507057823917)) (leaf 250)) (.fork (leaf 44535523123217) (leaf 112705109844037))) (.fork (.fork (leaf 4538779) (leaf 62128917192783)) (.fork (leaf 139100905971885) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 41877512257)) (.fork (leaf 55073325) (leaf 4440541))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 4424081)) (.fork (leaf 639) (leaf 1247920940039705221737177874552))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 58039191)) (leaf 4424157)) (.fork (leaf 1168683104938148213610415063128) (leaf 51272843340))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 55827081)) (.fork (leaf 1059748007188411278803332268172) (leaf 70925010280481)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 585)) (leaf 53331750412365)) (.fork (leaf 70927023825015) (leaf 70926084087873))) (.fork (.fork (leaf 44535523156041) (leaf 4440517)) (.fork (leaf 1015176725534081272640691126410) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 112713163448397)) (leaf 30238650343447)) (.fork (leaf 4407767) (leaf 139104933028021))) (.fork (.fork (leaf 43756789853) (leaf 4456919)) (.fork (leaf 139103053652125) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 72018749874179)) (.fork (leaf 861672762837928402911926845516) (leaf 72019286777859))) (.fork (.fork (leaf 453979579121) (leaf 39192829977)) (.fork (leaf 58006419) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 4506057)) (leaf 96214716899343)) (.fork (leaf 70926889607261) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 16079800114231795843) (leaf 58384727)) (.fork (leaf 132507057627309) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 4407763) (leaf 67626341195803)) (.fork (leaf 105015642808479) (leaf 455858856691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 931005867666333557036501631032)) (.fork (leaf 52822711) (leaf 53331750395921))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 7129)) (leaf 452368769771)) (.fork (leaf 122609976598687) (leaf 124808731320451))) (.fork (.fork (leaf 95111044505613) (leaf 53746059)) (.fork (leaf 4407703) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 35737416605713)) (.fork (leaf 4325725) (leaf 4522393))) (.fork (.fork (leaf 444985893593) (leaf 470624609051)) (.fork (leaf 955748349207967563039883952259) (leaf 53025075))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(limitC h true)⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 113810124972175)) (leaf 51944013910)) (.fork (leaf 136905641205941) (leaf 4505999))) (.fork (.fork (leaf 4424173) (leaf 1124119076506712518494186946630)) (.fork (leaf 35738356211759) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 30239724199943)) (leaf 671)) (.fork (leaf 29138736029701) (leaf 467671458581))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 47245819920)) (.fork (leaf 99509627953173) (leaf 72019286745091))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 70927023824991)) (leaf 99513654485013)) (.fork (leaf 57105189) (leaf 440556167885))) (.fork (.fork (leaf 140204578889951) (leaf 18143888220177)) (.fork (leaf 4522421) (leaf 57072417)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4522465)) (.fork (leaf 655) (leaf 29139004497941))) (.fork (.fork (leaf 51407077454) (leaf 35738221977645)) (.fork (leaf 45501833335) (leaf 827006209981051255601953849414))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 53332555702301)) (leaf 931005867666333555936184696888)) (.fork (leaf 58384725) (leaf 57252663))) (.fork (.fork (leaf 57285435) (leaf 127008828055651)) (.fork (leaf 1228113899115955198964373258352) (leaf 451026428647)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 53582199)) (.fork (leaf 123709622509721) (leaf 96210421899279))) (.fork (.fork (leaf 4424177) (leaf 140200551833775)) (.fork (leaf 55253571) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 140200551833759)) (leaf 47832446984199)) (.fork (leaf 4489725) (leaf 54893079))) (.fork (.fork (leaf 450892194535) (leaf 4235779)) (.fork (leaf 4407759) (leaf 1084509830141125496230477217846)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 122606218076311)) (.fork (leaf 140204713140347) (leaf 648721082183211673325238550535))) (.fork (.fork (leaf 461496689413) (leaf 58384765)) (.fork (leaf 1138976170883411369896697167948) (leaf 117110136348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 43433863536647)) (leaf 123709622509769)) (.fork (leaf 4440475) (leaf 24740957921293))) (.fork (.fork (leaf 55450203) (leaf 440690401997)) (.fork (leaf 455456154355) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 47832447000599)) (leaf 139105067180253)) (.fork (leaf 631) (leaf 679))) (.fork (.fork (leaf 69827243728991) (leaf 4243789)) (.fork (leaf 1247920940039705215139034103928) (leaf 1178586625400023222798062420060))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 99517815234611)) (leaf 55056939)) (.fork (leaf 45636067449) (leaf 38521659407))) (.fork (.fork (leaf 139104664330421) (leaf 1010224360840251973481186525208)) (.fork (leaf 66526426767385) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 56630151028807)) (.fork (leaf 30238247673863) (leaf 48930482233367))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 47830433718279)) (.fork (leaf 69827243532351) (leaf 1109271653573455062323789299776))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 47380054034)) (leaf 55958169)) (.fork (leaf 99516339658901) (leaf 4456911))) (.fork (.fork (leaf 106115691307167) (leaf 125907840344261)) (.fork (leaf 792339658304644129070137081888) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 69826438291503)) (.fork (leaf 4473335) (leaf 53614971))) (.fork (.fork (leaf 56548065) (leaf 66526963769431)) (.fork (leaf 57088803) (leaf 140204578889967))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 458677773053)) (leaf 53332287332425)) (.fork (leaf 53332555767837) (leaf 452637237995))) (.fork (.fork (leaf 4506083) (leaf 99513654485043)) (.fork (leaf 4505993) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 673482905652448238364382052360)) (.fork (leaf 4432411) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 135804653068499) (leaf 1129071441200555326253214793800)) (.fork (leaf 45631544647683) (leaf 4473303))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9044f34a7d93ce1a044f44a7b93ce0ec44f44a7993ce060c4f44a7793ce0bd44f44a7593ce00344f44a7393ce17544f44a7193ce191429c4a6f8b62018a536c7ef13cd29ae2a089e694d308fc4f34a678b62222a532c5b10ee9298e2d8832694c316c41fb82ec94bf0cb44f44a5d90b227a252dc2a713d129664f480250461244648889e894af27a42e7823094ab208c4f44a538d7a27a2528c3e913d1293e3b889e8949b12ac4f44a4b864627a2524c9e70bb227a2523c9e705b627a2522c9e9089e279a521c9e90faa279a520c9e90cc2279a51fc9e7071e27a251ec9e90142279a51dc9e91062279a51cc9e90afe279a51bc9e90502279a51ac9e910be279a519c9e90ca208c2518c9e90446279a517c39b13d128b605389e8945720f44f44a298b1a27a2513c28f13d1289636789e8944716c40c549f393e603f2510c6b70475287e174842093bf277c24c8272940f1a5c4f48911121a27aa502c2d31296251c502864f107e12bc45b89fb0b3a281c2004a1b93fe27e4223871d104e025c257885513c928763b5858b08aa286425a8389143a277c4d48a0d05320e6413982dd09320844081812f14352876136831504e5286e2a88a10943326a42788a12942f08243268999133a1d5a50ac4f11356284e3478a1192360c72506c9db10ee24bc49681fd029216f44f04a0f93f2238446f88d9141e237c46c8a05044a25944b48a0d0a59283e41f896712da089429685d3012d283645985d303c2282e4138a09895e2152503c7a106b128164fc82d3012e193c2e984af0a5a21544b789ed83c222ca457c7d30a4e08a2459c7f7116622b4457878b080201b41db48b393b21d1c062868700da1e2c4598400940727fc4fc8a03088e209c257871d012e279442a81e100da27b420088d312d208924f6c577088e209c25780970e3a27b2501c9f913fe1c74223809711ae2374500c22512ca14b24ffc57713f306ac4fec6e903c21fdc4fd89fd115e22cc4fc49fd93fa091c31386e90546078441f806d128610024fec0c5076e1d1c4ec88ad0f1527ee45888b513f327643c589f78d0e1d1a4fac26d062a0e224f9c38105a6037431e887309a202b43f280bf0e8127c61c0897112d62234013851f0a5a234c11249ef86b210024f6c52d13ca25bc42a840103c201b24f5c1e3009d279e3f989e693d3152c4f3c63b06d527964f288d311b608944b3883e93cb14b44b2896d044a235441f49e386ea24ac32349e186ea271432349df902e27763dd89db90ee0b024ecc5b10995275e2e0846693ab1c2423349d3829e119a4e8c7bf08cd273e24f8466939b066c23349cb839a119a4e4c467046605ca4e3c4670e7205ca4e2c46705de05ca4e1c4c10a7127060dd8538937f181429c49bd866e14e24ddc0450a7126e64338538936f19ec33949b5875619ca4d9c0bb0ce526c62f28672935f19cc29783a2935b19cc11383a2935719cc05583a2935319cc42083a2934f19cc36883a2934b119c0c280b29347119c17c80b29343119c00780b2933f119c44c80b2933b19cc33b82ec933719cc1d482ec933319cc05c82ec932f19cc39e82ec932b202429c4993862e14e24c8c539005608c24c7c539109608c24c6c539052208c24c5c5390db208c24c4c2ed00fe19ca4c3c2ed102a19ca4c2c2ed0ad219ca4c1c2ed04d619ca4c0c4ef016525fe31680b292fb0bec059497b802202ca4bcc89b016525de1cb80b292eb02cc41c873492e702cc145873492e302cc1fe873492df02cc3c3873492db02cc261873492d702cc0de873492d302cc19c873492cf02cc023873492cb02cc434873492c702cc33e82ec92c302cc1d682ec92bf02cc05e82ec92bb02cc3a182ec92b7174429c495985a214e24abc71b0a71255617684450165254e176815b0165254617687cd0165253e176851d01652536176810b0001252e17687810001252617684bb0001251e17681b50001251617685fb0001250e1768333000125061ef8172927f067c0b9493d909e05ca49dc59502e524e614b8172926f08dc0b94935874e05ca499c173114a119a498c1730bd6119a497c1730456119a496c173108a119a495c1730daa119a494c3610461249e2ad8230924b096411849238e7e0e8a490c4730745247e1d187890ce524761d184c90ce5246e1d183690ce524660b981050e69245e0b9877d0e6924560b984b70e69244e0b981b10e6924464438230921f04cc118490d8f4e08c2485c4f7046124263fe8230920f1554118490584aa08c2481c23100b614e2480c53b046123fe11882350a7123f6118846b0a7123ee11881770a7123e60b1873491ef0e4c39a48f581461cd2479c8350e6923c62c1873491df17f439a48ed90c21cd2475c5a30e6923a639a80730165239e39a8801016523962ac873491c71cd434c80b291c31cd406a80b291bf1cd424380b291bb1cd418180b291b71cd400d80b291b31cd443e80b291af1cd416380b291ab1cd438680b291a71cd421d80b291a31cd41ff8000919f1cd42638000919b08c414e85389197048411848c98f3208c2463c4e5046123160ec82309187187c11848c1869a08c245fc00100ca1cd245ec0010a8a1cd245dc4f3000122e6000876705d922de00086d705d922d6000878f05d922ce00084d705d922c6000834705d922be000805905d922b600087eb05d9) (q (ReplayFast.packedGroup 6 0x4ec12e801d0a2e1db45108649143a2d4a5ecc9c513eb0dd44fa827296372c6c3984bbb827e2eea5ebc13f01f62eec57f887097532aac4ca8ba908512f565558995084e087422c885b17a72c640034acf87a22b3c2964bd1943e22825d5caab132a0ed45d54b378ed612d459b838896bf0e745af82e2977b2a9c5de4bcf8c9203ca5e6c2ff011d2cde4e48b36979729ac3bf855e966f2cdc495864704e62b445e4c31503fa09b25e3ca5f114d2f161eb83730a161c144f14bc393a213d259fc91b167d2f0631c80d6977f1d3c22a4bbb932a2eea5dec6e30d752eee555872c974314a45d04bb997360e2425a876a942326ac5958a10976f2ae44534bb588a205ea5d9c4130cf12e864cb899913362e645d083d297472b245d14bb1943211525d1c59917452d5e5ab823a975f2b2c3214bad89fa1a740e74b6996d21daa5d5c42917532bfc2954ba78e8219fc22f4ba5810e0dd44ed856a963f2a542e38b1e974714345894ba195de15e25cfc4fd079a1724102805f011621fc30b87130eb61ebc5a38119094208e41c8809917312e7650a8454973710d40fe826d062a09ca5c7c3bf171e13c25c5cb7909e20efc16e858b0732115414c874f171618ba5ccc3ef132203fa592c47716492c8e0b78b2296b32d6400949df93be148a50dc1f714352d6e5ad822096572cac2a849e1886a2782502c82d112609ca59fc9a9063a1dac13980cd112618bc41685f6960b068c27183af05ce19bc3698343085a2c1459f82630c3a12bc252823b15fa27fc5024b978476129430e4b9585d212825c9cac30b9624f40c94b9186de0bfc1a04b8f84e61dac5c6c31516d12e2e4e3837504e61dac28585f707ae224c4164b5786762d5a5c4c71306f12b5650c8ad504e52d965b28618970f2adc59a4b05960a286a5c2c3b30a02069a5c1c2e90b092e061eb89e186e6142c38289e096ff08642b64b1f94e22c7a5becab30c052dee17487fe94cf253c5334b7995aa09ca5bbcad504e52dd632c86b496e7098c2e94b37966e09ca5b8c42307992dbe356860c969b17245a64b6d843220da5b5c5f70c5d2da61c484b496072c0c3f24b67951e1da25b2c6ad09652d8e1a082ff04ad2d86131811300a214125afc11300a21eca4f4caa713d12d7655d80e693cf20ec43549e986aa188c4f4810713cd2d6e44e8b59849e2cae0978b2b13be08425a3c08b0e262d1c3ad4b5789fa03cc1e68b558b92192259ecb3d0a092d3e2e48b4e96a7172419d8b5189fa0f325a7c2050662017a5a6c20500bd2d2e18a89dd010d2d263eb86c2968f13f43d783cd023217245a182050472017a5a2c4510b512d0e4268a7d0b252d0633786d2967f209c22383d10f662cf60288741022619fc22f839c96770e74089805096730bfc0984b37938e0dd44fac76b13b627d425a4b05960a07da59ac963133a268c0bc4b33819a1f72598c7e5165f18f405684d110e52cb634784549657040c3b54b298332264a58fc06110c62c7c30c4b2795920eea592c5331647210c0e385b506da286a590cacf07a218f443984d1015a1f9405f861d0346129427183af0cfe0b9c22f866f073a1b4c089834300a20504282881104c6009c2e98381104e03f425789e50f4227ec41f885503c22bf411d4b1f8d5a0a1a58ecae70bc12c6e174877a96330fc40804b178e8205f433f872e961b2c34456878b076e280c1e8863d10e6134405687e5017e1d0258ac93106912c4e3a588fd04952c4653889ab13520b842f0828510661b2424d8a61129e254c4c948c191822a8415e8b0f827a23cc0f84b0d93b21d1c0628a0307a218f443984d1015a1f9405f8740961727fc41f4b098c7a1d0443980bf09a21f940564b07895e193c1124b0590e6134405687e5160702fc3a04b0192162a841ad81f095ff0bc4088878c93df2b24294885a93f722dc4f789fa93cb0b4c2ce8329095e209c32785d313c92bf64a388b295f71f5c0c04aeb92b22be457587e295f325644e183b50d812bde4ac899b132e1f8c575877895eb1ab44144af382020fc42674af183121d34419860d08512bbe17f836e95db1f5c1784aeb90521ab44514ae988a211d2573c6ad03392b96306878d10661f5c3a682f1031229dc2954ae38b0a0ba40054ae185e60fc40034a059296251c41f88b711b627ec2008a0506b227943d085d315be1672505c8d311aa14b441f85d314152b7e41384ae93ff21540f04a1b8926286c3b0815d13fd286e50d816d03c22b764a288b2942713c45094adb86ea09cc4ed8ad984da0c5256bcad10c8d2b560fe826d062a0e2425a876a95a70f5c285837495a321dc2de49db93b605224eec9dd01012b3e38e89fe93f3025c4fc49fd8eee27f2566c56304bd2b2e34f83ce959303643ae4ac7891e0652562c30d00452b0e44285cc95830b3c38c4abf8882055a55ec7cb0a352aee104864c95730df40484ab7904215d255ac3e701f12ace19080389563214c2cd4aaf853e1b92556c41502452aae3cd84e6955307743104aa786a601a2552c8970bad2a8e16c872095431f4c2934a9f842a197a54ec44b13cd2a6e0af89e695331f444f34a978a42279a54ac20f13cd2a4e32b89e6952316c426e4a8f93ce0d9c29c4a8d93ce01e429c4995932a279a545c48b13cd2a2600f89e6950f22044f34a85859a279a541c71513cd2a060aa89e694ff) (ReplayFast.packedGroup 6 0x324e561848c99232b0c1854c8f959a0aea646cacd0b6d322e558807499132ac41b14c8795622012642cab103d5320e524871e99032ad41c34c7f9592032263ecac908f931ee56185ca98f32b0c0104c77954207c263acab109f131ce558863498e32b243454c6f95421ec2636caa1084931ae55084fe98d32a8409e4c6792661ac25ffcab50f9d319655a865493bb29c40304b8d956217fa568cac9007d2b564998878942b295c50a4b15933e2afc3cf4b3f932a2cfa5b2caab16c930be4888c2e941b2ae45064be395622f8a5f2caab17c92e8e1588ba2940f2aac5034b4395722d0a5fdcacd17f530b65528c2c94df25745374a239466288a52cca591629301e5668c0698372a9460d4a0f95721cdc522846896272b2458948c1921e23025ddca87177530ee61d833c96ff26545438b3e9827304c5bf8455141e073a582cac905512bae550899b132e15945754c13929a05b43998c1301162c141714c1392e2287419d84fd079a21fc6098ad510a22b244938641121211f256ac851138a2b5456886470ed62e344ee8971143a0cec27e83cd0a1a161c0438a9317c22424632808b10fe185c4938bfe98cb25340b68b0505c5318e08c87af0eb52dfe300890915921ccc4938bf897c324c44cd899715f22f845bf838298272a8430b89c30aca2bda507ca2112e2287419d84fd129a05b406b869d0c721c4c435808b1076068c3a0829909c619fc6098a0e98c30fc42834c5f860e298a62ecaa50a62002c17982e907e21084267880713021bf262dc7e106b9316655c87e10786229a50acaab009e07d42664b61958a1a6a61aca6b186928064fd84af129a2804131816c93cb2a9c35d49f1954e0f924eccaa104a214c261ec8a1132a2cfa598cb310c3a1d040d184a509c630f44ec89f10cfe078407e845f13ca0e745b0816c982326f43bc49f18e8227c433f8c110d45284650882dd0b160e6422a8299166e285262bc8a118ab0ba43254c53861208125f7c75f120a2fba628c6851731313e207875b0c0e18e2626c96712d222bc57185e714c20bfc3644c4b956a037a607c7111592270448e8a99181d22b612388ac97bb19bc369834317b9312600e8c4184ba278e09d8b8f837e2d6e5ad80a505ba2e3c13689e3077e31042784b25964a1d02623c2dd07312cc63a08b3113d931162d5807718871224510c43f180715cc4ffc9ff0696300a50cc11f117322e450c8b79144131065bc829891732cdc50c49ff806a187418f8b0d0475276657e823a93ef27dc4ec4c3f987e27fc45c88b2987f22dc61d883e987b253411d4b0d929a2c3261dcc3b187a02cc3d482ec987b30f439a870f016530f600087c505d930ee61d8c3d000214441764c3d8e6a0b240594c3b816604dc1764c39954e09843ce4c2b958a0a0c363869a93b72b3411649fb95fa07844a589470b3a21543d089fb107d280e4568a03129a0f440b64b2192d61dac4a68b210532276c1368b8d08aa20ec43586390eb61c4c04581a3115a280c0b683d118561d0259fcaab0a5530664cd899718312c864b2894d125a0dd4586861d006a15cc21f848900ee16ac49787410c8e2c8456887dd0a160f5c59f4b2192d625a44b386cd051a21ac14c863911be05b43ad852d0e26022c5904c379336266455a8494986b2ae44ce899702122a5c36e4c3195922a84294807b007e30c42984c338a860b9a5bcc92f125a2de25bbcaa70f3927e64fc822496cb295c06d89050385303e6078b6505513096566842f124616da4f6c0dd05a60e0407e897513ca27b260bc3350775284e4a6823b142603cc496892f0c92305c50a8c250c8e2b445bb4c17982e1722591c0bf16452cd655b873b166930c65a48180985f239c0db4bf990a22fe2616c63714ee201a615c4e30cfe117c5af4c2990aa13a2613c6e306c930965ec8a1498471b344354c21941e1d0459880dc983f18e43ad4b4b969609ca60ecab51332266c1324c1b87c228fc2b84c19937a1b0250cc4f1077e0b7405281bf0276097400e85170eda1adc324823b0b92286460bc3cd08aa13f42c5833a915b03141db87470f1622b44ec4b7996f230565ec8ad6942725344d58a1104760b7407986490b920f3427e833b0b160e6422a8299166e284a4f0c4a503ad28361eb8913122e24b44978a0d13c215ac117808714ba05d2609c2631823117c59dcb3b0a09280616988270c9e174c5004c0f94e214fc0304b8d84e62e3450c4c0d924a0c040644c0b932a2aac3964c099336265c4e1854d0d812b665068ad904e528260d184e2961b2c340b64a0b932a2aac3ef49e592ea25cc4b8896b05a6279450587a1044a27ec3278a09107d301e0298a410dfd278e4e489c713b707f44ed8ad113c5301655080f50d121be2598c0bf1661300e592874098030fc41794bff8c822c9a5fec04b0e4e13d24f5c9111556241452983c913d52fee1cf8a790fcd2fbe5558a5717dd2fe632083ba97ef1acc29e80ee97eb001c10c810117e72b244de821d10b52fc656489bd043a216a5f7c74914a21332571cbe315c622ba57dc2f115f622ba5f6caa501dd2dbe5b7819c97d72a8448384a702792fa63cb867897cf07f42b54be5932a14aa5f1c997133206e25f0ca8f076a270c3b44bdf932a1bec0b54bdd828220425edcaab132a22843bd84590d22216a5a9c2e90e61288614c8b5b037e))) (q (ReplayFast.packedGroup 6 0x2e9a6f4cd791a55379e5078b709bcb2c2c56e4de395be237c46c8cf91bc337646bd4ddf825a23fc3d24ddd91be23645004ddb9b0237664b28b06970324bc49684351701375e6eb88e111be23646c08b7312de25b44b288b3160e2c2a6ebc8e111b22b7c4fc8b1f92d2259c58588b298bb2b0c62e4af191ce2a3457849f7809a10043c5883f0b1e082c35f85f113ed2f5e5618a8717ad2b96555899515c92ea65618ba8923b2ac448e8b1e978f0134200878b107e0ca45e34dd5809a10043c5858f007a27da613caa51506309a6e9ca5715560c3c2664bf99592249c5fc4bd595922f52580c8c3160127be4dd89ee96cf24c4088881916cd33661f8828919b137461748891190533164738471049a3312651c2ff0716328a6e7c9310d5a0f6c5b34dcd8d5a0fec66c4dcb8d5a196c6514dc991ce1ab43a68cc49b8f24c40748b669b8b24c41378b669b8724c40418b669b8324c42b68b669b7f043c66c4dbd8b1233626ddc8e70d1a33126dcc8e7019633126dbc8e7077a33125efcaab17bd36d64af8aa304e936ce4af8aa301e136c656581fa9b5f2b2c0a34aaf955e26641004dad958226840494b7d92322df26d5c913157e11326d4c913157e0b5a6d3ca571556013a6d2ca5715560cfa6d1ca571556070a6d0ca57155613326cfcacb0f71268e4af8aa307c52ade55b89a308d936764cc8aaf0a1d366e555899508b1366655589950fbd254654f89510855365e55f899f03bd365655f899f024d26964cf8abf0c492ace4cd8ab3134a19926c9c99b1566269410d4d91956e23444234a67919a0fc42488a6694df28c417481d514dd363e02684010f1616745e34d8d94621ab430d8a6e9b172334356831114cd2a46556899715213626481862b026a18ca4eec91d07e213844ee4d87923a0ba40e989dc9b0b2474356861913b9360e48e811d13b928663a0817d1432150c2f44b238e822c8c0be4c338e8228646194b4185c62d041a1842c94370b8c50d80ad09a12dce0b68b730a592b3e567816c97bb2f740b64d8182da098c1694d7f82da0f442234d7d844a19b428f83ec93fb0894336864f13f92c96112851f01f92f265e48272988f0c74018868f0e512cae18e82991656311a5e7c31d00622cac2ee4b2d965a0c72599cb3306392d6614c803116b20e625c7c299077e311a4f3c9e705313116622828d0531288608c81cf14421ebc06b4c43988607bc08c4b7182322e3c5b849e393c615840e74bc1839e2f045104c418476185c6208309179d312611d805f18921f1c07949e1847619e44f08b2496ab08ec5aa80f29af714b406e85d29af3009c2964be797ce021a5adcb5b098a103a6bbc607081d314e30b805f1882314a4ffc61700be27fc43f83789aeb185c43f808a9807300c16586169713017c5c489fe93bf1dac35a89df09692dae5b5876a976700c41df85dc917322e45d94d7389a6169a4e5c1110db6272a4c9c11107b2264a6b8c111115135be08887aa9adb044428c49b187e205fc4d84d6b87e203944c94a6187e2198c5304d6987e213ea6b3c3f10e4935961f883049ac70fc40174d6187e20ab26afc3f10c1d35761f8837e9ab70fc41c14a7f85d2019c53f4d5985d20afa6abc2e903d9355617487229aa70ba433a4d5185d2080a6a7c2e90129239605486f511c92966405840b14b1353640581e49a9711c40ed8a7e9a9311c4354899292ef11c422989769a8f11c40b08a609a8b11c43e44ad585fe005c56a4d4385fe13644e54cd385fe0aac6694d4185fe19ac4bb4d3f85fe10ca69ec2ff02b134ee17f80b69a730bfc3ec4d3785fe171269ac2ff06ed34ce2b787829a63136c44a4d2f89b6167a696c66d041609e2695c66d07020fb2694c66d104e27f2456c83f0b1e0ca40944c29907e163c61488ac9a4f1ab43c889ca9a4b1ab43f88a7e9a471ab424d89929a431ab410f89769a3f1ab43734d1d8d5a0e9268dc6ad02c93466356859698cf22ac6334d178bde2962652c465194924062028900985f1b2c6174d1589aa30ba689c3450ddd288e02b8a229a23120456a4d0f878a2b52686c75515a9342e14989ca9a13101c4e54d078a8e29fa682c34f14fd340e42e8cd29a0301046694cff82ce25da67ec7db12ed33ee389808a99f303741694cf7870203f250dc873143527de20c89f6978f1e844fbc35913ed2e8655085850722002c22e4ae395622b8a5d5cac317552f6e5648bda95ef2a8457b4c5994ba31625fbcaa517ed2c3e5508b0e981b2b246064bcb954a2f2a55acab517412ae655c8bc695772aec3554cf595761272679cab9000533c6564885a99df2b242d04ced95920cba675cac3057133a655a826499cf2ad41e94ce5956a1a92671caa51039338655e821699bf2b141e54cdd95421f8a66dcaa10a613366481878499af2b142ae4cd5958a096a553caa701ed334e47486ec99a32a8437c4ccf954e1dba666caa70951332e55286b299932b342174cc795721022662ca8d0311330e55c86dc99832ae408b4cbf95720a5265ecac30b6532ee56186fc99732a941b24cb7958610a265acabb090532ce55d80d099632aec0c74caf9562218a656cab1037132ae552855e99532ac425e4ca7959a21d2652c91f0c29328e4c4809c99432a9c0924c9f959a14d264ecacd015d326e561888299332a940774c97954a09c264acac30325) (q (ReplayFast.packedGroup 6 0x21240e58b37143a0cec5e48eab111a0fd420f8331169635dc6318a531d92242c7398cf71a5a35e43958a29192d3b265298a151b4e2b5c00c8bd89d8f25c4762c9e7174e3b0e60f84e319f6068a5e3c94d19ee2e9c5e34ec1969233c275fcb5f14053a5e424890b11863a5c6d34ebd957e11e468a8a2d18c53aee5b48b9b10922f2446a89fb12962bf467b8d2b115a2894528890b118634546d38a15126e305275cc57915de339275bcaf50c193ad65c18ca89cdf25ac50e833b133a265c60f8c631cde35da759c30719513ac64c986529d43266c4cb8ea09d5f39146d34ead96f22cdc4f34eab929a30cc5ee49c993ce307a5e2c52919cd2f9e21c83010eb22f9a636c60118fd31ae63588fb18d9271e7368b3317362e045b48ba71762138c0d18cfb183e279c4e389c917893aa64618c769d4f241406d8da49d4b149474d4ea397e235d2750cb991ae93a7e1c68e9d94be345a74dca251196345274cc9291a2d3a5e51f8d149d2b27244e38bc91d1e2b6a59ec9fb15be25347484e939d2625c459e89e69d2727ec56f894d174e2cec748cb7311a638c2747c92b15ad3a364468d7d1a563a2e4698d789d13232c4178d149d0f027c68a8e8591fe345a741c9050ebe3692740cad715a539fe4cd8997137a1b0273ec0f518d539ee5b48b9b1092184c5bc890b13f62b7c4a68e7b16e62cec5d384e3034633ec60f89e71cee36943e08c6a9cf7184c48580f518d539e66e78463193939de5d88b69090a0b1460a8bc8978f2cec6c048c191ba236c4a588c1178e06946354e759336265c4de86c09ce7252c57e8dd5915a22c445a88b71ba939be7378b429c1b26a47064e71929a27ec6958afd18662f744468d2d129625946bc88db115a2da45cd86131ce223ec07a8c6a94cb2db46ae8a6517c539c65b48b9b0c26328a621ca1d06762c346218c631c0338044f34e6f952e39ba4c6c90701ea31aa651c90701ea31ba737c31901da35c45ca83dd151a252c5448e6f04d21d945908dc5131a328a737ca8913b5311e2788e6d1352311a736cb0d1846311460f8e009cd7116c5114ca39a9628d46514b3393522cca734c91b165932ce4ce8999196537b66f6888d11c2237c46c8b1f1af225bc4b68965116635f45854e6797b213c2732cb7909e1398e4868e5716bd39860268c3b1a8d233e6628e3099e723444678cf29943223c6504e5f884e366a72ec96912ce298258fcd2b163e27f26f2c4f116d22e6c39989b913be24246f24e5b91b2237c5b989f89cb30c3c6d14e5791722e9a72ac9d519d5394e4eb8cea9ca3271c67e4b1b993a2c6c5824dd994ba3232727ccf91c9e37bc56f8d2b1af61fe46ec4e4f9afe2b3c69489650ff227e2726c58b12362cac5968b3709e1392e17587331c3a16644928c0717b209ec56b4ad18a522b42724ce4513be391e2948cf09c8b1c2c0c88c149c872e2460f858b13ce0cec5988b51169939065b989f89c7f0adc4f24dfb9b0237ea71ec6c70366318c5c44e3b8a92324271cca51193138de2538bc69c6b2b146534e339ad63702718cd81160d38be141886f01c638545e687ad02e2309c53e89da9bc333e456f83b906b63782716ccd10f823692715cb5119f635d47158e1718c538ae5a88cfb1aea00246314e279b02389a714cacf1afe234c4fc4e2793fa38846944e2599ee22346bc88d31649388e45888b51b1d38864698b72988b308c6228c1f1c3f33ec5984e1d90ca16646384a598a4a296270dcb031435385e4648a2f144528462c58a1116f22e72610ccfb183e0cec6bb8b5118c62eb46ba8b4d0fc2065c0e88c729b9b2b541a08cba931f25ec4b289cf131e267c4c4898313562a2459f85e111422ed468f8d271a4a354450f8c55152e109c70a8dcd133e25343428c211c2e2da45cd89bd13be2a244e7899f167e1784693898912f6263c4c18d251492240c55f8e0517b130866108c1f19f62e5c5818a1a9b9b37346ca821d1c360a0c65c8db303521d946874e1b9512273c4bd8965151a25ac4c48983130a261c4d586851c362a244e7899112d626ac3428b3f000e17846008b191aba3364693821d18bd386e59f80070bc22ed458c8d5f1ac233646938d25043a109c27a89510ee633bc3088d0e9c2f267c5ce8e17129a279c60f8cfb172e2c0c50d4e1980f6337270bca1309c62e9c5af8de29c2b26244c280e313e138161808d16978b10d45e24c21984238147078b7913cd317e4578c5f19dd384e4b28adf1c122c0c6958b2f1c23031c6bd4e0f9356383648d8bce9c172c0c50d4e0999f2381e5818b2e9bdf30fc6f788b1116a363a702c9ab09e2311e48d8c469c072f645b48019169530866118c45183e3084700ccfb1bf12cce5b5891b16652e065c08a049bff35d46f2c86517f137f66f6888d11c2237c46c8dfd1bca37ba6fecd8111be23646fd4de59a5635f44b28d789bf734a44fe896516e5378e47088df1bc637ec46c896513f225b44708d7f1bc637926fdcdef159d37e60d18b9709c62cf659e8ddc995729a46554df79be22b6a6fac8d913f237b447088df1af22c1c4fd8def16aa2dcc6f9c4e316792e96497892d17cf2f9c5d28df1938a2b5a6f7c9491bc9250e45c8ba71676237c46c8adf1bc62cbc5818be91426376e6ed8b72985330a44a1858f0b3a04a24a1c943116537b661986a317ba2cec6f5ca1309c6) (ReplayFast.packedGroup 6 0x6047958d429e5f2ec459b894b128e266c4cb8cfd12ee356c58c8af917e2342a795cb4917e13cb67968565027e3cac66e4f2d97622cdc4a5894719fa33fc6008aed19ba0f046cc4f2b95c23662794caa10aca3172793c68518a23c441064eb597622cdc50e833b16a2280c7768d750346138c5d38b5e9a9f26644cb8d4f15120c1c75a8c3c9e4b249c5d88b6917361ccc4848e1c9e4719047834f21901a0d446334f1f94ba249c1c68ddf8b86345a53dc2c313a635ac53d89da9bd32ec45b48b9b10922f2475589fb1d5e3bf46f44c75957a33ec5d88b37143a0cec5a88b69173608bc4248bc9120a3b8c5288ec9142a2d2c56b85f907ea2f646318b4d126e28a4679c7e115713bde5788cb714fa07145a989da9d973bd476889fb129a3b2c5d88ba709c6068c67d8b37143a0cec4ab8e0d1e2e2eb460f8b5116d22e6c0588ef7169a065c6798abd05060abc0d98b4b1aee318c0e887e118e933ce5d88ba709c6068c67d8b37143a0cec4ab8e0d1e2e2eb45a88ef7169a065c5348b69173608bc1d080b115e22afc12280c31dfe2c8456d8c63126a087449487e119e6377c1ae88bf11f623240e0881f0f2a3c7c5d88ba709c6068c67d8c1f16d22e6c117867110922f2459b8a1d1d922d2c7908a3f14962edc50c814d0b5e038c6bb81a91b993c866d08dd31552054450c8c8101c62b046e64f1f9cae2dfc0038bb51632100c6778cbb158a06a46104ecb9a5636046198b4095cb255c4b28f1115ca222413e8ceb078e36b410e842719de366456280070bc230046e488af14da16946104e6f93a632ea460c95717622cdc50e833b16a2253473f8b4d0d8e31361508c4c9cff2ec44ef8909166e287419d8b5116d22e6c3998dfe9dfb39147414c9795ca32da6a7ca89167e30f40038d4f1802298c4574ed196be280a775ca6d01862bc277bc6c705422b8a63ac31b18e93c5e5e2807b02862ba466e4ef59c1a3bd478b8e0d1dea3aac44689fb1dee3bac77a8ed1118a2a945d88ba709c6068c67d8b37143a0cec5a88b691736072c3098907192e2d3477e80e1175a39fc55e83f506622d2c6318a551452326277ec90717622da45cd861318ed3bae5838b251dd639ca77bcef51d5622344fd8ef7164a35f473988c517622da45cd86131dfa277c487814518ed3c5e78b8bb1166e287419d8b51174e138c0d18d751336265c4ad868511822e641068bb5198a29dc5d88b69173621245e48eed13be3abc59f8e5691833aac4468ef31a5a39cc483896513f634ac6bc8bb1166e287419d8b51174e138c0d18d750d0a256c67d8b691736184c4cd89971dda277c4608b4d1cde2e6455e820d1d962ed46628e5714ee2cfa78bc9fb129a3c5c7184f1d876a342a78dcbb1166e252c4a38bb512ee3c6609f8d989e2f30cc5a04f1585062d2a789ccb7076a272a788cbb5198a3c3e53b8b3e91830af44604ef397622cdc50e833b16a22e9c27181a31aea1a144ad899b132e29a46db8d5b18a13c3652a8c989dd723145528bb1174e138c0d18cfb166e287419d8b5116d22e6c0e586131d56241c7758c971af22d34786890717622da45cd88490c2629447794f0d9cae04fc6cc800714ca2af419883f518c62d2c5148a5519313bce6d087c119a139fe53284cf1cfd325e46281f918ed3b465d88eab12ca39cc67b8d79154a2e9c27181a319f6307c59b8a1d06762d445b48b9b1092072c5f78e571da22d3464b8ef29cdf29942678cb69d5f24347574c97957a325a779ca651de53b4675589651ce633dc6bc8bb1166e287419d8b6917363b4455e869305fa0d7c6318b4b14da030c7374f0b8a1a170c60a4f0987d632ea783cbb116d22e6c3998c7f124231f2782c50319cd3bf64628bb116d22e6c30989071dfa3342781c50301f63392780c90d1d913bfe5cd8abf048a030c56d8c6312523a7277bcbb11dee30cc5a04efd920e2ec45d384e3034633ec5b48b9b10922cdc50e833b1332266c54f87c10d5e1ae45d6852919ce050c3da8bb516922dfc6788e571206295c77dcda1147a240277cc95b0d0a39d46ad8db69def25346c08cf71ce623144fd894d12ca2b7c5b98b691736184c7754ef596be280a779c007099e32dc778cd99048a3bbe2138b209d6f3adc65b4eed8d0a256c4de8e75041a194c6628b4914fa2fc45b38b209dd7241c07a8cd09cff32ec65b8773048a2c82467c9fb129a38c46c08d2b14d2256c34288cf041a39fa774c68317593b9e04f89251a2d387e21c830118293abe5288eae97832f045d68e1e9dcb14945ec4e959d2a3b12700cd811a552f062c5833b161a2f045d68e00978b26644cd807b17893b8e4828a511b4d30464ac899b132e3042770c2430c02326c606843918292ad646188d711aa2a7c2538ab503822afc5158d149dbf26f47234edd945a197468a4ed992d63b62749c9fb129a3774718896b13cd250e58689fb11722fa44a181a319f6307c4f3896b1d253b0e7568ec3174d3b6e755888d129a33dc5928d8112d6259459d8d791db3237c7624ed7975a0f545a64ed5944a3a2262bc21d19d9333662b8ccc9d9f3b3c64c4ed191ba236c0e58eab111a252c76889f71da7289c4648e6a9da305a460d498d931a2802767ca5516953b3672b8b3a992f0cc420f83f518c635dc5a58a290e56295464b4ea7813e2f647538ad69d97307c5d88b691736)))) (q (q (ReplayFast.packedGroup 6 0x383479588e717622da45e4899b132e3c245d88b370ca62bd45a4860d17e23c4a784cb9914860ed467d8adb034624ac2718ad7174e2fc459d8b19167a133c7844a43937a2cdc50e833b16d22e6c4cd899717321de44668ebc9e633cc45bf4b6f96d22e6c76e88cb166e287419d899d132e3af45b78c629deb293c58b4eb597622cdc50e833b16a23ad46ba81a309c62e9c5af8a029d6b3ad479588e71c1a2ec45b48b9b166e287419d8bc91dba3bd44ef8a431cfe3aa478d8f2d1322304c5d88b690bf22d3c5a58adb0b863c92609cc6319f6068c2718ba71da139fe5d88b6917362f247958ef513be290c4938edd11963ad455088e71c1a2cdc50e833b13f6253473f8f1b07ba00ec2018cbb196e2afc74d8d15148a28c46098abf17622da45cd899d132e1d146618adb152e345c2e18b4a9827318c4d28cfb0346138c5d38b3b1b022cf4695856501f62a1c62e8c1305422e22521c9091092290c7228a6597b2369406d8ad69deb2ec45b48b9b1e563b7475a88e711ae235470680b1166e287419d8ef5157a29945d88b6917363cac76e8e0d10922cdc50e833b179227ec4a6890514863b245ec8b4b15ae17e41418a1518c6294467d8b911a5529967548f1b1e5a09f4776899119e22c14348821d04a22b146cc8d0b000e300466d85a5169e318c5108b89032e321c645845b14c93bd67068eb517622da45cd8f2b1dba232c4738b37143a0cec4fd894d1dea383479588cb17622da45cd8849179224145218ec917b22b6c5a58ad713762a4c50a8a3f1a2a2afc78a4ef59cfe3c6c796840304fa264465d8cb719e23bd455f821d1d36342c6958745141129963ca81c0969f00b4724ca9b1b853aa655e8f2b1c1a2ec459b8a1d06762da45cd81cb161a27ec4a68e5717d22cec0d18d8119f6318c2fc81b3169634ac52a8a2519312e460d18df31b0128266c08c63167633ec5048ba69cff395c73f4b6f996e2dbc5a14e7f96be280a78accb716ce1e3275acbb1166e287419d8b511d6a35d40d184e3174e3afa75dcf2b1c1a2ec45b48b9b10922f247648f151d753ad679588e711a638345d88b37143a0cec5a88b691736184c7558edd1d6a39fc75a8f2b11ce38345d88b911d522e4455e8bb116d22e6c7958edd1c1a2cdc50e833b03963aac4468bc709c6068c67d8c630bf206cc5a58d2d144a295464c4ea99ce6241c7548e491e363bb2754cb6917363b7459b8a1d06762d443098b0d11722fa45e381a31ce63aa467d81f9169e318a73fc9df1d9633dc5e38d7909c622e409f81a31e36366467d8e7f072a0f7409c800718c62d341988999135a265c4d48a65195230d466b4ecb9ce605144604e4996d22e6c76e8613166e287419d8e731d5203840fc8bad14420cc45c44eed84fa050c5d88b370a5227bc60e87731a152e4675a8b91120e39cc5e38eed11712e4675a8bb116d22e6c7958edd1196239c7068613166e287419d8eab13f62e4478d8eed080639cc7548cbb01c23bd465b8abf1d363a341f580fb1a161d145104b919e56239c7068bb116d22e6c3098b37143a0cec58689991336395c45c8be916762f1c0d18b3d1ce63aa467d80e1175a14a407d85031722339a77acf2b11ce38345d88b6917362cdc4a58947150e2dfc5d485e111422afc6908a1f1a2a26045188cb897232e4465d4eb597622da45cd8f2b1dba232c7068849166e287419d8bc9120a3ad45218ef51d922f6456d8e7316962b5c07081451526036c50a89df1b4a28fc4dd8d15157e373c30684b3196e39242fc8a209ddb3cac4738bc709c6068c67d8bb1166e287419d8b6917363b746318eab11a633dc6bc813f1b32228450f8f1b07ba3834446899d132e2d0c55f87451d36342c6968a871e56232c02a840300760f744738e0d17622da45cd89ad138a2f6410e83eb0a4a343c65e8d15134a28c461a8eec9dbb232c76e4eed984e32e414d8db0918339cc4838ea89d6b3cac5d88b691736184c4828ea91deb253467b8d8118662d02521c8cb120a24444248525125234545218a3f120203ac6d04ea99d5239ca795cf2b1dea383475a8ef51c1a3b444608bb11da22e9c27181a319f63bd44ab8e0d166e287419d8b5116d22e6c11780b11dda3b2c78b8ecf157a31d472b8ae5157e09140618b2115b6318c10e842714522ae46cc87e1000e2d346008b19115e16946774ecf9dea255c7068bb11dda3c5c7658ed1174e138c0d18cfb183e2da45cd80b103962cdc50e833b1d9e2ec47068ba709c6068c67d8c1f12ae2cdc50e833b16d22e6c42481cb179224145288ec9142a36846e98b4b15ae2aa450c821d150a038c6e681a91aee3bdc0618c6314521c1c71c4ecf9cae325c12280c31642318c10e8427145236640038bb51632100c6778cbb158a06a46108d77060e1c1c76748c1970a2ec44ef8927174e138c0d18cfb12ca2cdc50e833b16a22da45cd8733179239fc4848b4d118237a472b8eff06620fd46318b4b1e3e2f6456b850d1c393bfe5d889df12ae2a3459b8a1d06762da44d48c97048a3bfc5908adb0b86109c5a58d991512001c4508bb5180233645a9840319ba29ec65d4eb592ae25945d88b37143a0cec5a8899b132e3ad44ef8f33174e3bcc2718de90346395c7938d749e672d7c5014f3195fe32ea795c9fb129a38c46198b409e5f25645d88b371e5e15945758cdd0bce) (q (ReplayFast.packedGroup 6 0x2b0410e842715aa04546774f2b97623b2c55189df1d6a3b445448b3f0bc2347c0038b19180230f45ca895715863cac66e8d4f04a229a46788de91b912fd65a58eaf15b626ec5fa8f0a989b3b2c3e1895712ca2ec45b48b9b0fd227ec56f894d19f62e240d184e3174e2cec6c08b731c762af40388c4c97eb2afc47f8f111b861784752ca79167d3c2e7658bb116d22f245cd8eaf17b22b5c3e189650fd22cdc50e833b1d5627ec5c98c7900e21d4c2a48a011af22cec6958ba714d22dfc27185e103462b9c67d8f0b18c5306660c8bf51d4923fe55f857d1b922b6c53e89bb1b9d37a64dd8d949e632e9c5af8a0296df30d46314eb7957e0fcc463cdc914da318a768cee51cae3b4275ecb9315ad30766308c1c9e1b29b43fa8f2b198a0f7258ec95713f6253423f80cf169a31366268d2a9dcb3b2c5d88b6917922e6c4828e771c7a3c0406d8a4115ae2f642be8e989d6b2ec47658b37143a0cec5b48b9b1d56223475a8e89105e3b745188a3f144a3c047728bc71a5a138c45c8a87034633ec6318b1d1e153b967658bb116d22e6c3098ee511813ad67868eb4963b2c7459f4f0b9d962ec459b8a1d06762d445b48b9b0fd22f244ce8997186a2d2c7578bd915b62b5c54d8cc3157a1dfc5c9837116993b963db8e729e033b2c5d88b69173621244828e771b4d2a8e5d88b6917361ccc5e485091c3e2424493886518fd3aa65768dba94cb1ae46374ea586ae2c8271ececb17622da45cd88491cee3692757c57d125221ec7844f0d98662d02795c99d132e29b454b8cc29d6b3b2c5d88b691736184c4a68d8119ee39cc50088c50f6e328a784ca5b1a2d377e52d8dde9d973b2c5d88f0913be3ad479588e71c1a2da45cd884917922c344fd894d1e1a25647968eaf1e1a3cac4738eb512b23cb45d88f0913be24245b48b9b10922f2471e8b3b1cae39147528a649c7b3c3479588e71c1a3ad471e89591e5a2ec478489df12123b2c55e8b3716d22e6c0e589fb129a360459e856515d62bdc66e8adb1206179c6008ea51a863aa402583eb14be084c6808d171546170c5a58283183634aa757ccfb0346138c5f48ba71d5e3c0459d8b4b1b020a0c6954f0d9d962af45d88f0913be3cac7068b691736072c309894d1e1a2ec47068f2b1d6a3c244ef8e3d1dca2cec4738b69173621245e4899b132e3c2c5d88e0d1e563ad478489df1c7a3b9459d8c1f12123b2c55e88e711ae235459b8a1d06762da45cd81cb1d5622344cd8997124a3a9472b8f1b041a2e6455f84791d7a318c46188c714be39cc0e08d170b862d2c37982831aee34b42ef8c1a9e172b6c1da89c3173208343298f1b16ce395c5498f0116953c3667d81a309c62f1c5d38e7311822cec15e8d8117120fd43638f0d16953a965d88f0913be24947658f2b1c1a2da45cd8849166e287419d8bc91e0239145a58da70bf2290463182131a2d3b964738b691736184c59b8a1d067625344cc899b132e360459e8cf71ce62304461807d1d7a2eb45cc80fb0a063ae271ececb17623c244ef8eb51e56383459b8a1d06762da45e48b9b13f625344cd89971dba38f47728ea91e4a2d2c54485f905062cfc631800719f6356c0d18af909c62b6c5d38ea51c032cec7004f2597622da45e48f0b1e493b2e7068eb51d9625645d88f0913be3cac4738b69173621245e48b37129626b44a389a91d6e383475a8ecb17623c244ef8f2b11ce2da45e48b9b161a27ec4a68b6f19f6068c2718ba71676360459e8ee517d22bac56d892b1d4a2b5c69583eb1e613ade75b83b51e5a2b6c4958ad71e5e2cf467e8cff12ee2cec6008d691ae2100c72b88af19763c046f482a113a62d2c66a8bfa9e5f15941f58cdd19762ba42014ee5919624244248e451b4e369451f80db1a2a3b9456b4ecb97623c244ef8eb51e56239c7068b691736184c59b8a1d06762f245868ecb1e5e3b2c5d88f0913be3ad479588e711a6383459b8a1d06762da45e48b9b1d56253475b8abf1d7a11e41da88ff1186318c56d8e731256297c67b8ad71a2e36046bc83eb1c8a2cec65d8ebf1cad3cbe67d81a309c62f1c5d38e7311822cec461807d167a3adc55f8479076a345456d8a45145a249468b8a211c8a03ec5f48ebf19752dbe5d88f2b1d6a2dbc7064ebf9e36100a75bc99b132e3adc5cc4ecb97623c244ef8eb51e5638345b48b9b0c263b2c5e384e303462dbc67d4f099e123ad47068f2b11ce2ec459b8b0d129a266c4cb8ebf1e5e3aec75f8f09157a3ad470689bd1e56239c5d88b6917360bac4248bc9166e28745018b2f1296251c60f8a43041a194c57a8d4512ee3c6c5a4860d17e233c45828ad713961a443a88ac5076a33ac5b383c71302292453c8a73152635dc4f28b4b1d9215ec45c8ef5191d3aee67d81a309c62f1c5d38e731676241c6c08ebb17d23c6c106827d17322fcc78e4ebf9e123ad47068f2b11ce3cbc71ecbb116d22e6c7958edd1d6a38343098b37143a0cec4fd894d1c7a2af47958e0d17622cdc50e833b16a22da45cd81cb0c263aac446894d0bf206cc1988b4b1e1a360459d8ba709c6068c5a68ebf1a5a289452a8c989c7b318c67d81a309c62f1c5d388c11d7e2cec0c38e3d1b023a6c6954ebf9ce607e44604f0d93f634ac5128f0c9d9324147644f099d6a38347958bb11e122dbc67d81a309c62e9c75f4f099d6a) (ReplayFast.packedGroup 6 0x2a8c6ba81a309c63cc2618c071186234ac1598ee195da2dfa500c95711ce38f47658bb1166e287419d8b5116d227ec4a688f91cae068c59d8cfb1aea36045008ee1157a2c745a580710aa634ac5a682a115c53b864848bb11d962da45e48e1f17361ccc3f48b37143a0cec4cc899b132e31ec64d8ee1157e2b045d6807b1d722e6258eccfb12ae2d4455e8f0d163a318a780caa317623b944ef8e3d12123b2c5b48bc91c3e2cdc50e833b16a22e6c7808b9f09c6068c6ba88b91e360f747848aa31e022e7c5d88ee513be38f445c8f1b02862cdc50e833b16a2138c0d18d7519f63b2c5b48bc91c3e2e6c3f4894b128e2a2459f85e11a4230dc6858e7b1526270c55e8dc3157e31ea784cb4b1c962d1e67d8b9b133a2af42a9875318c62d1c55f854d15b624947844c3792122da45cd8733166e287419d8bd9181a2b1c3008bad104a140c61b4e7b800a2ec45b48b9b0e662f2459b8ad71a160cd45498b13158a327271ec9091d962ec45b48b9b0e662f2471e80db02a22b5c6068bd89e032ec477289df12123b2c5b48bc91c3e2e6c7808e7b118239f45518bb11dca277c7808e7b11823b2c5b48bc91c3e2e6c3f4899b132e2a2459f80070bc222846ad8b7b1966239c5d88b691736184c4a68e7119f6068c2718ba71676360467b898d1ce532ce63d8abf173139f65a58e4b11ce3b2c5d88b691736184c59b8a1d0676253455e875318f2318c67d81a309c62e9c59d8d81140233dc73e8e729957287c6554c7992b626744cb87f51e220f745a14e7192b62af47868ecb17622da45cd87e9166e287419d8c1f18c602d43de80cf1ce231e46bb8a691582372465983570eca2c82460c8e717622da45cd8613129a395c59d8d8119ee26347394ee595462ec459b8a1d06762d447728ec11aea068c47c4c3198062d4403885530ea634ac4ff8c63150e0a845e54b6f93f61fec23f8b6f1a55305643d87c3182923e62718ba716be280a760c9bd18222bdc32982511d813b965518ecb17622cdc50e833b16a22da45cd87e90c262f24755888d1dca23e478d839507ba18c45cf84e3034633ec6ba8c1f137a30c446988c119ee35e47248eab11a633dc6bc813f1b32178467d8ecb17622cdc50e833b16a22da45cd87e9179226644cb8d4f1da22af47598eab111a1fec23f8c6a9d673acc5a64e49969639247428abd0de201c42df8c791a5a35dc560829b142d30c65d88b37143a0cec5a88aa311f22e7c27181a31aea3b9478d820d1d5622345928e73120e26f45b48b9b0c26266c4cb8c77119a1de2724cabf04fe027c6318e4915b5353e55f809f11fe2b6a768ca89137a2e4c5ea8ad698d72dbc6964b9f97622da45cd861313f625345e38ba711822cec71848f995463b945d88b691336265c78089bd12b623e45518ee51e02256c4de899b132e2a2459f80071ab61de247ccb4b11f22afc788820d035923e64b28ecb17622da45cd87e90c262cdc50e833b179227ec56f894d1d0a2af437885530ea631e447c899d133633ec63187f5173d23e60d184e3174e2cec6c08b7319ee23e46358e729d0b2e4c63d8ad710f62f62780c8e715462ec459b8a1d06762d445b48b9b0c2625346ba81a309c62e9c59d8d8119ee26347394ee59d962ec45b48b9b1092184c5e48ee517622da45cd861313f62b7c4a689651cf6395c59d8d8116e633dc73989071cf93b9677288c1178e22e44828e771c7a3a9c78080db148228fc56b8d151d0a2f62772cbb116d22e6c3098eab111a27ec4a68e31164a2cec7398e57120e38f43e08c6a9cf725947658bb116d22e6c4248b371d5639dc7418d7919ee39ec7394eb591ce3b2c5d88b691736212458684e317d22e9c73b8e8316762802551cecb17622da45cd8bc91546277c75a8ee51da2239c7448edd148a28c451f8d4f06e2125c6188bb1166e287419d8999132e31345fa8a89175a288461e8b8917060c1c7954c3196963abc5ec8adb15ae1f0c61889bb17622da45cd82eb166e287419d899d132e3c6c0a183dd04fa2f145828a21158a2a6c6648abd198530c65018e5716bd353e7688ecb17622da45cd8e89144a28fc522882f11ce3b9455189df1d6a0bac3f48bc91a9e3b447658bb116d22e6c7448a31105e239c7728aa313be3ad45618b371296251c6268a89167e30f400385e105c22e546008d1f1a422e142b28c311d962b0c5d88b6917361fa45e4899d132e2a5c6638cc31b2e2af44e28ebc98632c5447f8d4319ba26445ea4d4f96963abc5ec8adb15ae26ec3e18b9318f2154c341893f194e2b146a78f1b1861353e13e8b04992b2a6c604854d1ab63702795c4b9195130c65d88b37143a0cec5a88b0d13f625345f48e5703462cec67d8b4d1b022eb469582a1186123fe4dd8f179526373a626ca031cae2d7a768cc3313f625347688b411c612fd65448b3f000e31845e24ed197623b2c55189df1d6a2cdc50e833b16d22f245cd89571da22fd43758371092e31344ab8a89167e001c6008b1919ba3c5c1288bad19de0c1c5c44c4d96963abc5ec8ad7189a3c5c5d64bf59da23ad44ab8bb11d962a8c4ef8b6917362fd47688eb512ae2ec47658aa313be2a2459f80071ab630645d88b691d962a8c4ef8eb512ae3b445448b3f0bc223fc5d88ecb1546277c7688a89167e001c58c82e116d22e6c3f48bc91e562af45c98c9515ae))) (q (ReplayFast.packedGroup 6 0x2bde57b8b4a956b18246a6886518fd28ee51d8ca89783162c19d8bc096fb18045be4e7788720cd463f48e192d6238275ac9251d39300e4cc89ad132e26a45b68d6919ae32a2777c3b51b8d316e2e18ada9d533aa45bf4e7592b61a14788820d1ce936ae0f384ed126e08f46d54ad392d62cc455f824501862b4c621892918b53b2e3ca8c809d173aac67b8e8b1db528ee5b68006947b28f451d8900985f30bc46c8ecb14063bbc7638b5e9d3b2e6c74e8ada9ddf3bbc59e8c33168130be77789fb129a30bc71849a1933e26846754b318b160cec5a88d751662300a617cc331681339607d89991336140c672863f0f6a2bbc68f8b49068227bc65d8ceb0662269252cc5251196290451f8a59185d28265288da09bbb25c46ee8ec4995b26644cb8cac9df72b6474a48e191c23b126d6c3c71b5927264b58c031336265c6284c038b160cec5a88b0d1aea300c6fc89c8995b1b1c6564a5794ae184c4248c6f0f821abc77d4e939db22dca721c58b06762d445868b4d1bf2390a777cc3311ce3b2c77784e3034633ec60f8b411d253bbe5018ba716bd28865e482c5090a37da5e3ca6905062bc247cc68512b62bc25a3c1f318153b265d88b6917361ccc5e48ec9124a2f645d18ad69d9324245d88b6917361ccc70e4af79d5e2b6a786cabd12b6154c23f8f0d169530465d88b371296251c60889bd041a2bdc2b289769833001c6ad895918313b965928e7295471f8470b4f0d9e1a318a765cecb17622cdc50e833b15463b947648b471d823c144ef8567175a33ec0d188f8968f2ec45518b37143a0cec5a88d75034623e2782c95917622cdc4cc899b00f62bdc66e89c30bce2ba46858aef0e4e339a4ffca251a293b267728aa31d962ec45b48b9b0fd22cdc50e833b17923aac44689991336265c76489ff1696305458e8f1b041a050c1ee8f0517322afc5a38aa31d922ec47658ee516d227fc5a58b1d1e3608344cd899702863c145cc8abf04fa2f2460a8b9b0fd22cdc50e833b13f625344de8af517e633c44668d0b0a5215345e38bad18c611243a98c90978f33ec0d184e3174e2f1c59d8e731c62204c68a8a2d14412d1e4ef85b90ace39cc67b8b25178e234c2718d79034633ec5a38bad1922140c5608ce49e0b2cdc50e833b16a226644cd8d751806068c2718ba7178e2cec7398b3d0b72204c4ef8bad0a523c1258ecb37143a0cec5a88b69129a266c4cb8b1d12b62bd44ef85b91ce633dc6c08b3b174e138c0d18eef1736240c4e18b2115b6109c52d8d991c0a001c55f8d5b1d413bbe3bc820d176a3c446cc83571ddd2c765b48bc9182a2cdc50e833b16a225344cc899b1aea300c0d184e3174e2cec6c08cf71ce616e440989df175a14a458e8cf104fa06bc5da8aef1b320f046734af59336265c4de8779041a194c5da8b491b321a446784b1d9736240c4c889bb16422b6c2138a5b1b32345c2f08abf0d8a231a4ffcaa31d923b947658bb116d22e6c3f48b37143a0cec5e489991296251c4cd899715122cfc00385e1176a356c58c8c6113fe2e6455f8b671a422c744ef8e1f0b72159c7398bc709c6068c67d8c1f175a140c6738ce50e4e2b0413b8d0b192235dc2a687bd18c527fe59b8a1d06762d444a68d751806068c2718ba71676360467b8e730e0216e440989ff13be2eb41838af4963b26f46788b050a520c1c76b81a309c62f1c739870110262c7276bcb511dae33ea5b3c99b132e2e6455f8b37143a0cec5b48b9b129a256c5b383570fea1de44ef8adb120616e47028e7314be282467b4af58a5233ba764cee515463b2c5d88b37143a0cec5a88b69173621245e48b0d129a26644cd89971d923b947658bb11866253457a8eb51cee068c6198b4117622cdc50e833b16a22a8c6ba8cfb1dca3b2c5b48b9b0c2627ec4a68d811c6233dc73988c3120e204c5d68ab519a12bd64ef85b91ce633dc5a08d809d932d2c7648be91cae068c59d8cfb1aea360467b8e730b72204c4ef8bad137a14a467884b3035e2bd4577877919ce256c2818b3c9cef3b2c5d88b69173621245e48b0d13f625342718be9174e39dc59d8e971d4e38c274bcbb116d22e6c58689fb129a138c5f48ba7178e2cec7398e971c613ad67728aa31d962ec459b8a1d06762d445b48b9b10922f24755894d12ca3ad40d18d7516ce277c2dc8e7319ee36046bc8b3b1dfa395a5b3c95b1336265c4de87790ca62d24678821d16422a4c1ab8b669dcb2a8c7658bb116d22e6c5e48ee513be387c4848f01140238f47258a011c7a3c6c5d88ee513be24247658b691792387c5cd87e915122e4455e8c7b157e3cc45ec89251e0d2e464848bb116d22f2470f8e7b17b224947834e4b9696392c5d88b37143a0cec5c889591e592e465a889fb129a35d45c88c309e6324245d88b6917361ccc5e48b3715ae342c19a8a9318fe240c6e14e3d97623b944ef8e3d1cae2d7c5014a0195463c045d88ee513be24247658b691792387c5cd8b37143a0cec5008f3117123cc45518bb11dca277c7808a0112ae24247658b691792387c5cd87e91336265c5448b3f000e2ed46ad8e0112122ec45b48bc91c3e2af473d8bd9124a3c1a700cc7b157e06b44818f0697132d2c725895713f6253455e80710aa61d4c63c8c6319f62e240d184e315c62e9c1508e00963b2eb45c44f3197622cdc50e833b16a2) (q (ReplayFast.packedGroup 6 0x287419d8b5116762e9c27181a31aea256c6178ef31c1a106c57a8e569cf7277c70f8f0716fe24942f08e7b15b53bee59e8e8d19fe2cec5768efb185e3aac44688d3164a39cc1dc8eb49df735e467b8b071ce60d6c75a4e6d9cda27ec56f894d18663bec76c8b5f14053bee5a08b729cdb2cf46198b409343099c6344ef994d2256c3428ea89d6b2dfc72b4e7b86ae372263cca8714d2256c5d88b37143a0cec5b48ec9169616045bf8c790bc22ed46318dc91cf62afc1ab8eb517b13b965d88b37143a0cec5a88dab140635d40d184e3174e2d7a6d5cdab1a6630cc5a04e8b985e3aac4fd8e8b185e3aac44688d308f63b92745cd7919ee2c1c500c54f1ce536ae6d589fb15be25345008edb1ce63a2c5008edb1ce636ac6178eab13f62b7c4a68ef9134236ac5008edb1ce63be44628e6d16663bec76d8e73185e0ee44a189fb129a3b644ad8685167636046958a8714d237242f08b3e9df72cf459d8efb140a2dd44e3890f028a184c58749a19af22dcc6958b3b134239b45998a05138e02c43098efb16ea051448788c512d63b14470895b0d0a29a46dc8b951dfa310c5788e430fc221446348e1718e622ec0e049a1960e0d6c4a18a871296251c59f85e1176a100c4d08d209d173a2c4628c2f13f625341dc86891286311c5b48ead1736307c3098cfb0346138c5d38b3b1b022cf46958a69150e233c4ef890f028a2c3a745cb7318662d0273ac0091c2d233e4ad8c2f0772250c59f80070bc22c646e4835717e62c82578c68512b62bc277ccc2f1d5627ec4a589471df230bc75589fb1296251c46983b9119e250c59d8ed91d1a2dfc2f08bb5080626846904ef99af234ac77c8b0706b6250c5bf85e1176a100c4d08d20940336ac6178eab13f62b7c4a68bb116d22f245cd8733140239d45008bb1166e36ac6178eab13f62b7c4a6894b128e3a2c4ef8927028a3b845008bb11b563a2c4ef8145121e23145b48b9b0c262c3a770cd7916e634ac59d8ee117622cec4878b691792256c3428a691b9217847838e4516fe395a770cb0719fe0d6c5768b7f1cad39d670682b508361a243148d7916e62c1c6958b3b1cae39d4534895b16fe001c2f08b191b920d5c5f98b209ceb277c493890f1c3e31fc4908c7c95e32b0c3638a6915e13a2e6178eab13f62b7c4a68e8b17622cdc75589fb1296251c73a8e8d1dc233fa745ce8b185e234c1dc8ecd119d3a2e6bc8b731a562cec72b835b160e3be65348ef894032ec459b8a1d06762da45e48dab185e3aac446894d1ce633dc6968d811af22cec46d88d311ba23dc4798ba7164a138c53481a319f628045d8894d1ce633dc6c08b3b174e138c0d18cfb1b563aac4468d7911a62c944ad8a69166e287419d8b6917362b0c77c868513be36e46628b95041a3bf46318e8b15b63c7c5e38b4a940338341248e57150e28045d8894d1ce633dc6c08b3b174e138c0d18cfb12b62cdc50e833b16a22da45cd822f0ce230bc755888d129626f459f80070bc22c646e48eb706ae1fd45828cf116422b6c6318ac70cd224a47578a5f175a3a745a584971902319438b83070cce2edc5a68a2f13ed28064ef89271c3e280455f83570fea3a746314a0192b637242f08b3e93ef1e544fb4dab9b5634cc6198b409de32ed47788f109a6730bc4fd8adf129a36045b98cf708f639ca6d5ceab13f625346d58d331b5628047218edb1ce6267c4a689fb15be2ea45b98c331681267e5af8a0297533b0c617894b128e1a241dc8ed9188e250c3638a8716fe2ea4576899f19fd28066d58edb1ce6241c4628e6d166627ec56f894d03f228046d58edb1ce607e448388c51d5639b4599899913363a9c59d8a05138e184c55a8d7918d22fac54f88bd0d722f042948ce7028618fc5da8ae71a5e39b45998a05138e3b0c61789fb08360d6c6238b071dfa25ac4708c4315460702697cb7f12853a9e6d58edb1ce607e44628c2f1cda2ccc4fd8adf129a2cf45b98ea712d629a434483b90c2621b40248943086a2e6c6978d73150e2da459f8c47000e17845028b1915ce2b4c77e8ba91b92310c55e89910fc22c145628c869b5727ec4a68c331b56353448388c517622da45cd8613186627ec56f894d16fa30cc61789fb15be253471e8907118a2ec459b8a1d06762da45cd86131c962a1c59f8bb51dda2e445d384e3034633ec5d680e10d7231a25c8cb5f1405392e6198c2f13f62b7c4a68e4b1cae0ee45a08b729c972d7c5014e3d9c1a1a245a08b7296fb277c0a28b0f16822dca6d5cd2b1682360255ac8c503f22c3a698c6b918d13536619894d1ce633dc5a08d809a673a346958d811af23b6459d4a019402241c4628c2f1cda2ccc46988dd0d122c3c30985ad0c1221b45cd8d331a9a34bc6988b7510a2249c55a8b2716fa36aa500cb7316763bec5028b75138e249c42886130e662c9c21b8c689e031f8423f8c869dfb26744cb80c303662d0a753c9fb15be25346c08b7319ee39cc4628907161d2f2e3f08929071a0d72570c27f1a292eee2b28bbb15c233725e8c2a1150e2eec5e88bca9d2f023412186010ce2137c6404be385421b1c5f1839515d201ec66d4ec592d6238c7624afb96fe0a8457d4ec7980639bc4ed4e8b9336265c1ab89c30d812d1e5408b469b5b32dc6d68cea954f2a9c5268a189db7253467b8edb1d16360446c8ec71675) (ReplayFast.packedGroup 6 0x26545d384e3034633ec5dc82eb0396287419d8b51185e252c4d68eb5000e17844508aed1832300458c8d5d1ab21e346ba8a63131625d457389fb129a3a4c72b8bc9143a0cec6178adf133a265c53b8a79148e2a245408b4b1432387c213821d188e33bc4c885a51416330c5b98c6311e228a45854e1f92ea2b9c50e833b133a265c56b8d27105626ec5828ac50b4a330c63182531c3d262e4c5897517622da45dc81cb143a0cec4fd8adf129a2f6410e8bd519de264418385a519ba2d2c2b28a551d5e2cf45b98e0d1dd6318c514825317ed262e69389bb1a662c143a882510d220c1c2d28cdd1316255c5838b3d00de383465d8cb7095a26044e687451b5e33346c68b669d6b2ec44ef8e931cae2cfc6cc8a77027e109c3488eb5167a2c8458c8d329d6b25d461789fb15be253409f8427167a2dcc68489571b6e031c1228e0c96cf28d46924b0b84a6332a749cc2f13f625343fc87491bb530664ba8ddd1762277c4ac894b128e001c1708c19180235042b28cdc9bbb30cc4fd8adf140625345af8b411bba3a4c59e49738a7e361259bc9bd160925d6619897516822cdc45a8973161622ca6efc9251bbd2c760f98d9a98f331e464e4cc5952a26e458d4ae18c522b82798c50d04f6301a783c733124a2daa6c4cd191b1122de286833518e1363e2868ad69163366c3488cec92d710f45458c9c92e304ac7714b3795be2cdc5ce897112d63a42636c76318d937e65448b3e9a6726ec6784c459426138c6f78a4b14a22c5c6958b2f19f12efe56d8f0c96d724242e18e1c9687354c5ca8b87168530a661f8c2896672e3c5b484f09847308c5998e3716d62efa5eec88d1bd71a8c59d8deb18662f72611cc23183e33ec6228df91a6522d645a88b1116e363a786cb69173b25345ce8e3698f336142314c2d96062d545f44a2b835236ca735c77319d5232e4658a2b1cd525fe4bf8c2c95eb0fac65d4ca1860e2c12717ca831c5d3a7e4948e9e944f28dc5138ca113912446482891116453bc67788cea9d43065c3ca8c8a961b20ac1308c669c3f29746474a0b8aca04fc66e818115da282a73dcdef1cf62b7a772cd35035d39665258e589cf735ec4698eaa9df72c6467849c991b62374305494394da2a5c6824aff95fe33aa6a5ca8d1312260c54d806b1a96370a745ca4b1d15311e10e8d9917a633c2628cb03143533365a38a81199924762c0891c9d4b2ed47528dce9de332ec01689a498bb2a646c24aa195421b1c62e4b31925224dc1ae4f1d920a24426d0c75f1b4131b6493890918d9299648380e114c9388e71188b29b132a446c24b359c4622ca63fc9270a1231fa637c7b718dd34c648380e11a6133066638b351981374e2598b0497fb140c5fe4bc3876a3c5a47cca6911f137461dc835b1c81268648389a09d633ac42584d359a6a2f346e84e3f9306261c54789c31a45264e5468983130e270c4c98d6b14fa370259cc989130a261c59c8bcd1c7e27c44bf8bc29d170c3c7458dd29c47388c45b8b0a93db378c72d896f12da27b26f1c96912ce27b671188b29c6f162c19d8b5116aa138c71b8cfb183e27b44f38de3174e2d7a6edcddb15bd27b64f68ba716bd240654789c31ad5328652682df194138fe4c489851c7d372e4c4898503e62a045a388a11aa231546e8c9f113ca02246da4be5949a115c6714e2d92b629b43fa8dc89c6f2e5c71b4e07972e381c6f78e091a55381e7038d2894670d6c42486131186235c4838a331c5936a65438da914d237445f2499392b60d5c4e189931b7537464ad89891306261c4d58995000e17844508d6b1b9234944e1898f0fea374251aca351b9536a65848eaa9c0f381c6bf4e379606286a4d0c6b913412ef615b8bbc9467230c46a89070c2628cc71b8cd09223292c6e94a33945628cc4618911120e184c68a8a2319a231dc49b82e50bc61abc38082bd1b5224046c482f6977b26244c28bbc95e72bcc6784e0396d22f245a58e0302a62b5a574c56512b2337457484031e5e3c7465b4eab93f233e46bf8b071bdd3b6e6d08e8b8be6368a711ce23161530a67118c289a672c246f14e6d807629f45358b151b8536ae6178dab1cda34cc7458b3b1db639b4745896b143a0cec5a88d33167636ac6178eab1336265c5d384e3034635d44ad8b3112d6287419d8b51174e138c0d18d7512b630bc4cd89970e92031c72b8e0d1de208346284b319af233dc73987a309d6383472b8ef1041a314276dcedb16623b0c739895b0f4613ac62389431de208344e44e6d9cda30bc75589fb1296251c5d88b371df62ec459b8a1d06762d445b48bc91b5630bc75589fb15be253473d8bb1166e287419d8b5116d22f246d58c2f1d5622344a688f71dca387c772895b1b5630bc4cd8997161a3aac446894d19ee34b46c08ef316752c3673983b9161a3bc41068c50961b2ec4342895b166e287419d8b51161a27ec4a68e5717d22cec0d18d811a5629a46db8d5b1d41387e7068689049239cc67b8d2d1b0229a459d8ba71cae138c0d18cfb1c3e36ac4ad8af49c3f277c70f8c7917622da45e48e1f1212256c5cd87e9166e287419d84311e1a3c1c7648c93124a2d2c55f8bd9198a3cc263ccb4d18f22dfc58e80071696356c5b34e7b9af22dcc67b8d2b167639cc5348ef3174e241c70684e3056a106c0d18e571aea256c73d8bb1166e))))) (q (q (q (ReplayFast.packedGroup 6 0x26b44bf8bb113be24345b48bc91c8a280c5af8ba709c6068c50e833b16a23c8c5718b4c9e0b3c144328bad15c62c4c3538b4c97c735d46368f23175a2f8c5a649ad92fe2aac4e389fb129a26b44d48c331d6a36047498e0d1a563ca44a38b6f1ade2d242f3800b170632b45b08b0519de26ec10e8d429e532a2c1418b6f1e52002c6558b3c92ff271c501897f16be395c4a38aed14ea336c1e08d98928f252c4a38181115e336c4ab856519fd29d65a489951296251c4518c01167e366453a813f084e33f44e58957137634cc0a58d2292ff25fc4e38a0316be30cc72b8b6f03022bb45a28c47167d25fe4ef8bb11bb92d165768b7e96df22bc66d895716dd2e861ca8ba1167a2d144bf4ae3938e26644d68997135225644578ae300162e0c6ab8b8d07f2335a5b7c56516792ba650e833b16a2280c4288b4d0346138c5d38b5e9d6b280c5af8c331d6a395a4e3c9c70542287419d8b51140625345af8c331bba36045d88bb916d22e9c05884e3034633ec5a68c1f15d22dbc5d88b6917922ee40588553182a0c6c764837119152dbe5a58a8b1d6a395c5bf85e111420b845738b5316de30d46318ec106e21f8473a8f01190a237456284111aee010c5fd8c9d0eca321a760ca1d06762d445a68cfb17622ee44fd8adf129a35d44ac8ec11e0a2eec4ef8ed7175a3a5c5b94ae9943a0cec5a889c70542280c5af8ddd17622e9c27181a3169a2da46198ae91bba383450e833b16a2271c1508a0316be2e9c27181a3169a2a2c141898117622da45628d1310a2277a4c0ca1d0676280c5af8ddd17622e9c27181a319f6271c6198e0d1302318c1418c1f16a20a845a68bb9016230bc4fd8adf129a37fc60887e11cea237418986e111e632245b9814d1aee0a6c2568a1719752ba65a5831b1c1a2ec45d384e303462da45e48bb90e6630bc4fd8adf129a2ba418d8bb1174e138c0d18cfb183e2ee417580b1143a0cec5a88abd03660abc6318d7714ba046c04d8c89191e1f845298ef31aea395c4c58b3c95d32ba44ef8c111e5e0c6c7068bb116d22ee461789fb129a2be447c8b3d1c622bac4768b6315b53cbe7978a1d06762d446ba89fb129a38ac4658e3112ae3baa797c8dd06261b844798b731e5e2b5c25f827b1949321e5498d429e030dc47804eb5985e27ec4a68eb49d9333ec5d88a1d06762d446ba8ec91d82277a5b1ca5b1252006468b4a1796c6285a608cba709c6068c7798c1093030a0c5458a6b186a0f745738b450c1a32e465d8cb71302030c59e4dff9bba38344e38283143a0cec5a882a114062d7c5d88ba709c6068c5a68bb90e6630cc4ef8ae99212287419d8b5115d237fa689cbc916362b6c4958ad71cde08746774e6f8ef62c645a984cf1cde2fea58dca9313762c6a479c8f311e2344a645cc8b190e1b8422d88dc95d32ba447c8b3c95f325644fd894d17622ee40588a1d0676266c4cb8ba71cae138c5bf81a3000e17841708aed19f630046ad8ae70f1a337457c8bb1177202c45b48a1d06760dc47808c63181230d457b4af99c1a2be477c8d43167a38c41f5880f119632ec5d688dd157a3a8246ec8dd18060702797c21d1e5e0fac4c88af3197525d64ba8b329c4b37ac7124ae992ea2ba25c7c975171e37947264e8d9bd63a325acc9750b162d647328bb2965725d45954c2396ea308a5c0cb81184534b65ee8d2c92ef25d44bb4cfd92ea33f26a0c9751a8135e66f58d78986730cc5a049cb92ea272a684c9751a11342e4ba8d0a9a8725d46a14d2792ea349a67fc97519fd2c965ee8b249a4325d46904b6d92ea2e3a6becbdd1af928165028c2293cf25d44f34a1d92ea2872601c9fb129a235446d8dda91bb27ec4a688d711ba376a4c5c959177530464ba8a1d06762d446088d749d6b078c1248dda9e47249c7914ec992ea287419d8f051d921a9c5d649c7938e3ad46238b3f000e3574531898b000e300c619873303962bb43c688a116a6354462a800716da2b2450189fb129a26644cb8b5f168237746c08bb11a562da45d38c191792138c70681a307ea33ec6548cbb196e2b147928ec707d6275c4e981a9199629cc6da8aa6999725d460f8c2f07ea32ec50e833b13f62b7c4a68ec707d606a454b8b731aee318c47887071452332a792c97519f6001c6ad85e1143a0cec5a8899b132e2b5c6938af9048a35d459e8909066a249c07d8b270ec62eb2601c9751866072c6008ac9143a0cec4fd8adf140625346018abd16be2d046ee8d81176234ac5b48ba718322d2c2718e0d14aa068c1988cfb1e4a318c4ac8a2919ba2fdc2b28b7293172ee45d88ddc938f30cc50189fb129a2d7c5a08d811a563a4c72b4c47986627ec4a68c4714062d7c6118c3315022a245238a79185e27ec4a68a05138e262c5b48ba71d862d2c27181a319f63c944ac8b411432360474a8bd90b86249452d8e1f12ea24942e18a5b1a2e2afc53c8a77143a0cec4ce899b132e36dc7888d5b07ba2e646638f1f18c53a564ba8c23140a271c1758a1d067630bc56c8e9517922d2c5d38ad70a1a138c495882b03462b6c67d8f2512b22f844e18e0d192a02146ec8c62988f34ac5a08d809c3f345c4768b0693172ec46ee4f2592ea287419d8b511e4a35d260ccc2f13f6253403780c71bb53ad661989751bba2ec45b489df14062d7c4fd894d168236046958e931cae) (q (ReplayFast.packedGroup 6 0x37b256cca99076a373a500c9bf0342370c6c183b514013a3e218843916253a065028e8112ea27d47478bc893db2b644f64eb58b8e2b644f64e45974e2d7a78ecf0310923c725d5ca7f11413c0e5cd8f0d17020cec5a88b5509c62e9c5674a018e8a2a42475c97d1a4617846cc48b193ba361400384b31161266654c8df898f731ec47b8c9295fb39741228dc093cf255c45749399ae21e3272fca891cbd22de48488b69993332449c8c8e983f254c4a78d6a96f32a6c3a28dce9c6f286c616c97f1859381e4bf8e06956f25fc4b18ab69cc325fc7304e5d92fe3972620c97f1881383e7078e3696ab25fc5aa49b192fe26c2530c97f14c131264bf8c48972f25fc5cb494b92fe278260ec9c31b9d339609f8d98932f3b7c5594a35946a349257ac753191930be3f68d8498bb270c29f8c5c97bf30fc73d4df994e237e24b9c9c1152a25ca5e9c21d1cbe2f4c6764df98bc22c444ae89611a49356e6ad85f49a8f25fc6a34e7384923a0a6a3c96912ce351a710c97f12de25b46a34b8197362e044ba4e238df63662567cb5f1afe2b7c5678de31d552c7e6c08d2b1a522c7c7118e2093fb27f46958de2965725fc5ab896f12da29825abc97f1866396c4a6897516ae138a5e7c9911c31363e4e289ed1792363c5a54cd18b8e27b456c833b16a233442e389ed138a2f2456b8b9b0e66249c5628c170b8e144c1fc8509179d2b6656c891b16552f3e71b897f151e246c5e78e7313f6273c1da8df9000e26c4712ca67130e260c6b54e9198523a447128c0a9ce709144fdccb708062ed46fc4cd192fe30b450d4c0b9292375456e4b359846237456c8b6c93db27b471b4acf96be2b3c6bf896f12da2b7c59a49f99bb6378c4fc8b73187f25bc4b68b349cf338dc4958f0d1c1e2b6c5a583b50506270c5498e789c83376c7118de31c8139a671b89ab11ba39a278acca7180e292455e8f14916b290449a8da29c4725bc4b68e229c530a0c4b549ed96d239a2740c92d125e3a02564c9bb16092e965a58ba512e928b632e8a2d176d2cb671b89a7165a2cac56c8b68992f239c64b4bc795862f1a6a5ca6d1376352a4c9c95b06ae264a47ccac311f1305e4848ac9182d2b864618ae09d17241474548e391c637bc4f64a3592c228d24aac9551b252ace4aa8ab29b23245c6c848dd93be13c25b4cb6909e12a861508aa0998b10f46624b39856e2ce252bc90b14ad39b65348e6c9dd72b0c775496b952a25aa513c6a1144d39de4848e769c3b242470e4c05920e3012570ca2d15c13cc62cc8f3094cb23145324bbd95062ef252cc92914b13b9e1808ee69c0b24947024e15950a385272cc9051cb1380e7018b9c963f237458f4e7b9cf638a246ec8dd1169378e61f8de297fb261c4c284f50aca2ff44b28a9f1a622e745dc86131426138c5d38add1bde25245af8c0b19f23aac67b8dd51bc2230c6684d319426138c5d38add1292241c5af8dd519f233da605c97f173a2ee43098a1106762d4450984e3174e2b744a48e1b16be2e5c5f48cf91d5633ec6058cf7175a001c6ea8b19118634c46348d7500fa2fcc4ef4f1b85060fac65d4a0385060fac2678cba9a2b230c04f86291a29287650984e3174e37bc6958b5f19f136ae5628c8e9a8734fc6a18a931b5d3a467488ade93eb2db44fa84f0929b2b3c7558ba716bd2b3e4698ba716be2b3a5b5c92516d5266e5d789da9c6f25fc71b4a3b91422d4c64e49ad94a6054c5b24e0d8492078c0958d799af234aa46ecd2b11aa236c6bccd7d12ca35e2679c38d19e52ec625682af197537765298da29787349c4e18bc292ff25fc5d88ddc92ff37744bf88dd1c1a30cc4d648dd91ba2da45e48a3b17721ccc309899b129a25fc6d58a1d0676280c5af8c33174e360478d89fb09c633dc72b81a31ce62a1c67d890717be30bc4cd897f1b56259450e833b16fe2ed457a8ce5132d2f7e4ef8927028a305c5938ad7158e18041f58bdf175a307400349979a622eb246ec8dd143a0cec5a88a03169a068c2718ba716bd28ee46e8a1d06762d445018a3b1406265c67d81a309c62e9c5af4a3b969a068c2718ba716bd265e5018997147625fc4a58b79183e279c4bf8afd150e2b14363899895fb383461989ac929722e46198f1a94772e9c5af499792fe30cc4fd49999332265c51d8b3e985f266c4bf8dab12ca30bc4a58afd118a23ac5928dd491bb23746ee49fb9b56259461789fb129a36047188cf7140234aa46ecbb11772184c4cd897f1b56259461789fb129a30cc46e4f1b9b56259461789fb129a36047188cf706b639ca46ecd811c6233dc4758e7303f22fac46588dc933727ec4a6897f1b56259450e833b16a230bc501899913362d7c6198ddd1b0238c44d68bb119ee2e9c4758e0d177239cc27186130a9e0d6c0d18d2b1cae33ec6ba8f1b02862bd45a689a11e062eb257ac403150e1b1c5d58af4935b36ac4b28c2f13f625346c08e3119ee18a47394af595ea342a4bfcddd12fe2aac50e833b16a2280c4fd894d17622ee45b48733179226b44ef890d1c8a2d7c6198eb5174e36047498e0d09c634ac0d18cfb17c627ec4bf8bb1135a277c6198e93129a36046958aab1d6a38344e38999132e25647828ac515d22e3457886c717413c165d88a0312fe26b44ef8b5f174e138c0d18cfb16d22f247228bb90e66287419d8b511e0a) (ReplayFast.packedGroup 6 0x138c5d38b5f1cf633941f585e115da347c3c68ef092ff25944bf895098b73c345e4892b15ae380c62d8e1c9343230c4d0497f8ee625fc39389c5177e3c345a58a5b173a2ee41d08a1106762d4456e8a13129225144d58cbb19d62af455f802d13be2af439389c5177e3c345a58a5b173a2ee41758a13131225244d78945130a34dc69c8aef1a7e350456a86851596364c674881b1b622abc3638d351b96291c646801917d2386a4efc2e1035e277c16a8c8293bf36646ef89df17e233bc7238d0712062b2c68b8d0d0032359c6308be913c2364c4f98cfb1d4633a46ea8c63100623145a681f91795341e20b81af173a2ee417589891306261c4d589a5151a25ec4be8b291a0e36fc5238dab19dd316e508833b16a2260c4c38a1b1c3630b45cb89951aea3a8c4de827d176a35244ad8df29c3b3c345a589ab1cd238746c78c5a9c3b3c345a58e6917361ccc70e8b8d1e1a2d2c5cd884914220cec5a88bc9138a2b5c4d68c2d143538765b58ada971b2e347868b4b1cd22e6c3998949130625144c38995170a38745b58ae912062b6c4ac8d6b1a46352450588a30bb633f41ab8eb11c322aca574cf0d169639a45c68ae919f616645cd82eb0e662f24508833b1bde38745b5886512062b6c58989c515ae3cc413d8abd159e284c2718ba716bd2b3e67c8cf7181616e403e8e0f175a0ed45678e7b17ae34ac52a8f1495d32e5c5818a1a9b5f26244d7898503e636ba5c6ce691e1a2d2c508833b16a22e344938d75172e2c0c50d4b8d9e1a2e6c3998e1c9b5f27c44f280891b5d37ce6728a1309c62e9c5af8e7a9c4f22845a985e11312260c6928c9d0bf229ba5abcf0d1792271456b8b9b0e66240c4dd8e690a1239da584cd7b12ca3aaa718ce57167638c45838a1319f22fa45844c6f918a31ba63bc8c50f6e31da4a6c05d1b0923d647a8da6915b2a2c0848c9c91eb23d46d148b3915a22ca5efc357183935fe6bf8adf1bc62f7a5f5c8c503f22faa5a3cf0310922fba5d1cba716bd26ce54280e3193d253e4b5858102122a42653c27b05d616440148a4f187228e46534bf992de25b45304b8190ca24245c0873317f1254e4a9894f1a453c1e2f68b1913da26e421e8b049ccf2d4419d8e671e0e2e9454489ed152a265459f88a116a632744d98df8974b2e945024f0796a20cec7838e810352399c2138d9915da1e3465d4b11884e3662783cc1f16a20cec4f68e67137e3c1c5a8833b13da307c4df8a99095a0c944f18b1116a20cec4f689bf170208bc2c88a11157e0ed412287451cf62dc452e8ba3000e36645bf8b4716be30cc4a68b5715521a447138a1909c62cd41298a2900520e144f48c4119e22edc16f827d00123982588cdcf0c1a27b44df8a991b9e110c4e28dac9e0f3c1c1da8b111be60ed41228ba3099e32ea6f9c9e3094637ca783cb51067627b44df8a991b9e183465e4df39976133c2018d6718c22ed44aa8ce90d223662588c99512da2c446724ba393da26fc58c8f05166a2d5e5c089c50e6628445ab894d1792138c56b8c410ec62e8a782c7111609307e5a8833b13da399c60f8f05153226fc1228dcf0c1a32da782cc1f1e0a399c5a8833b1d0227d40d48df3018632f42018427176a36626f9cb5106762dc47838df2983f3c147338b510676307c5b88b8d183e2dc45a8833b13da399c54c89bf15d227b44df8a99138a2b344ca8a71123e358c6b28a01159a23745628d69163227b44df891f19be27bc6e38abf12c62e044e28a5d05d608bc508896d165625345e484e315ae3124620827b18b20f0c51f8c8e9b8f35944f689bf15322714538891f1b9e371c6e185e10aae1c0c69d89c71bda2adc540895f1b3e36746584a01940227745da8a91076a2b646e38dc50aae1c0c69d8ded156e25744af896114fe2a046cf8cb519620c946ce4ae9800e37046728abf076a2cfc5088a871866253471384e314522ba25c6ce8113ea06a47838df391be23645668a05142228341e18253189237cc6fd4ae9970208bc6248c591881258e4ca8a7114222c445308ded12a6253c59448dd9ad2359458c89ed137e2a644e2899514e2247c1da8ad91b8e37142f085570e0634ec6f68ab712ba257c4b08a7f1502367c66f8cb11dbe367260fcb51067627b45388e67153a307c7828e6716a20cec4e281a913ea2d4419d88dd15da1e3465d4c1f9d0226fc3a28dc31b82371c6e28b95176a265467289c714ee32fc4b18c1e9bdb26546728c1f983e35024e3cbb5167d2fe66248bf9188123765088e231866396a782cb5106762e04399892d12622db47408f0516d62372782c9ed1372109c10e8cf104fa2ed46cc4acf8d0a256c64b4f0796fe2bb43c68cba9ccf2d4419d8a0517022af415786f303d2107c5b88a0d13da25d45a58e6712623c1c7408b35159e0abc78286f3157a0abc5028a0d12ea2d2c52e841f078e2e041758a55138e0c6c6478acb043a109c6878bb51b312b3e5c082eb140a28344ba8b4b14ba2f8c5088e5711722b3a733cb7116a20cec55e8a05141a25d45a58bc916da27d47338ded15ae297455e8b8105d628447498ac5199229546198b1e9e0b28446198b1e938f31242718ba714222b3a5f1ca5300323092749c9bf1532374c6c484b31609374e4df8ad91ba537b65c082eb1d0224c459a8a05141a25d45c58b4b1e622b5a506ca0d1452))) (q (ReplayFast.packedGroup 6 0x15ec56d8c0713762b14582827d1d4a12ca729cad7138a388c72a8e5315b6366400385e1163234846788ea313223a7c4634eb19e1a2d2c5cd884917923ac44d68ad69d633c3450d8e031426138c5cd88491d623c344e28adb1696294c50d8b03172e380c50984e3174e2e6c4248a1106762d446f78adf1bba35d44828c5b11ea2d7c5844eb19cb22c5a6eecf0d1696294c7018a1309c62e9c5cd8849120a37746d388f515523ac45418b5f1c9d3ac64f58e0f1c3a26f478689c515b6286c5818b9719f6380c5a58b9b14220cec4c489851d623a6474f8abf18c63abc72a8ceb196e33c41f581b31dc93ac650d8b03172e3874508833b16a225244a28ea31d6209f40d78b3912ed3abe70e8989130a133c2018b191a8a33c44e889f093d73c3450d8e031696284c2718ba717362124508833b16a237bc56f89eb1c3a286c5818b9714220cec5a88eaf1aea26f450984e3174e256c76f8eaf14362c0c5cb8a1106762d446ba8e1d1622001c58c8bf29dbf3b7c6cc813f16be39ea4f5cc2d13d639cc5af8b089dbf3c345e48ad71c3a286c5818b9719f6380c5a58b9b14220cec50984e3000e228458c8edf175a1a0c0868daf161a2c5a6d7cd5918aa2a046d7495b932a260c4c3899312b635ac0038b111a113abe7868a1b16062e5c67d8e1d1696284419d8b5117363abc56d89bb194630b454d8f0d1436284419d8b51194630b45e48b9b16963abc56d89c515ae380c1758a1309c63a3450d8e031e1a2d2c5cd82eb1426138c5238a811aa53a3659f88a118aa35646d78b17149e3a3254dcc63153635240358e3b1b86255c7884e3b9c763c3470e8a1b14220cec5a88ca3185a2f245cd8b4b1d5e2b6c4e28ad713762a3c5618b03172e33ec70182eb1426138c4c48983130e2a1c5bf800711422ed46b58c551ab22d845338e6d1b5e352c53f8b1718c62924527882b15e938ee71d8a1309c62e9c6f78adf12ca2d7c7088a1c9a93286c508833b16a2328c6168e3b1426138c5d38def1a922a1c5af8cf91d5601bc6954d499e1a2e6c5a58eaf15b638744dd8a1b14220cec5a88ca3185a352478c8bc9138a2b5c5818b9719f6380c50984e3129225144c28987167e001c2f088a11ac2348462a8d590aca04fc6d784f5162e2b1c294882b04c23ba46334f19951e25244a28e25000e3c647284d499e1a387450d8a1106762d446518c2d17922e6c5a58eaf15b6271456b89bb16062e5c67d8e0305d6284c2718b61167e29dc6a48a471502318c6a9cb171d1b20ac7464d49951e260c4c38a9b0a9a370c6e28d491aa62e5442b8cc09d1b297457a4b61930e38747868b9b16963abc56d89bb13062a3c0038d6b163217845e489c515ae286c5818b9719f6380c1758a1106760cac6e78ac915362b14631875316c1328e7868b9b16963abc56d8f0d1696294c7018b9b10922f244e28b6515ad38ee7868b9b16963abc56d8a110676286c5818b9719f638ec3a98c63153601c45e489c515ae2a3c4248b511312260c4d68c2d19463c3470e8a1b14220cec5a88bc917362d2c7578adb138a2b5c42489ad185a2c0c5cb8cfb1c761d4c6318a9b00e226ec5478def1306261c7468f0d1436284419d8b5117922e6c5a58eaf15b6271456b8849135a30b45818b971c76154c5a68cfb0ea6318c0388a1309c62e9c6f78bd11a562d7c67c4e8d9d1a2a6c4dd8a8f1312260c5358a8714fe2f6a746ce8d00d6255c7194ca3994629ac5438bab16fd242e529890b1b4d328e7868b9b0c2637bc6968c0b118a1edc6518c771af138ee7868b9b1c062f245a58eaf15b6271456b8e3b1d123aac50984e3174e2d7a744c2eb0fd220bc7448c91148a28fc49f8c8c9c773c345cd87e91c062f245a58eaf15b6271456b8e3b1bde2b7c4738b091426138c5d38b5e9c77152471d86eb193536de4ca8983130e256c3428d6b1b6e001c7874e479632259470e89951306261c6b58cf112fa391c10e86911b320b845768d3d0f1a36b2758ce1d137a260c4c38a8d12b61a147588b291a9234e413e899698ef241c7868b9b0c2618a463b4b6184f6301a62dc5251d33296c74c4e039c06284c2718ba716bd380e7868a1b1c06284419d8b51185a2d2c5e48c5b138a2b5c3e18e0f1c3a26ec67c8b61048a332459f8d9914f21a4477d8dc096c333e47868b4b14220cec50d8b03172e33ec5e48c5b138a2b5c3e18e0f1c3a26ec7018b51185a37cc2f08b7918c629744c38983151e001c6b58d69163230045cd82eb1426138c6f789af13562c146788cc9158a2d841da8d8b12fe276458b82a1149e2bfc6954cc99e1a2d2c5e48c5b138a2b5c3e18e0f1c3a26ec5cd82eb1bde26bc4d580070bc22bb458c8d691b9e1e345828a49196e2b145b08abd0d8e332452a8d2a92ff387462d89bb138a2a045ed8c551ab236ba652c6e1062632925f5cf0d1736184c5f588cb0c152bfe1298cc893ff153c4ff4c5b9e1a2b6c62d8b4b10f6383c5e4892b15ae2bfc7788e1d084e36640038b19043a33c44c88cef130e26146b084f515da1e346b48d5f180225944738f0d1696284c2718ba7173616440e58a11067637bc56f89af13562d7c50d8e1b19f22c245cb8cfb12fe2d844f38afb0b4a34ac6e58eeb14aa2c5c6318a2708ae2c2a57fce0314220cec5a88c2d1435388e71183eb15fd3bc65c28f0d17922b6c4958ad71426) (q (ReplayFast.packedGroup 6 0x2aac6b489af1356383c47589c51526091447f8e691cd62d4c6ac8e1d151232e46b489af13560fd43798cd5175e327a735cc9d19a233526afca1309c62e8a475c9491c3a2a2459f85e1128a3484576878d132a260c4c38d27084e23ac70e8a89167e17846938427129225146908aed0f1a2ed465c8d611abe26144c389ab131e36f410e84f51cd62542475c8eb19d732e46b08d5f130a261c6758e550ee6254427a49079c3a3c3454489951736184c6f78adf1312260c59f85e113e233e467b8c0b118a241c73d89f119f233dc6058b851c3a2a2459f8aed0f1a17844ca8cb912ca3aac7128c771c1e0a0c78d8d27139e27ea73dce7b1af629a407a8d2518d22a4c60281451a4e383c7348bd5050626444c78c9693e3284c2718ba293cb38745448995131225244c189af128a26140f98bbd1d6227944f88d210066350c5348d24943f383c573c509124e3c345cd8733179239dc56b89c515b60c04606892118f9347670e8f0d15122e6c508833b0bc2228468e8ae7143e2f0c5708e0e97872bb43c685e11c3a0a0c65d83eb178532e670e800719722a2c59f8a4d14352b865708c63152e04245354a4d949a383c1038a1309c63c345d38b9b1092284419d8b511bde2b7c6168a211c2a39cc0f18b5f161132e65268e0f040e284419d8b511bde286c65c8c2d1c1a385265cc0071c3a2a2459f4ed59e1a2e6c6f78b071daa34aa535ca6b19720a6c5c38cc3081a32fa76ac06f1da929360038e1d149a2a2459f4a4d9c3a17b42dd84cf040e26bc5268a03138a2a4c7228a8b177a0a0c4ed8bb1175d39167058f0d1792280c4e28ad7149a23a45cd88491426138c5f4890501b639145048ba31c9d39165098def1a5633e42718e449407293447489651c3a3c34103851514220cec5a88b9b1bde284c4a48adb1a120fac5018a2d157a17e41fa86f3129633ec6798b4d18c63ac402589a31a02140c2b28bad12222fa46228d791e1a2e6c0e58a1309c628a459287f917d92c967558b25165e302c52f8b169af335e46968a3292233c345cd86131bde27cc4888c0b134238c24a5cb971222252a516ca4d1a120fac2678cba946728cc6054a5f89d63c72488cf0d16062cbc5cd88491c9e3ac44884cf39e1a2e6c1178a1106762d446f78cfb169a318c3f08cf314be28b45148d7c9a472a4c4e183b51b8124367868b9b109224346fb88f4949b25244a28f0d19fa38745cd8849149a2a146918df30b5e342474c8e6912122aa46828e1d149a2a144a489451e1a33f46918df315522f242d78ad71a123a6473483351212261410389891b6a333c1348acb11ce2e6c4248a111bde313c4a18df71b463c845288d78928728445268e1d130a081c4c48a85129225147868cfd1a4636d46678269189e0cec4a18c631be616bc6848a93048a37044e18acb1c062e6c29b8b511bde2b7c5098c2d12962fa45978e091af623c447b8d2b1aea1c1c67a8a6d07ea2d347698411139129b62678cb69a0b33ec4a58e071bee29446d14d239c3a2a145468989130629a46918d0515263422526ca13149a387450984e31bde2b7c5458a6d1b422e8c6bd4a6d94262fa47054a4d949a3c345cd88491426138c5368949128a33f470e8e991a1236cc4a4894519fa387426786f70a2a36841418a69197228ac65d4a6d9cd237dc72c8b17143529365f48e0a92872a3470e89891306250a74cca93048a3a626d9cdef15be284c2718ba31af537de7868bc903221c2c6fb4da19e1a284c2718b9b109237bc5f78d2b174633e2701ce03148e3682701c949128a33f45468e1d099e1bdc28a89891306380c1418a691a0a32e45498d091a4636cc0d48cba9c073c345cd8591039637bc56f8a131c062cbc67c8d7b1a562d1c5f48a4d1bde2b7c7018b2f1af633e46958b47129633ec4a489451e1a33f454682071c3a2e6c0e58a11067626244c189851be616bc6848a931a0a29b46318db5199e09a462787070e56306a526cb23149a115c5138ce29b433c345cd88491bde2b7c50984e31c162e8c5f48d7b120a3682691c2071d6136d670e8df30b5e342454985ed0a2a00dc6da86f313b537ce10385151c3a26244c28df29c07081c28a8e1d14220cec5a88a1309c626244c28c2d1e3a241458b8df3129225147868cfd1c3a2e6c4248bc9155236942d78ad71a121c2c54982451d3239a26f9c9f113ca09a46da4e999376370270ace1d1e1a2e6c4248bc91426138c78e890514422c5c6d28aa901b6385456b4e539e1a2e6c2c881cb1bde2b7c6bd8a2717c93ac670e85af1c2927ae5408b1c9c3b286c5818b971c3a284419d8b511306261c4f58e0f1d6230b44ca8e531d3237cc00385e11632380c4de83b51a46349c1958ea29c073c3470e89eb1c1e286c508833b16a23ac46168e991be6001c58c88a10bc22c0c5cb8cfb1c062d2c5cd82eb1792284c2718d751de227144dd8b7915ae36bc6318b1714ba293c4158e3515913a667298abf13d6383c7868a1b16062e5c7018b4b14220cec5a88b9b048a1a1456d8e991ae9394e50d8a1106762d447588c2d13d6383c72984cf08062ed46f98f111322391a729ca1b14220cec5a88f0d1d6230b470e89eb1c1e2c0c5cb8cfb1c062f245cd8949128a394c5088f0d14362c0c5cb8cfb13d6383c70e8cb719d60f1c6278abd06762d447588c2d1c062d2c5cd82eb1256) (ReplayFast.packedGroup 6 0x383c4de8bf1060e2d7c70d8ad719f22e5c4958a1519ee2d3456d8a51151e2c1c5768a32979b284c2718ba7179a2d7c5524bcd9426138c7868ba7173621246f78b5f19f234ac5e688d31d0609245838e0e979b3c345cd88491cb2284c2718a1b162e2e9c5af8e37197235a470e8def15be26bc4d58b091af62ef45e68d450f5a3a1c7078c2b1c5e309c6858a7d13863bba743c9051e1a2e6c4248bc903c6369c6d28a41147e036c56b89c51d0e2b6a552cf0d173621245528bef1c9e3b8a71bce37120e39a271bce371e1a2f2473c890d142a2b5a758ca6714220cec5a88c2d143538de5338a1106762d444828e3691f33c345cd884907723a0a583ce1d1bde34ac583828311f139e65238a4114ce284c2718f0d174e2e6c4248a1106762d445e48def15be2d7c50d8cf9185a29445258d2b162e241c7348df71cf22b5c4e28eb115b635b44928d1712022afc67c8cf71bde37844768c0b1d5625645348dba92033a0c6d28b0901d623bc51e4e799c3a2b347868b9b109237bc56f80db1cf2369473981e31611241e65c8b19137a2c12486ca6714220cec5a88f0d143630b450984e3174e2d7c5cd88491bde2b7c6fb890d1b4e3964584890703c6383a50acf0d1256285456d8959120128565338a1309c63c345d38b9b1092284419d8b511bde2d7c50d8cf9185a33dc50a8de11815241e70e8a1309c62e9c6f78adf16be286c6bd8e4f1c5e2c5a532cde114c924e649c8bfa92cb32e458c8f0d179226ec56d892b15ae087467748e79bde2b7c46a88db16112bb665c8983130e25646b54a0d924e3c345cd873310ca31c2502ca0d14092f9e5f38a04920332e44c189871201299e70e8f0d1512265465c8b9b039637bc56f8983130e2cfc2f08a671c1e2bb44738965120e2e5c4f98b03165e2c244c78aed11ce37bc56f8f0d120e2e5c5818b2f1612299c7078e1d15122cfc2f08d1f132a2e6c30989891306372c6d48a69180a34944668a93152e36547544dcb920e2e5c5818b2f15da25945338e0f1bde372c7038e131ca62c8a4c7cc0b12ae35ac4c78dc9146229a46e58e071c262f94591490795da299c7078e1d1e1a2a244838b3f0bc2284419d8b5119f635d44ad89931c5a240c4de8adb18c639a418086c51d392bb65338e0f1c3a3c345448907167e2bb42f08a1106762d445cd8def1292251467f88e913e2357c48389491c3a2a2459f8aed128a33fc508833b16a2289465c8c010aca256466e4a259aea2e5c70d4d5f9c362e5c6ba8d5f19f23aac67b8d2b144a302c68a88c315b627fc4e18abf1e2d27c648389491c3a2a2459f8aed128a33fc65c8c0114220cec5a889f10aca382c5cb8d7512b233724f8ce1d15122cfc4a48aed128a33fc4f88cf91d5633dc6058d591c3a2a244838b3f14220cec5a88cfb1a3a35d26accb971c15299e4838a1106762d445338d75172e386a533ca671322356470e8a89167e2bb43c685e11c7e349c2138d5112ca263c6754d519c3a2a2459f88a118aa178453389911c7e349c758842715da1e346a88bb505c226544c489491306251467f8bc307d632ec2fc86f314de268c6928cd3039209446874a679ab238745448b3f15da17844ca8cb91292260c4a289871ad623345338db719fe23a45e18d5f13fe2afc7114a67930e260c4ca8cb91ad6356470e8a89167e1784533896512fa3c5c47549ff9e1a2e6c6f78adf19f22c2467b8d2b13fe302a6acc907132a32e4508833b16a2260c4c38d59132238745448b3f0bc232e46ae8c011292251450588af1a42263c5e38c9707ea298a6accd6b12b235d45cb8e0a920f38745448995197235746008949130625144c38907167e17846ac8d2112ae35ac4c78dc914d22b9c64b88af07ea298a573ce0f15ce252470e8a89120e2cfc2f089451ab234844ab89871306265465c8d6b131e37245348d5d163230044dd8d27043a317a573cae71cd135664838d59194235644838e1d15122cfc2f089651142265465c8d611312260c4c28987027e15945c284f5134a264450549a59c4626945498b7914de3492650ce0f15ce328473449a595da1e342f08d1f1c3a349c4d289d50bf232ea711ce1d1e2e388c6934ca19c3a32e46ae8b19180215945058cdb132232845314d599c3a2a244838b3f15da1e344508b531ab231545da82e10bc2265465c8d611312260c4d78985130e27944838e1d15122cfc4ca8cb91306261c4ac8bc31ad6383c4de8ae71cd1279609f856513ca13d450f821d1a4e2a4c4dd8d251cda0a0c5d8899a943f39a44848a1f197238745448d69135e26ac1418aa119aa32745fd8a9313a2349a573c90915cd241e70e8a89167e2ed465c8907132a35844d58b851a62259409f8e251c4e259450984e3174e3b545af8cf89c4f389c4e28dbd043a2ff2713ce0f0bc232e470e8a89155626546b489af1356349c54989bb1c4e39a46688cd49a6332e44838d31170a38747868a89167e2ed42f08d611426138c4a48945130a261c4d58d211cd625e470e8a89132a26244c18a9316ae34944bd8f1692f32b6c693857d084e25e46de821d09ea2a7c5d18f0d1736184c6f78adf19f235ec67b8d2b018e31bc605497992923c344a28d211c3a2a244ca8cb9173626244c189871ad625e46928a491c0a2f547344e6b929238745448b3f0bc2251469089071b962e144508b531972)))) (q (q (ReplayFast.packedGroup 6 0x13461d800719ca33f270cc9591c312e6e4288431173624944b284bf1d612e6e4848e7718fa0c044b24abb96a2399c5ad80150136046c55d4be78862154c5f38c92966337dc4e08b80982f249c4848c1718fa25945cd8b309bef2a546fc48b1937222c2749cf070bf20fd454a8e8f13663a4c7404e8f887a27b24a7c43d137a2c1246fc8df12ea28847394d83800a068454a843d1372253c6c14dd1821225ac4f64a3b94763742617ca9d185d2bf638889ec94c3013461d8a609c3b2e945a5801915b52d760c8870b12c9396672b8e591431242e2718ba716bd3c36786890a9e073c0c29b8a19070a2e9c2718b5516a2399c19d8b5b16da245448b8dfd031a227c5ae4c7b9c3a31ea47acf0d11e9261e4c38afc994b32947814bf9930e2fe2758ceb11d1d329e6538f02916f3ac445b4e599e1a3962710c9871c41351e4c38d4693f3261c4fc4e41930e39024d6cf0d135939ce7868e72963f261c58f4e9f9d3e3c0a63fceb118fd25c678689709e6337dc7984b6b9d622daa636ceb118d93a2e7868e8a9cef3ac473b4e61930e3982773cee71e053b7676e8f029cbb261c72e4a2394463c0a71bce371226245c55e81091bcd2d967868b649baf261c6eb4c5398a62e5a633cc671e0529864c38a609873284461c4b4d969a2e5a5b9c98716e536064c38d809bf7261c6fd4c259bee3092606ceb11819305e7588c16957338dc55c49e9942227a25c9ce1d17252aee5338aba940f3c345034da59e1a36926d1cf0d1b4524665cd841c96ef28445bb4c079bee301a5dbce37176d324e70e8c92941f38dc5074c8f9bee323a63eceb118f92c9e5cd835c96273ac45894c719d6231c265cc85109be1a9c7588cb9164e24944fa891512322ffa734c9871cd2261c49289f51866375a734ce69032227d46198dd69cd3261c7818f0d1cb235fc4848c331cd22d7c6eb84e3143225d474089f516aa31046ef8f0d130e16bc4848abf11de390447a8bef14a62c7c5d2828301c624e4563860113c61dcc6e64ddf9bbe345c74e8ba5116a2dc407181510bf211e449cceb118e22b1449c8cb691df3c3478188ef11da36946d380eb147926fe4df89ec91c7236447149b1800e26c44cc4c5b930e3c0c62d8e4092773ac463e893b164d2da671b8a41147e2eda611ca210d2e308a4b2c96516d13b6e7868eda972f2e5c6284cc587ea331246cc98711b2237c6ed4be39bee296c5f1496597922b6c56b4d9b800e04fc6cd4e5b930e2db45d38b3b1cb539a66bf8ba716bd37de1758f029d631ccc7814e1d8fd23c0a533c5371e0538de1178f02997319c47814b9b87423c0a786c8491e0528462c88f029ba32a2459f4d7f930e35fa485c9871a8e38847488dd1121526c64c389bf1361284e1528c1c96973c0c4248bc9169626b456b4983974a3c5c4fa4adb938a2b6a4c3c9871306284c5088f0d09c60cec5cd8bc916a219c45d38cb9163238dc5338e1d1d6237dc734896516be386c67c88e7172e33dc67d8d7512562b6c54789c513de26ec56b8bad1ad624ec49e81971816284419d8def1e1a32e45338e1d1d6237dc7348e1b172e33ec58c8e3712562b6c4f78bad16a235d450984e3174e2d7c5cd861314c9302e60589571d56235c465860b103e3b2a495cf0d1972299c70e8eb11bee39a458c8bc912562b5c10e8d61135e284c2718ba71972299c70e8eb11bee39a45af8cf91c6e0874508833b16a2386c5cb8d7519f633dc4b28b191802065c0fc8cf1175a2f3c60549af99de26bc4d58e3714220cec5a88def1e1a32e45338e1d1d6237dc7348e1b172e35d45cd8965158a2f244958ad7043a33ec50984e3174e2d7c67c8a211c1e35a458c83a101622b7c5848eab168e34ac6788c2b13223bac6318bcb0fc223244e486e118e5358671b8a671c3a3ac46fb8e69043a284419d8b511bde32e470d8b971aea284c2718ba716be33e467b88e712ca358456f8985130e234c46b8beb1af6302c2b2804b09e9299e5338a1106762d444828c2d1435387671b8a671972387450984e31e1a2e9c508833b16a22e6c6f78adf1306261c4a48e6916be286c70d8cf9185a2e5c67b8aa519f635d469588f918163a0c5468a1309c63c345d38e1d129239a45af8cf919ee23e460589651562286c5cd884914ce284419d8b51185a396458b8a851bde2a946958e371c362e5c0588adf11a63a1c6bd8e0f177a1b8c2b282b7050638bc1bd8c551a06349c47f80fb095a2c6c3a28ac518412a365848eab04922a344ab8e0f1ad60a0c4dd8eeb15b63a7c6314e839c6e284419d8b511bde3c3470d8b971aea299c50d8c2d1426138c5d38b5f173621245e48adf1d06369c6d28b0914b2036c6f88ada91f3252473489651c6e284419d8b511bde3c3470d8b971aea299c50d8c2d1426138c5d38b5f1736184c56f88f903f22c04584496594220cec5a88e1d1972386c5cb8b19169a0c1c4b28b049293284c2718f0d174e2e6c3998a1106762d446f789491c6e284419d8b5110a228346ba8b971c3525264a4892718da3ac45af8e1b19f22a945cb8cf71a5633ec5a68bad1bc232e4600807b0542336a6f0cc0b1bc223140a28a56929338dc508833b16a235d45cb8e1a9c6f299c508833b16a238dc6168a1a9c6f38dc65c8b191c3a284c2718f0d174e284419d8b5117922e6c4a48905170a2f346fb8a211cd2) (q (ReplayFast.packedGroup 6 0x244c0cb89e312ca2b5c55c866919d93a7e72e8d2b174e138c5aa8b711aaa3a7c489837116b224ec59a8b8f183e27d474789ef1a462c6458249ef983e34ac5d384e316aa2dc46aa8e9f13ea2a4c49d8b351d1e2e3c489819713c62ac44f784b31b1227b2489cd2b1226395c5d384e316aa355472e8b6d14422a5c4b28dd316d2397460f8a9713ea2a4c6e98b6d12ca288449d8b351d1e35545c78d2b1226395c45685ed16322c12456c8ad1ce52da65b887e108fe0fcc5b48a0f1726324c63d88d103c625040608da31b2223f447d8461123222fc4724e73920a39cc4b880db1b4a30cc0f18dfa952f397460f8d2b174e138c5aa8a211aaa3a7c5b88a9712623a0449d8b351d1e244c514877b16a626cc72c4a2192762cd472e8c1f1d1e35545c789751a56244c72b8ba709c62d545a88a2116b2374c4988929126e3a047268a95145209f4259877b157236145a985f9155a01744d98bfb164e28645658765061e00a44648b5b13d211bc7304a29983e24ec59a8e8f1aaa2e3c10e8cec957334ac5d384e316aa2dc460f89311c9a3a044ba89131cae28845ac893b166a3a3c5a8877b16a638a455c8abd029a2fec3b28b5a957335546958ba709c62d545b887e1126e2ae45148c33163d374e5ac8e5d183e27d449d8b351d1e39346e98ab112762cd472e8c1f1d1e27d45498e4d123e25d456d8d55171e3c1c5b28a930bf22de43a28c9d17f618343818dc514ee2a145d78b95197e07fc65e4b659b1212cc5824c1f96da34ac4898e57174a307c6aa8ba51a56244c72b8a5316ca241461988f518b52d965b68ba51a56244c72b8a5316ca259260fc153183d39766198dd6927735fc69589131cae355442889270c82398c49d8c7d0322259472e8b6c98af12cc62b8df69a572d7c6bf49fd9b0227f46958d2911a630fc5b94c239212294c0698da302a231c2745ce8b1431355661988e31afe27b46aa8b5f174e138c62089c11226395c2598975184627144988b4b159a2e6c6bf8975122635545af8e57184627145a58ba709c6310425988ff076a26c25cdcb9b076a260a611cd7f12ea27b46aa8b5f174e138c62089131cae30cc58c84cf0ef62d4c74089f518462cd452d8cb713822e9c2718b550ef62d4c49a89371c3a2a547148e8f1b0e2ab402e8b711cde2af47494a5b98462cd45ac89b114422e945298a5a9d272edc5148b1e996f395c6118b35174e138c5aa8e59196e2e9454a8e93150a293a65bcbe3157a0f0c65b847916e135564898d551cae2e9c2718c4118662fc44898d551cae2e9c2718c4113da27144a78931138a28fc4898d551cae292c56b8e5d1715253e59a894f169639744ba4bf19d02375c4fa8c2317e22cd252dc55314b63092611c90510a2219464f4a4b8e162d9251fc9131aaa395c6198d8113da2e9c2718c4113822d544828a47147e294c5258a51174a28644a78b35184621444328b591bfa21944f68a951226395c5d384e3188227045aa8905050639a44db8ad91d0232e407185af13c6276c393877316a634424dbc28313da2a544e0846313b632740718269136e3a041da8d231b8a2d0c6ad8b71119a0b945114e6990ca21444f68a95174e138c62089c11226395c7348ad91a46118c53089db159632926fecdfd1a562db464f89f512ca2b6438588a316260af43538c291c32278a64fc191124a31c26aacb5f1afd26c66bf89ed1372244c74789b11afe2a545588b5909661dec6c28d5516a62ab45af8e57174e241474584e314322d546208a851366017464e8c9f1a4e2dc455e869512623c5c6708abf1c6e2da476d8b6c9363253c62084e3174e2d7a76dcedb1bf3036c4b24c23966a308c428886508622c4a527c0e313b539de4e08c0f17a63a02597cb2f1afd3036284890910ca303449385091ced2f7e58a88fe981b30344b24c1f803225925cdcb6d166a2e6c5ac4913922635fc6198b5f174e138c5aa8dd716da246c4f68b2d1502286460f8913123627b45968a811afe2d7c5d384e315122f7a60fcba5183e0c6c5274a81937226545408b1d0bc237e44d88d27136a2f4a527ca4f070a00a46038c8f126a28e461c896497bf244c4f689b914e22cb455889951d1e2a545ef8bd31d0237dc68c8a351b0a373c509879315212f7e4f68a951d1e26e4538899518822f4c4a78e8109662c645ef8953146a366c4ae8e509bef1c0c2318c9d193e1a545d74a139426361260fcb511562307a489cd7f16be2cd44898df715122e945408b6d10a22ac45d38a1909c60e145aa8b51137e307e00a855316b6307c5ac49bf980e3cc42e189649bef2cfc6fb89bf1afe27b44e08c41121537de4898b35132a246c4f68b2d1bee26c45d28b6b13e926fe4df891316da2cd442886411192116c5c28c1692d325a44b7896d116526fe4898b3513da26fc4f68b351562265454a8967170227046fc8b3e92cf242c6bf49bf937e2e924b4ce9112d2259c459491392262fe45448ba5150e2a04496892f12ca35fc6198f0316bd2fe64898bf9166939766198dd697f32cfc003892d125e25945fc8e5d1bea396c2718917122a2cfc558899513da2cc455d8ba49227244c61988d892272cd45ac891512262f9c544892d125e25945588995187e378c72d84e3167e2cc44f64be797ce2e924dfcb6d17362d64432885116d627d44b289bf1532261c13d8ca514c2) (ReplayFast.packedGroup 5 0x2d641fa89b91246375c4ba8b6d17922d746368e5913c62a1464e81711ae21e3465d8aa901b62b5c39380e30ee62b5265dccbb15821dcc6338ad693732cbc59a890910ca31c45ae8dd716d9265662084e3174e2d7a611cb2f166a166461149ad9afe2e9c5af48b7965e2cd42cc8927116e26b44b288e316d926b65978b6b16692cbe6bf8b2f1882138c5d38b5e965f35fc49d8b2f174a27b44d68b5f174e138c6248afd16aa30cc4ca89b914e2269c54088e3143225d41c28bc91e0a09f42598bb51a8e3884617895312ee25747408d1f00522d444ca8a71138a2a646e78ad7146a2c541308a871cce27a44fe889f16b53a065888e809e0b35fc49d89ed16be2e9c2718c4913723c124d6cd7f135a395c5af49ad965e2e944d68a53120a38746198dd69c3b25d45b68e1d12ca23d46198c5a965f27b45978ac315163a3c581893b134e2a544dc8d83176a38a45ac896b13723a3c2f68b19160925ae4b58dd10b022d346248c531b122dc42718c57174e2c745f488df1dba2cec7204e2995863c1c7144ac39afe24ec5618c4909c62e9c5af4ac39d1e2b0c63e88b113d931f67478c7d16b20fd43bd8b5317f62b2c2598bd3174e395c2718b5513da2a544dc8cc51b0a30bc5238a85155a39bc5b88a191d0200a478e830f11fe2ddc4f48abf147228dc5db86df186627f25e9cb5f1afd2b0e58289b913d931f66bf8c7d1d1e2b0c5e989ed1372370467689ed043a3a044dc8e8f136627b44dc8a95158631f47478d870fda2f7c2598b0493671dec5824ced99da26cc7458b5e9b8335fc49d8c4909c62e9c5af4bdf9a3e2f7a4d9ca9509661dec58c8d1f185e2d4c58a89b31b823a025e9c9ed11632a244ca8c7d1d1e269c5388a95137222c45e98e811b1a269c5404d8d98ae28d447f87931b1931f64f68e8f13722c146a3827c9dbb078c76e4e8b9d16395a63cca95138214fc1fa8c7898ff249c284869718fe248463e48db91b623547204b4b9696308c4928ada927724ec59a8d2b1d1e307c61988e29a5734ac5d384e316aa3554489819713c624ec59a8cef12762cd458c8ab1137a26ec5778d0895632c642598ab11aaa244c1b88b5916f23424577894d13d933be2948cee929b2a744a64aef9a562e9c2718b551aaa244c0cb89e306e22d643b9893b166a19a40d78aef0966346c13e81f912aa312c03d85031a8e30cc7484ab19aaa244c1b88b5912762cd45588e5d171e307c7478e9f12663a045498ad109662c646918d8913d92b466958ba709c62d5472e893b166a307c7478d55171e244c0cb8ad113c53a7e6958ba709c62d5472e897517923a7c49d8b35183e3a3c6aa8b8f16da))) (q (ReplayFast.packedGroup 4 0x26f47318ba516e229745028b3f184a2d7c60780191cae2c142598d8514f239da5dacb5509c62e9c5af4c0f924e303c4fa4b3f9afe249c4de8e63174a291c5298b5f1cae2c1413e8bb5167d398e6bf8e6312e6395c5af49739afe24ec4b98c4909c62e9c5af497392e63ad448d8b2d13da2a5454449739d6a249c4b989ec9513178454489eb1cbe37da731cd7f1cc62cd4747892712762d7c5d38b3709c612cc624897313d9398e4f68d7f1276398c5af8ba709c631246198ac51556249c4718b6d16ba39645428c791866238c5b68b5d16b2237c48289f89cc730cc73188e316d9398e4328d7f1556398c5258a5116ba24ec5af8ba709c631246198d8119ee249c64f8c7112ca240c06d89ed1b4a14fc6d18a0711b6247415089689b4730cc4fe4a078772281a525cb5d1496368c4b28151193d281e1ad89f896972e942cc8b4a920b241450381e3148236947738df895332a6460e4c419cee249e6bf893b124e31242718ba716bd249e6bf892716da2d7c5d384e31882265445b8ba515123ad45978b3513da2a546068a3b07ea2d62493cc331bad22de6bf8b5f18662e9c27188b7188126566bf8b2f166a26544938c4109c62e9c5af49959afe26546bf8b2f166a242449d89ad09c622e45aa8c4918462e9475a89ed152a219463f8b5f1866) (q (ReplayFast.packedGroup 3 0x238a57ecafd166a26f473189751696395c5b68ba709c62d545d28599124e27b44e08b6b13ea25942868ca71e6228644f585e115b22a645ac854d0ea62dc24decb5f1afd2bf64f6892715fa26f45828d7f16be2e9c2718b551866249c29f8bb515fa26f47318ba504fa12cc3bd894d18ba2e0c5b88caf11c627d45f18afd124e14fc4de84b31b0a29e46204be39cae00645f18f0d04a60a844fe4bb59afe2bf47318ba513da2ed45238a5316be310472b4bb5976a2d644f68abd1cc62e946198c25124e27b429f8afd137a29246c284b316093096612887b1bae303a5dacd7f176a35fc19886c713da249c29f8abd15fa) (ReplayFast.packedGroup 1 0x5a88d7f16aa138c5d38b5e96a32d4419d8d7f12762bf462484e3174e2d7a57ecafd1866))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040181010000004000040480000000040400810400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040181010000004000040480000000040400810400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ _s 19 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
  exact peel_all [8,34,40,47,58,66,103,106,114,134,160,168,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b20,b23,b29,b33,b51,b53,b57,b67,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
