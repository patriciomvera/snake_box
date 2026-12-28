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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 65427989127267)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4276601) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4555263) (leaf 124806046703747)) (leaf 4210991)) (.fork (leaf 4260169) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4292973)) (leaf 87421443301511)) (.fork (leaf 99516339658901) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 85218258296859)) (leaf 119311441764553)) (.fork (leaf 123710025162959) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 140202833862863)) (leaf 4555181)) (.fork (leaf 135804653068499) (leaf 4276553))) (.fork (.fork (.fork (leaf 4563499) (leaf 118207768879239)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4497955) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 990414902064898750246649167888)) (leaf 99513654485013)) (.fork (leaf 122609976598687) (leaf 4440549))) (.fork (.fork (leaf 138003407790235) (leaf 55024167)) (.fork (leaf 1010224360840251973481320841240) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926621089889)) (leaf 911196408632676376074215096368)) (.fork (leaf 123709622509781) (leaf 4342097))) (.fork (.fork (.fork (leaf 455724622579) (leaf 18144022454287)) (leaf 4473301)) (.fork (leaf 655) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4571575)) (leaf 4407799)) (.fork (leaf 69823216672815) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4407779)) (leaf 43488321625)) (.fork (leaf 4227449) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4440571)) (leaf 4292939)) (.fork (leaf 4440475) (leaf 4407751))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 132507057823917)) (leaf 1119161876109595754168954421316)) (.fork (leaf 4432411) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 5021876)) (leaf 4596271)) (.fork (leaf 70927023825015) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 140202833862871) (leaf 4473223)) (.fork (leaf 53778831) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 35736342749209)) (leaf 44535388905541)) (.fork (leaf 453979579121) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 140202699514015)) (leaf 4505997)) (.fork (leaf 100617059360903) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53332287348821)) (leaf 4358509)) (.fork (leaf 4374789) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 53926305) (leaf 103916265447477)) (leaf 62128917192781)) (.fork (leaf 1129071441495703231432567619656) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 61029808201775)) (leaf 140202833862815)) (.fork (leaf 136905641205941) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4588005) (leaf 4276569)) (leaf 54680061)) (.fork (leaf 4506001) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 48934106112023)) (leaf 990414901474535384244131266576)) (.fork (leaf 4342091) (leaf 84122371432583))) (.fork (.fork (leaf 44964896879) (leaf 125907840344261)) (.fork (leaf 58186665) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 140204444672215)) (leaf 1208304440598833875861399470184)) (.fork (leaf 106115691372719) (leaf 42414448713))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 54843921)) (leaf 1138976170883411369896696709196)) (.fork (leaf 83022322917507) (leaf 65428391780451)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 577)) (leaf 136905372803301)) (.fork (leaf 4235779) (leaf 58384657))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 38655893521)) (.fork (leaf 139103053652125) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 767577834835439091427274276902)) (leaf 4260177)) (.fork (leaf 58384725) (leaf 39192829977))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 931005867666333557036501762104)) (leaf 35736342700049)) (.fork (leaf 473846227747) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 128107668906183)) (leaf 4358453)) (.fork (leaf 68727597867061) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 130307497500845) (leaf 62129722466349)) (.fork (leaf 52229017165851) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 53332690001999)) (leaf 4440531)) (.fork (leaf 51407077454) (leaf 55777923))) (.fork (.fork (.fork (leaf 673) (leaf 135804250415303)) (leaf 56138415)) (.fork (leaf 1188499817268455153417153937504) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 140200686117047)) (leaf 53330676293649)) (.fork (leaf 53330676293663) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 657)) (leaf 56351433)) (.fork (leaf 4538783) (leaf 4309323))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 67626072694811)) (leaf 693292364427837485998026178568)) (.fork (leaf 647) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 66528305913909)) (leaf 463241732871)) (.fork (leaf 140204713140347) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 58384737)) (leaf 56892171)) (.fork (leaf 136904298930329) (leaf 4555189))) (.fork (.fork (leaf 66526426882073) (leaf 172)) (.fork (leaf 96217938911367) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 35738356146207)) (leaf 66526426865737)) (.fork (leaf 4473321) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 29139004465157)) (leaf 31339772813337)) (.fork (leaf 99517816021045) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 827006209981051255601953849414)) (leaf 140204578889919)) (.fork (leaf 44535523123217) (leaf 463107498759))) (.fork (.fork (.fork (leaf 58384741) (leaf 841863304062557166928214392852)) (leaf 136905641074869)) (.fork (leaf 55401045) (leaf 70926620958809))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4555237)) (leaf 46843117578)) (.fork (leaf 990414902064898750246514917392) (leaf 44025258081))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 140200551833759)) (leaf 24740957888517)) (.fork (leaf 871577492225609516479488393248) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4260209)) (leaf 4571537)) (.fork (leaf 631) (leaf 5014111))) (.fork (.fork (leaf 123709622493337) (leaf 467805692693)) (.fork (leaf 57645927) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 4243717)) (leaf 40669405231)) (.fork (leaf 1178595087991454503741959667804) (leaf 56711925))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 57629541)) (leaf 74225826193411)) (.fork (leaf 70927023611969) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4342041)) (leaf 1188499817268446144018875940960)) (.fork (leaf 68727060930605) (leaf 470624609051))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 109410601984131)) (leaf 4325657)) (.fork (leaf 4309265) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4538849)) (leaf 53332555767885)) (.fork (leaf 1168683104938148213610415063128) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 51129505521691)) (leaf 4407803)) (.fork (leaf 138003407855771) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 134705544192197)) (leaf 58384743)) (.fork (leaf 4309329) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4440533) (leaf 69825498701855)) (.fork (leaf 457066963705) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 66528037642341)) (leaf 443509318355)) (.fork (leaf 4489679) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 1158785629363652716749034913876)) (leaf 4358451)) (.fork (leaf 48856629288) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4522395)) (leaf 111610833232003)) (.fork (leaf 693292364427837485998026178580) (leaf 4260119))) (.fork (.fork (leaf 4506083) (leaf 1109271653573446052925511303232)) (.fork (leaf 822053845287203943693542785036) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 62126769446957)) (leaf 4358525)) (.fork (leaf 4522451) (leaf 466194883345))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 11545744547843)) (leaf 57269049)) (.fork (leaf 100615985488007) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4366867)) (leaf 911196409186092209084383756336)) (.fork (leaf 123709622509721) (leaf 54628696190))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 681)) (.fork (leaf 464718308107) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4588003)) (leaf 98)) (.fork (leaf 1252872095844639916863203786938) (leaf 4235779))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 4268551)) (leaf 85218258313243)) (.fork (leaf 53331750035473) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 461630923525)) (leaf 629)) (.fork (leaf 53332689936415) (leaf 451160662759))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 106115288703129)) (leaf 4243739)) (.fork (leaf 4342093) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 1138976170440675999679115264076)) (leaf 4587989)) (.fork (leaf 4276505) (leaf 56498907))) (.fork (.fork (.fork (leaf 4358521) (leaf 4538845)) (leaf 44535523156043)) (.fork (leaf 130) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4325715)) (leaf 4489675)) (.fork (leaf 4588017) (leaf 55417431))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 1247920940039705221737177612408)) (.fork (leaf 124801482793059) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 56154801)) (leaf 57088803)) (.fork (leaf 4210971) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 140203907735783)) (leaf 455590388467)) (.fork (leaf 53959077) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4374841)) (leaf 105015105904687)) (.fork (leaf 443643552467) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 95115071037483)) (leaf 85221614641283)) (.fork (leaf 940910596906454227163330347068) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 121510330671253)) (leaf 45631544647683)) (.fork (leaf 99515801968661) (leaf 55990941))) (.fork (.fork (.fork (leaf 4407727) (leaf 56515293)) (leaf 4506085)) (.fork (leaf 48933703852101) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4505991)) (leaf 802244386511814691661852196868)) (.fork (leaf 56630687948871) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4424177) (leaf 18143888220177)) (.fork (leaf 66528440279095) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4440477)) (leaf 98416693764227)) (.fork (leaf 4571573) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4440525)) (leaf 140204444672231)) (.fork (leaf 96218744217647) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 96211495673871)) (leaf 461765157637)) (.fork (leaf 66526426865689) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 585)) (leaf 96218744414255)) (.fork (leaf 132507057627309) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 14844950634499)) (leaf 1138976170883411369896697167948)) (.fork (leaf 68725718556701) (leaf 4522487))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 119311441666201)) (leaf 831958574674898568059919368264)) (.fork (leaf 4325725) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 65427854876743)) (leaf 4391251)) (.fork (leaf 29138736029701) (leaf 53328528777233))) (.fork (.fork (leaf 44535523156041) (leaf 117110136316053)) (.fork (leaf 4227353) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 1257824460501553204927940493436)) (leaf 45501833335)) (.fork (leaf 113811198697607) (leaf 4243789))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 836910939368709853920291733522)) (leaf 470758843163)) (.fork (leaf 56908557) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 34636696870927)) (leaf 653)) (.fork (leaf 96214716899371) (leaf 4243757))) (.fork (.fork (leaf 49796268086) (leaf 52228882915351)) (.fork (leaf 35736342732817) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 53328528744465)) (leaf 4522491)) (.fork (leaf 140204578660475) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 54352341) (leaf 127005338427527)) (leaf 822053845287149898848545570828)) (.fork (leaf 66527500755017) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1010224360840251973481320742936)) (leaf 91819355463811)) (.fork (leaf 4407711) (leaf 96210421866511))) (.fork (.fork (leaf 56548065) (leaf 460288582399)) (.fork (leaf 132507192058031) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 139103322218709)) (leaf 124808194449539)) (.fork (leaf 4473317) (leaf 53746059))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 643)) (leaf 871577492225609516479488393296)) (.fork (leaf 62127843385361) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 53331750395921)) (leaf 123709622509769)) (.fork (leaf 4571549) (leaf 4522489))) (.fork (.fork (.fork (leaf 4407775) (leaf 980510172086854270676569718796)) (leaf 54335955)) (.fork (leaf 123709622493385) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 119311307448473)) (leaf 639)) (.fork (leaf 55528894341157) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1228113899115955198962762645616)) (leaf 792339655980340863884071403552)) (.fork (leaf 4555201) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4342101)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4374813) (leaf 41743278143))) (.fork (.fork (leaf 70926889525313) (leaf 742796666782183246296282071052)) (.fork (leaf 4407759) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 1143928535577249675704961974350)) (leaf 123710025179351)) (.fork (leaf 461496689413) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4506097) (leaf 4374849)) (leaf 53582199)) (.fork (leaf 583) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4571571)) (leaf 70927023743073)) (.fork (leaf 124805644050563) (leaf 4456929))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 58384767)) (leaf 4522419)) (.fork (leaf 69825364418591) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 42334217674757)) (leaf 4588001)) (.fork (leaf 4243795) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4456857) (leaf 1188490447982663666200514658400)) (leaf 110510650499207)) (.fork (leaf 35738356211759) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 62125695688749)) (leaf 103915996749877)) (.fork (leaf 437334549187) (leaf 4456911))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 26941189365777)) (.fork (leaf 99509627953173) (leaf 51133264076869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526963769429)) (leaf 965653078595662189055595044870)) (.fork (leaf 4358513) (leaf 47245819920))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 99509896421429)) (leaf 139105067180253)) (.fork (leaf 136901614297269) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 457335431929)) (leaf 931005867666333555936184696888)) (.fork (leaf 4325729) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 47832447000599)) (leaf 55827081)) (.fork (leaf 4424161) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 70926084087889)) (leaf 4325661)) (.fork (leaf 1134023806189555049689116655690) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 62129856897071)) (leaf 119311307415701)) (.fork (leaf 37934560485379) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4440501)) (leaf 841863303177095435342177665044)) (.fork (leaf 4588027) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 118208171532423) (leaf 65424633258007)) (.fork (leaf 645) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 55630449)) (leaf 53331750412361)) (.fork (leaf 1242966761957119472988094644342) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 62129454243913)) (leaf 89620063739907)) (.fork (leaf 55073325) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 1109271653573455062323789299776)) (leaf 134705544077493)) (.fork (leaf 53823291506) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 134702591025205) (leaf 48185458718)) (.fork (leaf 68726792233005) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4292891)) (leaf 51944013910)) (.fork (leaf 117111747322053) (leaf 4243813))) (.fork (.fork (.fork (leaf 476933612333) (leaf 1262776220732490710621275799678)) (leaf 851768033450220264447797690392)) (.fork (leaf 635) (leaf 140202699579599)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 443777786579)) (leaf 53332287332425)) (.fork (leaf 18143888236565) (leaf 55810695))) (.fork (.fork (leaf 4489697) (leaf 62128917192783)) (.fork (leaf 54876693) (leaf 688339999733990172990103502854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 50064736314)) (leaf 58384717)) (.fork (leaf 58384665) (leaf 4522493))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 58039191)) (leaf 70926889394241)) (.fork (leaf 4538777) (leaf 4260153)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4424089)) (leaf 454248047345)) (.fork (leaf 1079557465668652625655670014100) (leaf 4424081))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 458677773053)) (leaf 4260225)) (.fork (leaf 68727329169461) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 438945358537)) (leaf 4440573)) (.fork (leaf 4391295) (leaf 4571545))) (.fork (.fork (.fork (leaf 54696447) (leaf 633)) (leaf 69826438291503)) (.fork (leaf 58384761) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 55040553)) (leaf 4596271)) (.fork (leaf 69827109511271) (leaf 4440469))) (.fork (.fork (leaf 112706183635021) (leaf 4276563)) (.fork (leaf 139100905971885) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 57730333745221)) (leaf 4522397)) (.fork (leaf 4227457) (leaf 58384695))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4506057)) (leaf 118211393167559)) (.fork (leaf 112711552868493) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 649)) (leaf 58383297)) (.fork (leaf 113809185431687) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4456849)) (leaf 1183547452611514839356069757022)) (.fork (leaf 72019286728707) (leaf 121509793800333))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 4358445)) (leaf 120407194820635)) (.fork (leaf 464852542219) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 57285435) (leaf 87421711769627)) (leaf 56630151028807)) (.fork (leaf 70926889525345) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 121510330736797)) (leaf 61029942616163)) (.fork (leaf 52212482138) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 53565813) (leaf 53002939)) (.fork (leaf 4506061) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 911196409186092210183895384112)) (leaf 134705812644067)) (.fork (leaf 42334217707533) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4506029) (leaf 53762445)) (leaf 53331750412365)) (.fork (leaf 58399683) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 140204578889967)) (leaf 4473241)) (.fork (leaf 131403384741935) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4243805)) (leaf 476799378221)) (.fork (leaf 69826572574767) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4211019)) (leaf 439079592649)) (.fork (leaf 57662313) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 55450203) (leaf 99517815234611)) (leaf 4301323)) (.fork (leaf 101716973494325) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 125908377215173)) (leaf 55056939)) (.fork (leaf 464449839883) (leaf 53188935))) (.fork (.fork (leaf 35738356211743) (leaf 130307497681093)) (.fork (leaf 4325759) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4489645)) (leaf 56171187)) (.fork (leaf 70927023349823) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 137997098901595)) (leaf 4456945)) (.fork (leaf 4210975) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4563499)) (leaf 55958169)) (.fork (leaf 4489725) (leaf 95119232573485))) (.fork (.fork (leaf 4571585) (leaf 1168690358751333830316596461656)) (.fork (leaf 4571527) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1178586625400023222798062420060)) (leaf 58384685)) (.fork (leaf 44) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4555255)) (leaf 4391281)) (.fork (leaf 1059748007188411278803332268172) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 812149115899509319876720754696)) (leaf 123709890928845)) (.fork (leaf 1228113899115946189564484649072) (leaf 125906229502117))) (.fork (.fork (leaf 120407060602907) (leaf 1010224360840251973481186525208)) (.fork (leaf 4587977) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4374837)) (leaf 70926889607285)) (.fork (leaf 47834058006599) (leaf 43085619283))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 693292363247137775041065943048)) (leaf 136901614280857)) (.fork (leaf 931005867408065628105368862776) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 445120127705)) (leaf 822024830477183337389646970892)) (.fork (leaf 911196409186092210184164016208) (leaf 64327672045637))) (.fork (.fork (.fork (leaf 43756789853) (leaf 33538661785629)) (leaf 5218911)) (.fork (leaf 4243763) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4374835)) (leaf 53332690018385)) (.fork (leaf 1183538385630951721292142985310) (leaf 133))) (.fork (.fork (.fork (leaf 4325757) (leaf 4292941)) (leaf 125909315919971)) (.fork (leaf 4243835) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 72018481422339)) (leaf 30238650343447)) (.fork (leaf 4432411) (leaf 69825364353055))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4325717)) (.fork (leaf 54303183) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 443375084243)) (leaf 4588031)) (.fork (leaf 1010214688548219814063071363096) (leaf 4440517))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 47380054034)) (leaf 123710025162911)) (.fork (leaf 861672762837928402911926845516) (leaf 95115071168557)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 139104664461493)) (leaf 96214716899343)) (.fork (leaf 136905775308983) (leaf 4342033))) (.fork (.fork (.fork (leaf 122) (leaf 4555257)) (leaf 472369652513)) (.fork (leaf 24740152582149) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 454113813233)) (leaf 4260161)) (.fork (leaf 137997233119323) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4309357) (leaf 1105924)) (leaf 41877512257)) (.fork (leaf 665) (leaf 122610110881991)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 53332287234073)) (leaf 452368769771)) (.fork (leaf 110511187435657) (leaf 54319569))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 66526963769417)) (.fork (leaf 68725718556749) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 131403384938543)) (leaf 139103322218701)) (.fork (leaf 53330676293661) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4538837) (leaf 53332555702301)) (leaf 4440493)) (.fork (leaf 70926621089897) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 48933166964805)) (leaf 445254361817)) (.fork (leaf 56187573) (leaf 4276531))) (.fork (.fork (.fork (leaf 4538779) (leaf 56924943)) (leaf 136904835915977)) (.fork (leaf 792339658304644129070137081888) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4325753)) (leaf 136904298930377)) (.fork (leaf 4530727) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1129071441495734758279226654792)) (leaf 4309293)) (.fork (leaf 4342047) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 117110136348821)) (leaf 250)) (.fork (leaf 130303739076653) (leaf 57252663))) (.fork (.fork (leaf 4587973) (leaf 5021748)) (.fork (leaf 4456887) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 53286355050)) (leaf 1143928535060736335292688089166)) (.fork (leaf 44535388905489) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4243787) (leaf 70927023824991)) (leaf 136903762026697)) (.fork (leaf 46734143692805) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 56875785)) (leaf 53942691)) (.fork (leaf 127007083520135) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4538769) (leaf 57731139264581)) (.fork (leaf 66526426767385) (leaf 4456951))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 136903762043093)) (leaf 4309351)) (.fork (leaf 70926889607261) (leaf 4456897))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 53332287348761)) (leaf 1064700371882249584611865968782)) (.fork (leaf 455456154355) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 69823216607263)) (leaf 4227333)) (.fork (leaf 76425118900227) (leaf 132506789404873))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 96217938927759)) (.fork (leaf 46732801122309) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 85222151577731)) (leaf 4227413)) (.fork (leaf 4243837) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4227425) (leaf 4555261)) (leaf 119309428007063)) (.fork (leaf 105015642808479) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 673482905652448238364382052364)) (leaf 4210999)) (.fork (leaf 139103322218653) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 871577492225609516479219892256)) (leaf 812149115899509319876720771140)) (.fork (leaf 1228113899115955198964373258352) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4489713)) (leaf 69827243532351)) (.fork (leaf 457201197817) (leaf 4227345))) (.fork (.fork (.fork (leaf 4489723) (leaf 437468783299)) (leaf 139104127393965)) (.fork (leaf 841863304062539150880236142612) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1247920940039705221737177874552)) (leaf 4571547)) (.fork (leaf 53332555767837) (leaf 24740957921293))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 58384727)) (.fork (leaf 5014110) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 45099130993)) (leaf 4309253)) (.fork (leaf 812149115309177476872504115208) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 42817151055) (leaf 464584073995)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4211023) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 85221748859011)) (leaf 66526426882133)) (.fork (leaf 1143928535577249675705230868558) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 4424185) (leaf 140204577906811)) (leaf 69826975162423)) (.fork (leaf 4309317) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4292989)) (leaf 4407743)) (.fork (leaf 48051224604) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4260113)) (leaf 55433817)) (.fork (leaf 458812007165) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 35736342732825)) (leaf 4555235)) (.fork (leaf 95117218521101) (leaf 56335047))) (.fork (.fork (leaf 67626206978075) (leaf 4227441)) (.fork (leaf 827006209981051255601953816590) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 57072417)) (leaf 53332690001951)) (.fork (leaf 623) (leaf 4473289))) (.fork (.fork (.fork (leaf 4424189) (leaf 69827109511223)) (leaf 473980461859)) (.fork (leaf 53332287348809) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 70927023808609)) (leaf 140200686117039)) (.fork (leaf 35737416622125) (leaf 4571551))) (.fork (.fork (.fork (leaf 4440523) (leaf 138003542139035)) (leaf 70927023808625)) (.fork (leaf 56531679) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 127008827564131)) (leaf 4530727)) (.fork (leaf 575) (leaf 478410187567))) (.fork (.fork (.fork (leaf 42145980485) (leaf 89619258433539)) (leaf 58384669)) (.fork (leaf 4276533) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4243781)) (leaf 4456953)) (.fork (leaf 4325697) (leaf 4334095))) (.fork (.fork (leaf 96210421899303) (leaf 452771472107)) (.fork (leaf 54494462076) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4522453)) (leaf 87420906365063)) (.fork (leaf 444985893593) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4292893) (leaf 58384705)) (leaf 67626341195803)) (.fork (leaf 4424129) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407755)) (leaf 4456927)) (.fork (leaf 4211071) (leaf 4227453))) (.fork (.fork (leaf 55531042021381) (leaf 132507191861423)) (.fork (leaf 4309361) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 822053844696854088489839919116)) (leaf 1158785629363639204299945443412)) (.fork (leaf 95115071037453) (leaf 4587979))) (.fork (.fork (.fork (leaf 4587983) (leaf 7129)) (leaf 122606218076311)) (.fork (leaf 52883652708) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 106115557138605)) (leaf 18144022437905)) (.fork (leaf 4506031) (leaf 4260121))) (.fork (.fork (leaf 4374801) (leaf 4342113)) (.fork (leaf 1015176725534081272640691126410) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 109411541508227)) (leaf 57731273482279)) (.fork (leaf 4473237) (leaf 4424141))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 66524279119897)) (leaf 671)) (.fork (leaf 4473335) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 58219437)) (leaf 4342043)) (.fork (leaf 57105189) (leaf 58384765))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 473711993635)) (leaf 4506063)) (.fork (leaf 51129237069845) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4243741)) (leaf 35737953542169)) (.fork (leaf 4587981) (leaf 54483429))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 4489631)) (leaf 4522465)) (.fork (leaf 55530505150469) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 68727732084829)) (leaf 42336097181701)) (.fork (leaf 4456905) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 18144022437911)) (.fork (leaf 53331750395977) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 62127843434573)) (leaf 70926620958785)) (.fork (leaf 673482905652448238364382035976) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 470893077275) (leaf 125909316690019)) (leaf 4260129)) (.fork (leaf 101716972740661) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 861672762837914890463374573596)) (leaf 85214231765019)) (.fork (leaf 58022805) (leaf 4260217))) (.fork (.fork (leaf 95111044505613) (leaf 68725718491165)) (.fork (leaf 615) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 625)) (leaf 4391289)) (.fork (leaf 1247920940039705221736103870584) (leaf 442032743119))) (.fork (.fork (.fork (leaf 56367819) (leaf 54499815)) (leaf 435857973953)) (.fork (leaf 4555253) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 86322064891931)) (leaf 4391261)) (.fork (leaf 121509793800269) (leaf 62127843418185))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 698225385127853240133640929290)) (.fork (leaf 4497955) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 10 4 (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4522495)) (leaf 35736342749201)) (.fork (leaf 822053845287203943693542834188) (leaf 4358465))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4465183)) (leaf 34637770743823)) (.fork (leaf 70925010214945) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 44535522664463)) (leaf 62128917192777)) (.fork (leaf 45636067449) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4489665)) (leaf 4555191)) (.fork (leaf 54532587) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 58384671)) (leaf 136904835801289)) (.fork (leaf 140203907735727) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4309321)) (leaf 4268551)) (.fork (leaf 48934106505241) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 69825364418639)) (leaf 95115071070253)) (.fork (leaf 1158785629363652716749034520660) (leaf 120406925860891))) (.fork (.fork (leaf 42682916941) (leaf 139103053717709)) (.fork (leaf 4505993) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 66524279136309)) (leaf 58006419)) (.fork (leaf 58203051) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4227393) (leaf 135805726941411)) (leaf 4227357)) (.fork (leaf 935920755438411884356153589818) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 46734412161093)) (leaf 861672762837928402911926845468)) (.fork (leaf 53332690018337) (leaf 51272843340))) (.fork (.fork (leaf 4342109) (leaf 990414902064898750246649135120)) (.fork (leaf 812149115899509316028228730888) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 128107668906181)) (leaf 131407277777123)) (.fork (leaf 50601672770) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 70926889590881)) (leaf 35737416605713)) (.fork (leaf 35737953558581) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 53331750412305)) (leaf 4489727)) (.fork (leaf 69826572574823) (leaf 4473271))) (.fork (.fork (leaf 54663675) (leaf 475322802985)) (.fork (leaf 48934106603603) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29740d04b118af22c425edc3d7057a2bc45ecc2af06e12f5e5e886f897ab08fc157837107d214d441d4bd3887e164c1eb4bd192ee195a578caf102f92bce57980a4979f1f3c5844b0781722c1a582c84316092f362fc829e97971d6c21a4bc98212209a5e3c50f03a12f161b58028978726243344bc186421f2a5dfc4b503152ef645185a0977709243804bb987ba02ca5dbc90d0c152ed6226812697670df401f4bb1928618c25d7c2e90f3d2eb62428156975721bc2b54ba9842e1b325d3c3af01052e964ca867097470cb43e94ba1916216c25cfc2570e292bee25e8afa973b064c57d4b9b91562bea5ccc5a915f52e5e1288afa972b1c3457d4b938c9615825c8c64b0d752e3e57d83c30b912e3657d80990b912aae5558afa9717142c57d4b89804a2bea5c3c98515f52e1618e8afa97071f2457d4b8183122bea5bfc28315f52bf657d873b15f92df657d80eb15f92dee57d84ed15f92de657d81bd15f92dde57d835315f92dd657d801115f92dce57d899115f92dc657d832915f92dbe57d86f30b912db6325807c96d7236c57d4b698baa2bea5b3c28115f52d96325898c96c7192c0204b6187062bf25afc04515f92d764a48afc96b718cc57e4b5985e22bf25abcafd005609ca507ca0f15f92d5657e866b04e52d4e4878afc96a31dec57e4b4f889e2bf25a6c83f15f92d2e2948afc96930dfc57e4b4795f619cc57e4b4595f60cbc57e4b438faa2bf25a0cafd09822bea59fcafd0e2e2bea59ecafb07da2bf259dcafd018a2bea59ccafd123a2bea59bcafd0c262bea59acafd12a62bea599cafd049a09ca598cafd0e0e09ca597cafd04ca2bea596c3fb15f92cae0668afc965324a457e4b278c362bf2592c2d515f92c8e3c68afc9643192c0e34b1f8eea09fa58ec00f16370d042494af595ea145c15e4b178ea62bf45078a0b15fd2c6641d861909922c5429a83e916322bd455f8b0d05c60fe415e83350a2e094c0978163162d2c66157837105792c5e2f48b0e962b2afc2bc8b10962715e45608b118e922c3e50c8376961b2bc44bb8a3f147a08fc0be865715ed2c2e45885b104d12c263068b0783c62c165828b07136225aa583ca5914b611a449585e305da1b4a582c9b312d52c0e157837107d12c062de89d104cd2bfe10d805895f7238457d4afd8bb62bee37483c695f30f5c51d86f895ef0f5c56f86f895eb240c579c88f15e325dc1894aef8cba136a576c4a909b52bae0c084da95d3224c26d4ae78a3a136a572c20509b52b8e26d827503552b8626d87f703552b7e26d834903552b762a385c895b707c42e44ad98d4e172256bc3950b912b5602985c895a725842e44ad1927e1c9a567c47f0e4d2b3646c87269597174c3934ac98e6a1c9a563c4130e4d2b16072872695871a043934ac18e4e03442024abf8e4e24bc2024abd8e4e1e442024abb89b6070406c4ab989b60d6406c4ab789b6005406c4ab589b6265c06c4ab38e4e1cbc1a24ab18e4e10341a24aaf8e4e037c1a24aad8e4e1ffc1a24aab91ee1722554c3730b912a9e2e4803304e52a962e482db04e52a8e2e4879704e52a862e486b304e52a7e2e4806904e52a761a280a30e4d2a6e1a289010e4d2a661a282ad0e4d2a5e0b080d8952b15dc06c4a9387ee0362548c0d908c61fca547c0d903e61fca546c0d912c61fca545c0d90e6e0d12544c0d9082a0d12543c0d901ce0d12542c0d9100e0d12541c66d0b912a0619185c894ff1f342e44a7d868a12e406c4a7b868a063c06c4a79868a229c06c4a77868a169406c4a7581e20d12539c80f068929c627a834494df005c1a24a6d93320d12535c675068929a6198834494cf1f641a24a65868a04d40004a63868a14f40004a61868a1a7c0004a5f868a013c0004a5d868a255c0004a5b868a18f40004a59868a0bec0004a57888e06aa52ac0370355294e49d81aa94a3189c0d54a4f85c206aa526c0710355292e46781aa949309ec0d54a47881606aa522c1ab134e136a521c1ab0d12136a520c33f035528fe0d5826b09b528f60d5893309b528ee0d5879509b528e61de8272946f02441394a358be209ca519c29904e528c63aa8272945f01d42024a2d91aa1012515c731080928a62078404944f03842024a2590021012511c4e3080928860cf8404943f16ec2024a1d880a215c3934a1b880a152c3934a19880a0f143934a17835604c43f94a15835621243f94a13835614dc3f94a118356079c3f94a0f931609ca506c16904e5282e43c8272941315fc1394a0791da09ca502c5ed04e5280e14b8272940309cc03685c893ff173413949fd84e609dc2e449fb84e61cac2e449f984e6137c2e449f784e606bc2e449f584e626942e449f384e61a1c2e449f1832a1fca4f7c8b50fe527b62da87f293d70fc43f949e9818e1fca4f3c9210fe527961c787f293c725643f949e185fa1fca4efc7f30dbe03624eec7f3011e03624edc7f311de03624ecc5ef0fe5275e3f9850501b127563f9898101b1274e3f987c301b127463f984af01b1273e3f98465000127363f9813d0001272e3f988550001272613982e70b91271e0aa8272938b21b413949c38ad209ca4e0c21304e526fe3638272937b0eac13949bb800201fc3f949b986ba00024dbc979000126d60008519068926ce00083a3068926c60008067068926be00088cb0689) (q (ReplayFast.packedGroup 6 0x297c13f4d3594be09fa699c9b112d534c65d382a110e134be5e6826e9a5b2d7414a849c9a572eac2dc4d299742003c42385bf052601225e8c5d706792f5651f8a3d17a931d65d38870960f2c1c1334bcf974a08aa62ecb550216280c0fd4d059a0a31741794b01979a12745128650961329740d08a91151e10e45848bcf160134461c984209623280c5aa87c107261d140fd8cdd99ba0eda560ca6504fe2b040908a3d147e1bf45888b131a221be45e88c7496232c443324d27979a2d0459e897095672edc3fc8ab29a4b2a0456b81a505e6348e62381ba9a43276c0f54cf3927a33ca68fc6e516ee23d268eca17142228d4267848a9a37251c2b74d199a0a1b043b385d11a2f0b3c6834d1582f228d410f4d13920a1ad44ff4d1199be2c4a687c78b12c93436373882495e72bcc15e4d0b88922cf43034b158af2109419a80cb03ea05bc14d80230b3a20f43ba86fd04fe199458a8b11886613242c48619072d2f565ea8cdf17ad2b065328ac1161e09fc19a81210dfa19942198589072e18641fc84c905c630dc5884d098dae0e6257bc52504212c3621f8a11142a28f451f8b0d15ee17fc13880ab16ba06b261dcc3b0b19341e5d8895b14da1502682cb6f0ba201ea681ca3306c603d2680caab17561f925eccb0d17b20af267fcaab175622f257cc05f167e1eda578cae315c208fc5788bd115f133f65d081230e861ec2618c0e9186133ee612880299f3115c1a84cf78fc215ea57fca0f1756280c5a8842f15fd33d62008b79118d33ae5d58b5519d533ce377842099e31dbc2e7811c99df2f2456b825f129933b65e48ad704be2532675c811169e1532614cc29079931a663481d899d321ac3994ce7847e17fa672caab0b71338e16589a1158533860ba88fc989b2eac55587e496330d043f74b1f85c631540fa816f0536008c2ce883d163e1bf458c8c4c99bf2b7c581c3d716060af266ec6d705ad306e60d87ee99b70d8417a4cd982e632ea653cbab1556329c24c4cd797562aac24b825f099a253466acc190011334e21c8bcf0b7933461158ccf9636267a61bc83b0a6a30dc1f44c5b87fa316c19c4ccd8dfa0482665c361016130de5718c3699932da442685f2986f30dc51d86f9057a2f44663c371047e0aba662cb611351330e21f83d10b261ef457c4cc1976607ba65fc2b1000e290265ec817099132ee5558bab0fc932e664b83e90a6a20ea656cab5195932de5dc8346996b174460f4b0f958230ac5874cb3977226a2658c4c3036532be2418732993f2f243168c9e98a3314413f4cad95762adc2db810d079a0b2c30781e5192a21fc0244cab97961bc2654c5890eae0822630cc611075329e5ff85b8994b200c39c84d2994702ac1eb8af10bfd307e5cb8663183d32863648b7e993f165c6074c9d8a420d0405d4c9b9626132264cc43f0df21ef41e84c97894608fc15783710579321e2128c870af132165ea8579084a0cd430c83f909920b8c40b8c850db5325622a8aa7025530962758c2498a7314c00d4af595ea16aa5eec23717b9315662a8262985730ac2f44c938c2e0d040fe4af789462bda648c919131e0af2647c27f0a4a1b12646c3410a413126332845b1891322e5e1866714a6073a644c3cd06c20e72643c2bd10760dc46304c8595c20f5c15e883b0b261a6421f898f123131461cb8c5099071f1c1ec4c5d98ba1b02640c4950ead31fe5db8ab298fb10642c581de98f70d0430b4c79887e2bde1e885930f7a2bda60fcb6f183d31de5d986a498d7234c6354b6594ee2d925eacbd5057931d65ea82bc98e71c3c3b94c71854a19ba637c14d00ee125412384330cc930de61b82bc98db12542194c6b96de2bec3e28c1e98d31d9c3564c678cca3122632c25b1245318e34c86da98c30fa429a4c039806230a62fcb8f106931763b3853298b7050c02e888a98b32eec08a4c57924e259262ac99b18a70a3c615c16318562bd41294c45815a1f1c622882498a316240908433189f199437e4c3d987a1632626c665072e312e2c484329893091c03b4af386e22bcc0554c4791661e02622c589110a10cc0a686651882091c13e80769887130c3214c4192722bf43124c3f8e421e4a61ec05d1006050c39c84d307f930ee1fe814300b930e61b08164986f2b841eb8b0390762bc4581853495672a2c5598ab9036130d607d88ba98672c6c0fe4c31918630be37580d30aa225ba616c749099130ae097883a98530d8419b4c1f80f6256c60f86c0984f2f242104c258b8224c40ff864f07962f72611c14d00ee22141ec88250f8d30865de873f11c616ca60fc767059d30765f4867a98370d044234c1988ae04b260bca81034930561188c13900606d439c87ea9823290c1d24c0f902627e41454c0d937a2e841868c0b82e2279c1174c098dd6200c4b780e90aa2230c0694c0794b211a2602c52d0e0a099a601c0e9100530065dc827d109a2da40a44bff869a050442c4bfd979216dc4a64bf797562fda5fdca8115ba106c3bf4bf98ece24525fbc1730fc92fd60e28815123e1ab424c4bf386c20f325f8c8b306992fbe48a876713452fb626184e897d70b3c5f4c76703b12f9e3568859123e22cc40a834d038a2ddc2dc4be58c2e0d040074be386a2115c0044be18682267a5efc9130a592c2658384bb087229740d04bdd97ba20ac0c88b0897bb) (ReplayFast.packedGroup 6 0x1afc03b8d3b1a893bce35f89830159320e03b8c831a6d2bd641d877315ea14d2631cc63107532be01d84250cf134e669c8cae93ff1b5c2ad89fe96431b5c2138b209de31b5c16c4eef8dae1e22776c6d7074d3bae36b83b69dd31b5c0234ee78dae257a5a1c55306ae2d0a772c55301fa2c82771c55304013b862a989509dbf154c2e14edd8aa6190276dc55300f13b662a982449acb05040808d6495cb05043cc8ae4958705042738ac2994305046504aa9828211045544ed7828226aa76ac14112e53b4e0a0859e9da3115c0dc8ac29d9f115c0898aa8936b115c47289b49d9b115c3ee4ecb88ae00e2764c45705ed3b1e22b83de9d8b115c1f14ec3868217844da4ec186820c3a75fc34104513af61a087d69d770d043964eb9819e22946f14eb7819e202c5a149d9819e1eb44ec4d21819e0b346904eb5819e0a445904eb3819e24b2758c0cf03ed290647c87fb14813abe47c84f116853ab647c886313fd304647c847918213aae47c821c9d5323e40a24ea791f2187a5bfc4e1042a2dfa6eec4e10d2e3772549c4e1098e2a4a752c4e1076626d2751c4e111413a861b0801f1ac93a7e1b0855915c93a761b082f51bb93a6e1b0871d15253a661b0874113693a5e1b084a09d2b0d840c64e9386c2036a748c361116d3a3e1b086609d1b0d842334d758c0a0adc6ba4d798c0a0ccc6bc4e8b8c0a08944ec4e898c0a0c9a743c60510a53a1630287229d0718142434e818c0a140273fc55f0696290273ec55f00262d0a73dc55f0b0a276273cc55f040e304273bc55f109e348273ac55f10322c82739c55f132539c62af87289cdf157c1364e6d8abe18d2735c55f027539a62af88d69ccf1c7c1f08452980f1c7c4898b049a3724ac30e8d1b180d39963b3886115c9398e3b3800d158539863b388dd16fd397e3b3851b155139763b382611525396e3b387a09cb31d9c2044e578ece065a72ac7670c55394e1218d749ca30f4c6ba4e4f935a35d2726c79b1821392e4338c109c93052c6084e478d6e3042722c68f1821390e06e8a409c8313646da4e3f88e627fa71ec35b1af138ee42f8d789c7304dc6904e3788ba348271ac7851a4138ce29f8d209c63155c6904e2f90fa2762716c48f13b138ae3a58b209c5313ec5904e2780ca2c82712c4ff1ac9388e2158d649c43207c6b24e1f828e2b9270ec2dd15c9386e23a8ae49c3320145614e1790662aa270ac3891bb9384e4a78ddc9c23066c5494e0f91722a4a706c0871369382e3e380ac97bb25bc5ee4cd99742185c1f7800f09a134a65e48d289a9f2d746a74cd1974a2bf45bc8cd119b132d65d88a1b15b632d2678cba519e134b65e68d2c98172e846054d039792340a662cbc312d933265d28cc897732ee46624e0997761d92703cbb9000538165e4894c9c072f2434a4e01979218da6ffcbc9070d37f65e1805a9bf72f0c1844df9976a0a9a6fbcbb5087537d65da87609be72ed44164df1974a242a6f7cbbd04b137b65e284309bd72e842684de9974223026f3cba10b7d37965d087e89bc72d1405a4de1977a15f26efcbbd02cd37764ee87a69bb72e843d84ba7974e149a6eccba50edd375e5e6849c9bab2ee423b4dd3971a07126e8cbb90291373e5dc82de9b9b2f0c3264dcb97861ed26e4cba50781371e5d280949b8b2f0c24c4dc3978625b26e0cbb1072136fe5d881ec9b7b2ec40284dbb974a17ca6dccbb10a8126d64da841c9b6f2f344b84db5943a1af26d9ca9d018136c65e685c49b5f2f3406a4dad977a16ca6d5cbc3130d36a65d2811c9b4f2e9415c4da59786073a6d1cbc30a1936865e183689b3f2ee40d64d9d979a0c2a6cdcbcd0ca136665d880929b2f2ec41df4d95976223ca6c9cbb1044d36465a387d09b1f2ed41f34d8d979203d26c5cbc909f136265e186669b0f2f0c0134d85974208ba6c1cbb10b0d36065d886e29aff2f243a24d7d94361f9a6bdcba1110d35e64ee87da9aef2e840b84d75948a1db26b9cbb5017d35c65da88a89adf2ed43854d6d96de01ea6b5cbb10d4135a65e480489acf2e840d24d65948a25f26a6cb551a99358e55a8bbf10e5336e4ee8481170e0f240b98cd90f4e336c19b4d2b955634aa62ecbab18b934865078d20961b2ee45864cbb970e32ea672cbab19c9327e17f8c9e962f2eac58b4c419772310267acbcd19e935865d28d1e96db2a145b64b2196622c82608cb5718212be65e68af89a172e946854d5f97721fd45a084dc981f2f246074c0d941a30325fbcaab17ed35765c38cd89ab72ee45088a1506762cb426e4d5995562e1c6954d5797920bca6aac14d110a20926a9c4570b1d35465d285bf001e0d441a084570926153c47a8a950f69353e5dc88bf085226a26a6cbab00b208cc2a64d4b974e1de2589ca81161534d661886c50a4a34d25f0cbe10fdd2c3e58783350c320fe426482e3186e2c4a6a4c99f1a8f0d0437f4d4586ce091a675c829140633aa6a1c47d104a1aa43734d41976a0432682c7c517922b6c50d8b9b1a09301e2f18c07136225aa670c7210f260e7c6704d3f804634ee14d8af182de321e0fa8c5598aa032c19a8c87055e2bc42128d3b0af1309661288029a7b0cd41fc4c31900630c45844b1f8c8a025c67dc5090966182469bcd37075233ea58ac1531a7334e458a8bd5163d34ee5ea82e29a7330dc58a4d3786f6))) (q (q (ReplayFast.packedGroup 6 0x2dac0778bf49c3b106c70e502582e63c5a7fec45104be3ff2811ccb11ba62ddc69550219e36407e44a8dda94ab294c52a8e3aa03b281480dc1231bb540666588d2aa02f030c5198e4497df2fbc6b35015895a0d8c7f05013827e3a9c2fb8dab1b1217643088cbea023280c5a78f20a01f19ec78c500d95ae3e92805cb2b0e2638c2804c4591965401e654843d18cd40165918fe8a007097c6ff4d499a922e9a800cb251fff27147e94c9d993a31027fecc19022238827fdc4ad06c620847b04ff98d4636327fbca35184d3fce2d78ff29feb0fac5b08e449fe72c8c4e38e309fe328e47224fe7926e2b8c5708fe31fcd3fbe5718ae1198e3fac5ed4c0598e227446024fed9946339c7f5ca3b17ad3fa64e3891b1c613f9e7f38a031e3d3f9e7f189371406042c7908bd7167e2cf45e980c31c6227f47224fe5940620a478f4fe38a060c647f0cbd717a53f7e51a86a3184d2fae5f58dbe9fbb128c281831918f13f6e0058f849fb33be46528c3a9faf28147eac1231af53f4e2678e26986b3d144d18de4957f2afc61a4fd1943230b27e7cdf11f9b3b643c74fcb95b601cc7804fc989e637f266fccdf0af12f565ea85789f8f282c7da8c5a9f8b1ac45028e3f0ed235da7e1cc8f18053f062fd8de49f7f125c78c4fbd8af2318464b87f115a62bd47baca071ee93eee4ea89d718e22c1a7dccb45170e2e0c7da8b1514063ede1b68f1c9f6b34e46524fb395223a7a7d8cae11c1d3ebe6d78c1b1aad3eb652e8d3d19a6301c54688e7160d3eae30c8a19185630b461b85789f530b0c5eb4fa78b6e35a27d2c5b71c093e8e6388b06984713cc13e8dbf18821dc463f4c6f9a7a334c5468b06990f321c0db867f18dd34de69b800b099e308a7d0cccb1a953db677c8f6c9efb2d847be4f9f882e36827cec78303d23e6e6aa8c829f3317646d04f97969e36a27caca831e89301677c8c049f27312c7058ef31f223e146aa4f919896382c779800b1aa93e2e77c8f8a9f1f334c69e89d1160d3e2e5828f8b180d3e364d9896a9f1727446384b1f9a1e2c7c6868e0b1a693d0e41c8f429f1325743168d7e9f0f16bc6084f85938a2cb47134b0f8c322c3c5ea8c9a9f073a841ce8dca9f0302746f44cc38946330a7bfca1915ed3df67038bb907fe2eda7bdcc03185d30d66318c349ef324dc2518eb317a6339c0108b591c9930d650c8c349eef3aac1c24f559eaa32427bac95d19e53dce52e8ef913ae27547b64f7195f601cc2798dd09edf28445098da50d22368a7b6cc07160a2a346384f6b93ae3dac4ea8a8d160e297469e4f6b94ba334a7b4ca5f191d3d9e5b38dba9ecb297c52e8e629ebf3d7c5ed4c3d8ace30f27b1ca3f147a3d866738ca31ebf2b7c5eb4f579eae31c268dca5b1a353bde77b8b0495832b042b38ca49ebb357c6364f5b886e12046f28b1d179d3d660af89fd10ed3d5e77c8a8d18093aa62f58a111426368c2fb829d1d523b9c57c8a2d1b053d5651f8a3d094631e26a8cbc31aa12fd64ed8b8d17e92f9e5d58aab17cd346656d8a1b1a31329e5e18ca6983f2ec450d8c1e98d7286c5698c6a9ea72d545d5836d0a9933ce5e48a3519e5335e5e48cd697fb2b545fe4f51966a154c34d863898bf290c0a0890718bd36460a0836f1b213d3e59a80cf109618e27a6cb3511f214e431c4db389c222b46d94dd393b613841468dd29afb2cd4302804b0c712cce599855f0cfa35f27a5cb350abe0e2c31c4f4994861d9c2218c5e9e8f1d9c3888db29e8b276c3b388151ba53d0e59981a91af93d06521811718bd3cfe52182b318bd3cf652180a718bd3cee521860318bd3ce62d68db29e6f276c3a38dd29e6b276c07c8dd29e67276c2118dd29a3f2e9436884811a3d34b65a98d2c9a3b1bbc4e28d1c9e632f2c11e4f2f979605ea557cbaf155e061a796cbc1156e02da795cbad01c53ca65d684e498ef285c63b4cc1942e3302793ca11177e12fa792ca11177e22ba791ca11177e0caa4e5cba313961ff2790cb551756016278fcb5517560e6a78ecb55175607ea78dcb551756153278ccbab1556133278bcbab155622f278acba903f13c4e5d58aab03393c465e08ab70b453c3e5e08ab70495305e5d08c169e1b2efc55a82189e172efc55a815897672ad45df86ce95632ac45d98abb0e313c265588bb3157609725dbcbb7139e24d25b2c9c908ae14445b24b6d965e0d041078b6c955b2cbc3b386c316d92e465d68aad17212e4e5d68aad17253c1e50086d702d61b82782ca0111f212443704f03940222043704d6d943605044348d6c9e03286c22b85651ad93bfe50d8341041a35b277eca1b0ece1b046b64efb943605446b64b15900606d458a85d70d092f464018b1517a130fe19c8c3f073e126a5eec33917ba034c2a84c71834231c42de4cd399a60682670cce103413be60d082a5064934f60d0843909752c16133871f0e0a2c12663ccc7057930ae1bb82e3185634f257bc377007630ac33c4c2d985a0dda61acc3506ed314e171803b18a60fe2666c2e3084a34f262bcc5705c52c7e58f82d305c532060a68209190e320267dccfb045a0532636c14d190e31b2578caf10bea082269dc27f0d7e34ec1b38ccc9a7f09fc03b8d3f113a0482612c27f0e662bdc6124c4f84fe313c0904ef7805e16f2673cce70155315662a854908f93bd6354847c9a8b) (ReplayFast.packedGroup 6 0x3d6a8afcc01163a44ea8aec089123638e26a8cba10f063542604cc091a79456e5928e26a2b334f484c85e5180d455e51c8a4907714276501909ca2ab13f46595153823e08d46fa503fa1ba05b40ad903f16f23322891cfed16a23c846a69122a2a3304c6174ff9946a281c7fc514f96ea397a70cc615196a358470c8a730b3636f28a6cf7118d2370a889cabb156e444a8a5cb931df9452651c8eaca28f390c3088e4c9d4b25043b88ea4a25f2c944e2912ea28b2bf47a25143946a16446c651419d4e38b289fc4cb1b4d44f63ae8d66a2771d746f350498eba41248265139823e37d2600c15b0f06358281fca8316ce238c81f8c00a26f27140058b2d1ce9423e502810f211d44d63c190f8a267107c80d5131940a20a420f8f1aa25f133c5904dd59ba237542c08c7ea25b323c85951298d62271c894512b8d622ca44e385e5140a389c894ce310fbe3612893c9c10476302a892ca391c7d44865c1912093df376c4f78f1a94df29bc5e7512380423f82890c62f179d2ace4d18be90d063a4c6ea8ab31ba1447e66187f1202a127c88f508d940a362c60789fd2119447e4ae8c0ea23b14cc6ab504f96ce413a88dc21b05123e8a88cc41f076a3e8a88bcbad1c4d44563a186d51cf5444e2db8d40a2232b5c1fa8d68a21f08d45848c2f15762adc609910f209a29b40048d531be942465029090a21f2c246178c13182a413485d899f16e2351c85f510d8e86442e36a8fa2a213311c70a51078e9e356a882cb53220736a44688df0a2032e1c6098c15209a3d4e4cf8b1b1a8e37245b890bea12b0db484a8f52a1ff2da46aa50fd86ca389a87dcbbd1a1a0e5c18b84fd1dea35544a08b691b8d43e6541873f208d43de2408d5d199e3582823cb67208e3cd287acc4f0acd43ce56d80730d2543c65408c450d0637a2877c5d11b7d315e8708d0b18262e8c1558ba69b6b2c845d68c94a1af18641cb8c4b189e159c86b8e0b1a1a36d462b8f6b194a316a876ca0320431ac449b90209b4b1ee46c28da521d73ac404d4f579eae2f7a6b7c09f1add31160ee852b1d3939665de8be91cb2382c68683971dea31fc3df8d5509e631126dacb09194a316a874ced91f2d3d2e50289bd024613dc6ed501b940a26f480d50a391d6428a4e5c9af11ce2d3c59189d11f2e37c4468874f11d6272c7a586b8a1931ac41018e271b0a0d946d450a39646280c4738b4f13862cc4507836d213a3f3c16b846b0f1e2c847398e772146432476c8f23056a075c6d48a4b1136208c87486d708f636d2874c5dd1cf93d2e4e18b3113a6283c7398e771e46292c7a58e7c9c3b25d470e50e797ca36fa611c38d184543966d48df111a2272a871c8371ba21fe46ea50e19696132c6f850df8676365a86eca8316d6238c7a250db9022132c7e74fcd969e33ac7e68cf09f9f2d3c7e78f1aa1b33f347cb50d7991e42b2869d0d31bc943565408b0b21a733e45c380091a0143465e9802119cd41268248008a19f2b6c2e88d6c9db729cc6de50b1991e29748588c069e07288452682c70ca63cac76d8f02a19b29a46e450cb937e28146ed8d850ed21ee4864cb291662283c7398e772146344c863ca4d1e4542be4e88c8f215d431654183b115ba430e5548f36a1832eb464a49b5823e08d44da50bf8c5e352a85ecb2d214542ee5c382310c5e340485ccccf179d3d1e59a8f4697eb2a0c39f8bf4a16f047c11a8e989ef73dec84c50b598124262859cbdf21633dec69e50af9812334a856cc0317b942ae59690a98676389a853c6d5058e3682852cc7f1ba9428e19d8e74a1432b5c6ab50918eee424284fc185193142765a48f529a970c446a5509b992e09c46598b5d15e5387615d8e98a06b17ec5408de917da11b481a8e1d1b8942665838a5d1a79425e78d90958d223c727c6c6d11a3e2c746f24d1b9f1a346a849cc091ed542461548d769f0b002c7c24bf597861e0c5b38bf4a11f1ddc6bb508d895635da845ca3907d60ee2844c2c71c61421e2368dfaa10b128c6818c0f17a612b456f8c98a1071bd47205081970e35746678cc8a0ff3b8c6eb507d87aa226483a8eab1b1941ee3088b5912fe39e26bcc8fb1af141365c0904ca0f3271471f4f2d9b8a3cb46fd5077811a36a283ac4ad06c632fa839c4ad07263632838cb9d1e9140f681e8d58a0df284450b821ea0db2d8473c506b9676042c08c8d13149a32fa834cab5156e37ea6b7c7770d4635ba833cd21013541964e38a031e423c7c59f8b3d021634847198cbf1c9b28e472650618d56259c75390611ced2c4e5898d239a46355a831cea71c69418659e8f209f0f16bc4e38b3f167a3e1c71a505f969e3c6a82ec713165639da796c42d1e59416e14286a3015e35ba63cc4a3039a1f0463c50598946282c7908d4d039a31e282bc78f1db2369a82ac2951f2d414e51c8f789ebf331c18c85031ebd41465b382c917e9413e39f8a8317e941361188d00a0973c5c3a68e04a00f312c8038e0aa09333e46f2504796363d9a822cad520872e547a450419d3a0cda81fcdd3088940f65f88f36a073184451c897f207140ee1428d8ea0732d647225037946a16bc815cb59205540d62fd84511bd2372c5f6846ca067382c0f48d54a06300d45ce8f3ca017271c805502f91f60eb4727502d96ba28d41f5902b8cbe3912814caeb1b952f9e5f38dc4a04f)) (q (ReplayFast.packedGroup 6 0x15e469a8e0b161230bc55d8ab5151e25ac81b896b1502342c69a8abb156a3d0c5d6834f17de321a81bcc2d0c5a2b6c81b824f17da299a81bc77f0a62174451a90371a161fc45848c9f0dde34fc2b38ca518b540de5eb8bd30cbe40dc5ac902d1c8a31b40e18c4f18ce303c6c58567200228ac31f8a0b1fb236dc6409187160a2d145a6910ea247448c51a8d3b0ace329462d51ab8b2e0e4c6bf4ef79a161fc45718ae10b2240e464f8fe0a24718b468587f115c62b844ae8a0719c235fc8d1cbd30b2e2f5a5f7c56d0eba2fbc64a4a679bd2299c5854c1d98b62c228d2d0011f15466650c8d0f233230dc86b8c911fde342c49b8a650af230c45718ae115222a3c6168afb234a32bc60e91a318e62b4c89190d7186e15e46168c1d1ded448e8918fed096246ac889911b0ace33a46528fe3234e30ec7c58b8b1f5d446e6278d3f087a2bc2891cd0f1922342c1a18ae315c22f348918d3f1a760dd42f5903917a62f5c161889715f1448e61b8a6518622a44547856719d2448c6528c3b223546a65e88c3714ca2a445478c3f23523e2a889cfa7013a07945f99112a34734d48d18591093e3512560c6d11bcd307655c8ab500e62b6c64e919a9f533ea45e951ab9a1e30dc86b8fef192246642bc91a5195e468c6398c2d15f6342c2018a6518622b8c5708ab9156a2a4454791ab1fc63bdc6748fb51a7e34ec61d896b2002133c4e28f8b22ae2da45e98dcf17ae046c44b8ed7233a3fb28d5d199235646a460e51ab9a1e30dc86b8fef192246642bc91a5195e468c6398c2d15f62c2455c8ab5235646945b490d7186e15e46578bd11a1624dc61b8a6516122a445478c5b187e3ed47c5911b202146ae6e7811b1dae25ac8d58ac1233a46b45e88c3714ca2a445479123187e446a8d6cfb518b53bde8cc8c1d2353342c5848c5b194a159c8d4896a983b2f445488a8f21ae30dc2bc8c2d15f630745328c3f1f153f9e78c874d1bfd307655c8ab5170e2da46958c1d1b9d46762588b8b1b5d2b065608d0b126e30dc5328a91151e3e2c61d8fb5233a3f9c7f28ef6a33b2b045488a8f043646728d5cd0b126e30c48d38ce9235334fc8008d3aa34f0574808519d85123bda8d1cae315c240548d151a5956e2ad48d290d7186e15e4616919d175a2bec67c896b0eba342c55c8ab7156a370c6f486ad13922fa47138b2f1b9d46962a78dc2a347281c4ae8d0b0fe234d46078d8d127a28d46a251a194662f4a891cd0b126e2b8c5709122a33f1b4489d519d95722adc55a8c4117d21ab46e151239406448a8cdcabb156a2a043bf5199a1ae30dc2bc8ab9156e2ad48cc8a19185a234c6208be90d5a33128cccd0b0ada435c61b8579195e30544698a191859465e780883698af2f7c61b8a6515222a3c6024d0b9a1e2b8c5708cc319213d0e5188b5b1e85305668783430fe22ec461b8a651a6a382c5718ae115722ad46208beb106e047c15d877118ca3b446838c6b178a198c7f78c911fda31cc41090931952315432d80bd15f1424e2fe8f698c7e303a7fcc82f1ff12fae55c8ab517d6310258fcb891a55343656a8e0499c3281c32f8f88997b2e5c34e8fcb18ff1a346d74ebb9d76323463f8c4098c72f7c8c38c2f1a792afe6668c610af142be8578c8f1ef5343e6878abf21ae318c65e4ac18ebe30ec5608bd119c1343e6878d0d1c162c7c7b49092a1c326cc4b54c9b98c229965328c9b21ad465656d8a8317f21a4a8c9cc4b2326313c2b38cd3194a316a65cca4d1e0942b67458646a32725ac8c98c4b189e42b468d84f71e96015476c89bd12ce312c6278567194a1ac465c84a313a246542bc8a8f199a2c948708e75175a15e46258c4f0ace435c65e916d17ba323c6098c151c16319c5c083111a1a42f433f8d55185a2dac4718afb18c632446858bbd1ba211146588c4c9a1733c46858b530fc6339c77a887b18ae37445f483daa32b316c84c50ad99d242b28c9cc4b2326313c2b391949b733c8c8c5cf2b1dda0d528caccd3194a316a8c7cefd09ad464e4b58c4b189e464c68d8c4b189e159c65289d121ae463c70591951a1a26f45928f4b12ce39d45d686b1197215e402a8ed91cd2128c27b89d1176232f45478ccd14323cac6168c631922462c6788d0b16a61f8c6738ef50cc62e5c3b8863b219e03246dc519598b642628c9cce92159464677f80baa31f323c856518d96de2b6c76751879806313c67450f5a1ea461a8c5ca83177a03fc657873f17cd46266748c02a30f31c46528c3aa30b2da4730508797da421a8c1c9c716523f4a5bdcb7b179d3fd651c8ff4a13f128c8688ce715be427a8c0cce716ba2f4c86883eb1c9945fe5b08e4c9c271144709517d9cea0c046ca517b950237a28bcca8116153ede5a48fb69a2b270468a4d798bb235e2894ca09138a2ca41da9128a2ef106c6fd517597fe37ea4f7ca09083e27ba894d1291c4d37ae5408deaa2e7097c6b487c50df6398a84acb49212930a642087e1046a125c78b8c291be545c621b825f1bce1a0c4d181bb1c3a311c7b28ad30f8a380a8b7cb1b1c2545b66018bdc981330246034d49a09a2e046a44c1f8c2a307a8b5cb1b22413df61f58f7ca2d329fc3688c34986735846198dc2a1732bf45e74cbb82e632ec5c390b8a2cf2e6c77e5165911a458e2448d84a2c33a243235063a0c63c6a5becb7516fa) (ReplayFast.packedGroup 6 0x15e48258caf221e2c02886cae315c2225c4bf8fe0995b40b462b8d1b177a435c6858203186e29942bc8a91151e442c65790ab1f162c947d18da8a15726f46278d0b0f0607a469f90ab18d93e8e68586b1186e29945488a8f0bca3d2c7d1510b986e34ec62b902d1a36313c7f78a6515222a3c8858d3f195a443450289bd1a161ac46c24cad9a1e194c47f8c7315e208d45da8ad719592fbe36a9088a21728144de8d0b0d6230dc5328a91151e1ee467e910b1b09412e6278d0b2096342c61b8a6515222a3c8008f851f1607a4636504b9a7e0e347ed8c6c9f53342c1a18ae315c23ea2868cc5b161140b6584902d18b53ea65808af916b23ea28c2cafb230940b6687902d186e435c6488fef0af22b8c5708ca50ace4344639904b1a7628d45f7893d1a7e466c7f6845b0a7640da5f7cd0f186e435c7f790d118e632942b3904b1a7628d45038c4f1922342c3f8857915c62b8455d8ab7156a2fbc80a8caf1912343c86b8c370af23fbc8688c7315c22b8c6489015195e412c65285671a76313c55b8ab50dde20bc6fd8d3f15e2153c04e8cf90ada379a644cc27178e1a8c578809d1bf632246a05037a06e32ba8cdcd0f1fde18b46394bef9a1e3fbc6398d3b146a281c68587f112ba35fa825cd0f21ae3fbc8688c731a161fc4540904b17de343c61b8ca50ace466c69f90d70af228646168adb15023fbc8688c73189e2aec55b8ab50dde1d8c2988af1049e183c04e8bed17e6359c5368df497df2fbc6878c37192215e45718ae1202a421c6574bef92ba303a8d1c5971def0b0c57c4f438fe228cc670519b9a1e412c86b8c370af228646168adb1fde43446398ca50ace313c625902d177a3244685834315c62b842e8919b01763d0c7f68ef7195e12348d18c549e87117c5cb8efea097343c86b8c370af228646168adb1fde43446398ca50ace32445718ae1178a18b449e8fed1a7e2e5c2e8904aa34702f457c865f23453bde6878a811fde43446398ca50ace342c55d8ab512d63bdc7a1867f069e2fbc69f4ef79a1e2b845718c3721ae324480a8c4f1a161fc42bc8abb156e2ad46168ef70c5a2b6c2989093223e183c5788d3f17e6454a868cca50ace2aec55a90d1194a159c6278c4b072e277c89290691f55449668790d7186e15e48928caf194a159c6278c4b072e32444ef8ae315c234a486b8c370af244946578ca50ace313c625839713be444c5698faaa227435c61b8c4f18960e5c7f1875d12d640b42bc91131aae2bc416288470a262fb48d48c2d172e3bfc5d691990ada379a8cccbbd1a16035c69f85631b2534a67f68fab1a1e2b8c6488ae11a1640e45e98bd7189e09c44b5900918da443c8168bbd06862b4c57d82c315f22f141ba8d3f11a615b477f8d28a1a334ec5408ad70a62093c5f68a66a0d3435c61b8ca50ace313c62583970af2449465790691fc62b5c4b58d0b172e412c0398f8518d9412e8c8919aa0d3343c56b896b18960e5c8168bbd1922342c1a1827115c62b847f69009221e40e46368bd317ae41a457d807323360b0c05d8af9178a3bfa834c9df1f5546a64e28d0b080628dc1a783b908b231b429d813323513f8e4ef8fe2a24b343c4b58ca50ace313c8168c911a1644945408a6719f2153c83451259a76449434e8f8518d944964b589c516622adc55a91251f6a421c6fd8aa70a9e11b460c8cb1209544965718ae11fda2d44892818517ae4342892ca0316aa342c49b8ae315c2317478e8bd7023244945e94fe389623eaa843cab7156a421c533502d95762ad48168fe3233232942b38d3b15022b5c298824f17da299a8cccc5b1611452e72a914a986315b43ae8dbd17ca359a7f1cfe3186e435c2bc8a19185a30c48168ad3156e2ad46fe854f19f23b1460c919f1aae2b248cd91a89fc7435c61b8579143230b47f191991a6a282c6364d35a05a34d460e8c37189e159c6528c3b12d62e5c81684b115a6342c5328a91151e40047c58b8b1f5d3076633856d18393f8e6878c372332342c13890d70af232bc5718ae119223fb44b5900918da313c2b38ca518b62c22804cb2d00164022887cd0b15c62b8444b90391fc13f668008c66941725ac7c28d0aa0132d7440e9008983b2b4c2588d57058a2fb489d502da05a466460e8c6d1a163e144b5502d986e435c8168a190af230b456d8a8115762ad4298824f17da299a60ecc4f0ace329460e4a2b8ada32d2891c2bb1b7940b650c902ca06f343c5708ae3192240545038d0b0fe2313c69d8c6d0b223fd48398fe0a05b343c61b90d71fde31cc5038c911a161fc42bc8ae315c225748168b09206e343c8918fef18e624f46188d3ea06f159c6528c5aa05b32bc80a91431a76159c6528c5b161130c655b8ab51b86153c67c856d2275448e6878c3721ae3fbc639895d140e448c6488d0b0fe215e46188ae315c240b4687912321ae30dc2bc8c2d172e3fbc639895d143a281c68587f115c62adc55a90371a1e3fbc6398b09146a34ec2b38ca518b540de6bf885d195e37f42a781fd19f231947608b19233e46a42b6866319ea36f46d78771206d40b66079015195e40b46138a35146634ec5e98ce90f822f5a816cab7156a2c7c5ffcbff1b9940de5c28caaa247343c7f78c7319222c245718ae11fda448c6878a8115c62b8461b90d719223fb47f78c732332342c1a187f114ca)))) (q (q (ReplayFast.packedGroup 6 0x28244e09164a12b280c84a515d938e2c8c8ae4db3966a36ca79ccb351e7127364e68f509afb27346be4a8995123d1a784ca7d1e112ac653e8ab0976f28545db4af595ea15e2630cc610af13bd677a8cfa9b6b26f46da4d5185d63542810ca03204140c62369030a1a312c486850c5971e4312813cbc3204d30d653f8c349d530dd4754518596de46128cecb97233945a65b39168a17f2e0c85f4f8d886e3e3286dc1d321b5416e2fe905aa0e7281c8394f89940e3e2267eca0519f931ae5d88c6aa34718b48d14fe3941a3f8a584c571161142265959088a1ab0bac86a508f9382423a7c3ca391f0d405e1b190169f6f280c7db517f87d645fa8adc9bd22b541764e3905c9f1f29747c74ab994be185455c8ad304be380429988471cc62c6455a4ab994be2e2c30a8ab91c0643446714ab58a2a33d2701c1e5034e380c574cae919e92ae649285151c06306c67a51a58daa38c2602cc0517bd3e565b383b11f292c0e6858b030af132b68869099194a316a886c9d1194a316c6694ce194663382570ccab1a5d435e52f90d695c7267c58c8dae93bf2d440c28c5ca06320348188dc4993b14ac17c8dca951f0a746d15023a0463cf27e0ca811f812a460b98a810bf6434a532cb511e3930fe1648dca98e73c4c6678dc89f7b11646d14c3782f2362a589cad7162540a64238c191632153c8148cf49f5f2e5456a8fae957f30dc55f5035986e40d2666cc37199a3ef47d54c53986e18646298bd5195d30ae61b8c2a9a1f31cc6874f559eaa343a549cc371525383e61b8e0e9d3730dc74d4bd197a230fa572cc3715c9386e61b8e1a9c3f30dc70f4e9f986e3a7a732cc371cc9384661b8e109cbb30dc72e4d0b986e3332648cc911a1d3f4e4e28fd2986f297c61b4b09937a2d3c876502d8ba23bf27e5cafb1f95315e2b183751b3140ee057903a9fc726f41868d849fdf2b5c6ab4c3797a2343c61b8fef1fc631cc61f8c5712d640b468d89bd1612316c65285671a161ac45328a91151e32745e88b0918b632942b38c4f18960e5c61f8c5712d640b468d89bd1a16277c7d58ae3175a234c7138b2d18d92b8e5e88d0f15c62b8486b8c91221a3fb45848c5b194a159c6278c4b072e277c6568c3f205a315c68d8fab0cc625ac4de91a51a162ae455a8d07059e03245f490cf188227bc69d4c9d9a7e32746068e2718e22ca458349ef9f0a31b27f1cbd11a1e2b8c5708c91221a3fb45848c5b194a159c6278c4b072e30fc62b902d1a3632b44ef8fe313de28247da8b8921a23eaa4f7cbd1221a30fc62b8c371612316c6528567189e40b468d8cad21ae15e44f78bd11a1e435c5718ae1186e32448868fed1612316c6528567189e312c1cb8fe3187e315c4b5902d1a3626f46568d0b0d6229945488a8f234a44647d18d0b0dda08e45f48c7b2156445c6834fa39f462aec55b811f046a37d27d1caf1021e227c69d8ddb1f46448c7c549ef9a7e327488c89ef0f7232ba88ccd0f15c62b8461b8c911fda312c1cb8fe312d626f468586b114ca2a4454791a51b0a44647da8b891b5e2f84695502b946640aa886cbd121ae30dc2bc8a19185a2c2462d8ca50ace443469f8fa9195e329c61f8c5712d640b468d89bd189e32b4685820314ca2a445478e27175a30544b589bd1a161ac461b8a6515222a3c5f78b07140a412a60acc6d182a056c7c5907796a621d483b4ca797a230fc4b58c371612316c6528567189e32b46858a6515222a3c5928b2d1f1631b40ad88d318293ea65e88c371612316c6528567221a34fc86b8579143230b46278c3f195a3ea4653896b186e299455b8ab515222a3c5928b2d1f1631b40ad88d317d629cc6194ca797a230fc62b896b205a346c4de8d0b1c4e2eb44b58b0918b632942b38c4f195a342c55d8ab9156a153c3568ec517d231046368f85192a34ea7d4cab7156a370a886cbd11a1e30dc86b8c3f18ae25ac8168d1b137a2c2462d8cad1922342c2bc8c9d1c4e2cf488689ef195d44361ba910d0bd63ea264ec96b1612316c6528567189e32b455d8ab9156a2eb4267833b1a7631b464e8c9493df25ac4de8d0b126e1ac461b8a65156a2a44547915b1c4e3e2c59e8b29160e31c44f78fb5170e329a7edc2311e3142ae55c8ab5165e2cb46e78c6ca34b342c61b857917322e5c6368c2d165a06dc713518fa31e36ba868cb9715a63eba891cad7171630dc5328d571f5e14cc4238b971cc631ec0ad9122995b343c5e88cad167a2b8c5708c9121a23fb45848c5b187e32942b38c5712d640b468d89bd186e313c86b8d0b14ca15e45488a8f1c4e46947c590ab12d6435c6858c370af23f6c19d910b1a7e116c65750ab98da14ec34e8d3f195e4004885504b99fa31c28d2c96b186e313c86b8d0b0af20b240998caf18da3e148854cad97a230fc687896b15c62b8461b8c9121a23fb46858a6516122a445478c5b194a159c6278cad1f0a31b429d8133234a34fa868c96b17a240b486b8d0b04e230dc532857915222a3c8688ca50ace313c8258b3d16a630fc7c58c571a3626f48558caf22164024636884d1fa634fa825cd0f17a230dc5de90d1194a159c6278c4b205a435c6488d0b040629942bc8a91151e30fc62b8d1b195a412c8cd8caf16822d748878c6d1f520dd469f884d0b023e2c62a88752205466e6878c37177a435c6488d0b0686) (q (ReplayFast.packedGroup 6 0x316c5ee8d3d18de270c8518b45169e2d246038c1309020c1c7d08d1b076a412c4df89671b0a376c84887b9112a32a46578f1f0252442454d50a392d6277464b8c9b18de2ca469e90a3203e346c5408f8d21ae280c64b8c611922415452f896b1652270c50183c914c60e5c6258c4f0ace32442518a810da23794341800f0376332c58d8c4720c22a6c609836d1f6e418c09f878f19ce3b8c74150559a360ed48258f211fba427c1648caea147301c7d690590f1e3b647cb90a313953bb63688b1293ff297c53183971896313c2b38ca518b530ae52f8c9714c60e5c6258c4f0ace329464d8bdf18b634f27d0c311060e120454086d11f423f027feca811f19416652f90d71406298c1cb8c4b189e159c64b8c6119223c846a68f1b20b242747ee909f153632645d48d0f18263ff4657501f92d6270c50183b5209626fc78d8967203d418e86b8a63072e325c63082c9026632bc6aa821b058e418a830c30722422dc485f4fa19eb61a0c5b88fa0a10b297c531839718963bcc647916ca1cb421487250118902300250fd0d713ba287a872ca5f21ae277464b8a63072e312c6278567194a318464d8c5b17ba34f46378c0317be323c7798a1f192e3244872909f18f22a6c68785331f4640b47e850e592d62ca44e18bb1192e324425190e517be280c64884a32022435c830896b13862ec45018b551662325c6308c91094636146ed86530ed222546578f1f05ae30ac4ff8bd3146230b47768b9b19ce198c4d750119a3615b4540917913462fe4808896b1652270c64884a305ae11ac6158b211cee2f4c5d68bbf15ba1a4a808cf2120222d446038ce70c2a3e32872cd0f21ca325c7d18ab920aa3f42872cce71fa2286c7764a1f876a086c7d68d1b195e12048af4ab994be3e8c64b8a63072e312c6278567194a324464d8c071c06185455c8faf198526be22d8d18a0c325ac4e19060a10b297c4ee8c9714c60e5c6258c4f0ace329464d8c5b17ba34f46378c03191e3bcc86b8bc5176227744b58c9718c23244251908521ae25ac59489c3178a26bc64b8c61169e239c82a8c2d143e39d423586f70d7242748725085980e056c2408fd114362b6c2e88c1f19ce427c3168d0f210a1ebc776821b180232ba830c6ab1d4e4182776cb511652270c5018f2105ae11ac3c78eed164239dc7718f2b0d161fb458050559762286c2e89055205a0b3c2998a9b2022341c3c78bbd21d141564b58c910946339c84f901105ae1e3c7768b211db24154795508595ae30646ab519b94be325c53183971896313c2b38c9b1959442e56d807315f64644879510f992e3244251910f2216339c7d18d0f072628c48cd510fa1ae325c6308c91094630b42a1910f14c60e5c6258c9719223e8c33190851a1d443e67388971ded466e2568d7ea217023444b8b5b1bad3bde0468ef6a10b319c24f908498672b5c66a502d95b62e5c8164beb95ae30646ab4cd584be3efc66a8dfe9d073a0c5a68f5500620f946db8b3716b234c465f506b94622d6c6bf8db71dc6022a791cec50d25432e52f81bb188e268c64b8c9119362b5c8b98fd119862e6c86749bf96520ed44df8c911ce642f48658e7720c229247ee8f22a0c3259c3238a0316aa3d547908f1f20d64182825c2d71a1211ac865896a9537325c648909f18f2343c56b8fa31aad30ae16b8eeb192231e45018a3312ba35fa6a8c2891fc92db64ae8c0e9c2f2b5c4238c971ad219647e88b6f1c2d317e54183b118be1c243494a97992e326c36a874318dd32ee2408cba953b1da47818e3e9fd32ca410d8fe894c7325c7aa8abe95331ecc78b4a618252372a628ca5f17a23eec6568abf18a2159a60ac54f17df33e45b24b0b94fe0a1c6e2854f19f22c2a5b2c56d2275329e52f8adf171e2e542cd845f0cc63f446638bd7095a1f046538f7f16ca2e245f78d2b182a002433d899f17e22034768885914c22a645318a9d1b9639747308a971aa22db25b2ca5f1fa22f641cb8c4b230e2f727bfcf7f21ad329e3318fd117b20e5c6258ca70cc63f4456f8cc717ae325c3f88a35178a3444331859b08be16445b24bd997b228646154b65a1ae297c5c78a1915ee2fbc60a8ae708362c7c0048ed116ca2a6c54c8ece980b346c52e8c0497df0a1c60acdc508da32c458f4ca794be461c5ee4fa99a1e2bd45ec8d0a97c319dc0bb8f091bed3f467e890d6a24729146618c909a1b297c56b841b1e7630647688d57159e3432650cb6f0d0606ec74f8b8f1736328255bcc0718b634f2866cb67219a3d9a55dcc0718b634f288bcd3d17be346a855cc0718b634f260dcad318353e8e86b8c9718c212c450c8c2ca233297c5cb8c971eaa2afc1cb8c4b189e159c64d8b2b1b62301c0889151a2a234f2620cd3d180d338e59f8a471e39306e258919d183637fa701cb8b156b301c62d8d3c96570b248ce4fd198c23f4267dcadf193232427a3ca3d2072325c55f4fe1947a28fc7f0513d8ada44f27a8cad51aad375641b82791ba92cd65098a111b452c8e5798f63157d270686b8abd185a30ac5ec8c60a2e315b48b8501393ae404a864c9bd21912f9e4ed8be6a1e310dc8785051978641427adc6d11eb52c465d58bc916213df651e8f7c9a9308c46a4515f8da2457a827cbc3209d3c0e3dc87df1e0534965d08bc91a4934465038bc91a212df63688b7ca2cb) (ReplayFast.packedGroup 6 0x2ddc5a28b890996339c0468da707aa1bdc76c8e851ce21d646f489a321ba3d146aa8bbf07622d746cf8bd3176e25fc7cf507f9a563bb28b4cc07170e2d9c8b4867b133e43747ca8f45163635546618bd3177e43345b0907f0c2a319c8aa8407119a304483a8c32982330445008a3319ae343a83fca5f14c60e5c6258ef322d200247768b87133e2c6c8668bbd15062d9c33d8f45177e128c6488f9517a6330c70590dd1aaa3af460c8c4f0ace339c4bf907f169a304c188862f224235240ad80a1184141fe5b08a63072e312c7798c9720fe33bc6874c339a1e3e8c61951699ab23bb28a0ca5f17be2a0c7768bab192e298c1cb8c9b1eaa1cfc8a08c0723261d746f489a303763d145f88b771a5545067768b8716ce3d1433d8d2a9ddb297c7768c8f22d943d65b580ef1869428e5448e609ddb297c86b8eed14c60e5c6258c4f192e31846488e0b1de645b467490a3192e326c87a8d3d14be298c1cb8c4b189e159c6528c5aa14732bc85190d7192e318465791411d0e435c64b8c61195e45048c88d0f178a1cfc52f84a3192e32446738b51213e280c5468a63072e312c6278567194a326c7aa8fd115b6257462d8cd310523c7466e813f0f1e28cc7718bd3197e45a41618d5516ba36da851cc672146427c2518c912146339c541873f209e325c6488c9b09462d3c5a88ce720a23102827d0e506ea280c5468c97193634f466988291e3a466c5de83bb209e301a851cc972146343c87c873f15062a344b58a63072e326c7d19051221643946aa8d3d19a62cb4603874f1f99428e87c873f14062a0c4ed896b1366325c6488c9b1a663d54251893d18f2257485190f912ba324463c893d15b6280c4b58a63072e128c16b846b1dd635fc4fe8a3317a62e6c62f8073217a3552851d0a3169e2d4467390ad172e2b6c39f8a83192e326c79e8dd316ce3102856cbd3146635fc2f38e8b215a439469e50a3992231e450184a31e3a31744148cfb2342428a620d0e5188143e664b8fd0a15b20a45ef8a031e3a33ac7f28b45180e107c16490470da2346a743c6631fa1464664b87c51fa1450639f8a83192e450439f8a0315062a344b58c971922326c2518c7923223a1c69e8cd317be20a44ae8cdd19ce116c85682d71a1243e46038f4b1a3628ac7e851419a1e2b5c6ab853317f21a4c2e88fd0a1f3116c0ad8b8b21f142b64148a0319d63c746038b4502b643e2743ca5f14c60e5c6258c4f0ace329462d5191a1ae325c6308c91094628045198a3117a646446164cdd992231e45a8862d1e3a33746bf51918ba22e6c8c88692a2d32a0c5b5827d173a3c8c6ea50f594be43d464b8c911fba298c1cb8c4b1de62a0c70589db1936128c5ef916913b63a1c8568c911fba25ac4d98d331eaa3d2c8a091a69d0f12244b589bd13b642b45418b8d14c60e5c64b8c910946301c7438fd70ca623fc6878ca915ae2ae467390ef0b2a3f445b787c51cbe412a877ca63072e23fc654811f046a325c0ad90ef19223f742448fe51d4e048c41484170cb638f48cd8ba3178a3b0c70b50ef9a862554877815b1d4943be1f990ef1fa13a1e52f8c97151a298c1cb8c4b189e159c6528c9b18b6334a8b4cd1b0eba15b489e89a3001e06ec5f68b1b18f6311c8b4800f18f61a0c5f98a63072e312c779856d0eba325c6488fdd1406382c4b589b31a663d545a7815d234e04fc16b878f1d4e3a1c7448e8b1dd63b8c660882920b6297c0dd8c471346298c1cb8c4b1de6325c6488c9b15ae432c8b98bc5221e326282dcd0f20b632a408f8e191c16298c1cb8d331d0e3304744905b195232447aa8bc5221e326465f87e1146637cc6bf8bc10efa12ac86c8e3c9c3335ac2e88fd0a2d345a46038bbf0762238c6618bd31aaa2d8470c8ce716a2207483f8d0f15ae45ca83fca330c5a41fc72550d98fc6350a825c5331f4d43d652f89db215a325c6488fdd1406298c1cb8c4b1de6382c546896b1366326c6998f5518ce43d44ed90ad192e32447ee8a0312d6326c1448fe508d639c48aa90e51a7a412c86c901ea1eb43d473d89d908d601ac8d39155203e26f43dc9162a1b32c9486c504b92d626f409187b91aed407e5ef8d1b0eba45a28cdc78f1dc604fc7aa8b5115f2375c5ac82c3197d439652f8a63072e312c6278567194a316a8b4cbdf180e45a468d515594c60e5c64884a3177e0ec44718bd31aaa2d8419d8b2d22a942b66488fdd12d626cc6998f550d5642b47538d509c2f325c3298e171a1d3bb652f8a63072e312c77690e523353bb68c38bdc9f432e0c7d04c2b8ada45e24ffc8d31df945468a88c06a2cf2b742e891669cfb39f46db89171af9428e5018b5512d604640c18d7f210b2cc44d98d331eaa179c4748e8b1386344a86cc8eb21b2469a872ca5f21ca4214851896b13ba325c64d89ff18de2ca44e18d3d18562f1453183971896382c7798c67127a343c5ee8ad71dda297c86b896b1386280c1e48a63072e312c6278567192e31841da901f20962d3c5a489bf180e304c4b38481060e361484887b9195232bc09491091f4d3bb668d8eed180e3eb45a7905905ae1e3c5908ed910463e5a851cc8f22d9421652f8c9714c60e5c6258c4f0ace329464d908517be316c69e508594be435c872908514060f244ee896b192e298c1cb8c4b189e159c6528c61193645b46478e0b18ce))) (q (q (ReplayFast.packedGroup 6 0x2a3e7768a3514c60e5c64b8c61177a116c29d863b195e35546a184ad0b2241cc22c80ed1dd62a3a7decc971936298c1cb8c4b189e159c652896b164a2e2462d8d3d17be3bb44e28e87146a36bc3468c651d6a15cc61381791b7a15b468d4e87992e3a1a52fcc9719f63bb451a8b1114c60e5c62590d714be2f748c38e871f85297e67d8eed146a2c4452f8b8b172a18546d78cfb1dda28d45888a63072e312c7de8005196235627ded18717b9297e5ee8eed146a325c67d8a63072e312c6308c03230e323c7058c670dde3444775829d14be2ef4164804d026632bc6a18d55095a03b47de4fc3992e298c1cb8c4b189e159c6528c5b17ba300c6478c9b1a7a2f7c4b589b317163bb451a8c670dde34442f3808b0ae63b747e18d1b1ab2267c58d90071dda298c1cb8c4b18ce1bbc61650079a3e43346564c2d977a30b27e1ceb11dda27146998f55224e3f8c74589e11d6930b65318397189636546334a5f97162e546d7800519623562588c10b1621435e4b590d714be2eb45c58b951dda298c1cb8c4b192e31841a784cf185a2b648b0918f0cc62f746338fc2a237297c88d50af94be42ba631ca5f18c5461e52f9186a25b297c89650b194be42c257bcaf721ad34ee52f8d3a995f32bc86b4c4f94be313a731ca5f1cc53b4652f8ed09587297c5614db5985a435a69fca5f1a7d3ab652f8a1714223d6469d4c8f94be323a612ca5f184945867768a63072e18540998d36a32f435c7768c9718c22eb41a78dd1232e30b2882cadd1e912bf657e8f48a28305cc78b4eed94be435c776896b192e298c1cb8c4b189e159c6528c611922326c2519141151a27748828b45170e2e2462d8ce71a7a31bc5ef8c071652458468d91591d5a297c8b08a63072e312c776910517ba300c6478ef31c162e1c8a081731e2e002433d833717e23b1476688591b693ab6657808d1d5a36a28b0ca5f14c60e5c6258eed17ba300c6478ef3228205cc1e4917b03762fc478b510594be435c8a08a8d192e298c1cb8c4b189e159c6528c61220a32bc8b090070112316c84c500794be325c8038c9b14c60e5c6258c4f0ace32946038c5b1a79458686b8a5f22c20cdc74a899f1632351c0048ec719f22fc433d8c4d192e31848828caf200e3bb48a0817313ba298c1cb8c4b189e159c6528c9b18b62f7469e8c6f17be301c7e0910314be29ac5348c971806323c705896b1652298c1cb8c9109462e847568b6314ea297c53183971896313c2b38c971922128c5a98b4b19ce304c5d3811119863f44331916694eb36a45de808d01fe339c6aa8b991b5e198c7e851039a362a045334fc1a1ae297c64b8c03191e25ac59489c318ca33e46308caf14c60e5c6258c4f0ace32442518fc11a363ab48818a7506223f446098b4b1b522ef4475808d18ce37046735103a1ae297c5028c971806323c7058c61195e3bb40b983c914c60e5c6258c4f0ace3244251910316a62d2c6738c1306f2352470a82ab02222f046a18cc31e2225ec56e89b52086319c5df8da49b83198c2e88dc0a207382c1cb8c4b1b52440c6f888eb1a862e8c63387711c193ab65028b291386283c59888990b321bdc6848b211cee36146ed8f030ed23ab28b0ceed228205cc6804c4d94be298c1cb8c4b1de6323c8b6510594be4414776914102e631345f8885900123b347628cf9066e19ec80383c914c60e5c6258e0b1de645ec6da5105991e45b26daca5f14c63bb48a08173079231146a189dd151a25ac64b83971896313c2b38ca51936316c5ee8d3d18de2f7c60389c31652346c8ac8db51d3a0de46098b4b22061bdc73b8bbf1bf536d64b58c91094611440948cc315622b7420d90431b6a339c2cc9104a00f297c86b8eed228205cc1e489dd12d6325c53183971896313c2b38ca518c2324464d8cdb1aba316c5ee8009133e0cdc69e8c6f180633e458d8bdf1386323c7799007195e114464c8e0b17820e5c625901122f631140948c671a36350c654820b21220aa43bb813922c1401e64b8c9b1a7a2f7c4b589dd18de270c80390d714c60e5c6258ef31c163bb46ae899f1636002467c833719b62f040b983c9192e31846488c33193229445f58caf202245ec622812918ce346c6a18ca904164244154877722c1401e531839718963bcc7058eed1aba267c58d8cdb17821204803896b13ba325c64d8c6f1652270c69e8bdf1dda35744cf8b1b19b62f040b98a63072e43540ad8cc91a3643dc6aa8a97177a0b1c83390a6a00f319c803896b13ba325c64d8c6f138634f45ef8eed19b62f0418b91690da243ac3dc8d1aa00f350c160900721f643ac5de84fd21fe372287dceed1aba267c58d8a6321f645a64b589dd192e326c63789c31a7a2f7c7768cdb1782298c1cb8a911976346c5b48a05152e35541638da4a1d7325c64d8d3d17be1b4468d8a05152e36148758daaa2c345846c74beb992e32442518897095a339c6878fa317d530ce86b8eed192e318464884a315be11445e98caf12fe0d8c6198ce6a283297c86b8eed12d6325c53183971896313c2b38ca518c2324464d8f55094645b46478e0b1de632b462d8bdd150634f46698bdf228232bc8b48a5f14c60e5c6258ef31506382c7768bab12d6313c2b38c971922326c7aa84a3164a464c079875d20fe298c1cb8c4b1de62a0c0048cf914cd41fe826907f1826) (ReplayFast.packedGroup 6 0x2cc45948e331c7235f45a149e197160b2464b90d11fa12dfe474846b1406325c53183971896313c2b38c611922326c2518fb720ca32bc7c38b7f1e3a31745d48cfb19322f4c8868b7f13c2278c4e98b5519223bb4251916f19ce2d647268f4f1d6e2cc44b54c2d9c9a3d3c75b516f88a20ed44e88a63072e312c627856722de30bc6168c12a2df325c64d8d3d1f5a2f7c1648d1b090245ba616c451076a274453183971896313c2b38ca518b6325c64d8d3d1f5a2f7c164879d1a3645be21b916f1a3d2dfe1da89d114c60e5c6258c4f0ace325c6488c9b09462d446738b7f0946325c6488b5119ce2d141da88e713a2280c53183971896313c2b38c9b1dda33ec5ca8a5f1a1e28d47fc8b6d072635fc5e2910d185a30bc6018c8f1c16319c6548a8f025236bc6d98dca96ff330c5bf8d3d19a63eb45ef84510592346c21b8d1f0902220c5ee8e9d12d2304a5bfca63072e312c6278567194a316a6d9ced710b130b62518c9719222d446738b45193634f47d68bdf0592346c6d78d1f1c2b310c0024a5f972a325c53183971896313c2b38ca519363e8c8868ab7059236bc0028c431a3e445e62d91169f0f280c6488eed09463c8478f8f87021633ec5e950659dda3d5448d821b20c9332e341800f19962c6c8304b6d99223bb4377893d18f22db2773c6d10eba29fc6f24dc197123efa8bece051832153c6e24f698cbe3da2835d12306ea3bb464b8c6120d6448c8be8dc113f2448c56a8375192e31845de85eb077610a400e8caf1dce297c70a8a63072e312c2378eb313be30b26e0d1231c2a2f241ba8dc0a0d7343c51a91ab11d2022c8038ee31b6a468c56c906a962333a46045031996240c28d5ca072355385652d8c9718c238542f58caf003a10a41dd8bbd06ea448c64b8c61143236d456c8b9b16de2e3c5e68a63072e312c6278567194a324464d8c5b17ba34f46018c07191e382c6aa8b11101a2da46098f3d1b662dfc5c3918713be427c741813e9dcf325c53183971896313c2b38ca519362d3462d8bdd1a7a300c6098c071dce323a835cc9718c217ac657801d08522ef4891837517623bb453183971896313c2b38a35140e41ac5a68bdd189a300c6098c8f1dcf2c447054e15a246325c8d1917d1a1d401e51b9006a2fb33ec1ba896b1792383453183971896313c2b38ca518b62f748c3917d1c2a216c6e08ee713f2369270aca63072e312c6278567194a33ec1ba8c5b17ba38348c3917d192e33ec1ba896b1dda133c5ee8c03191e382c531839715aa31845278b41168e2d746aa82c315f2225c657880d1c2a3cec1808d970ac626d28becc971806323c7058c9b1a7a3bb44b584cf138a2b541ba8b3d16a6301c6ac800922fa3bb4531839703aa26d64da8ca89c1b2f3464889df213e466a527cdd7149e3672835d06b1eee33ec6e08e0d19f60b0c6ce8b411c293836180846b13be25ac6d2cc971eee343c56a8eed14c60e5c6258c4f0ace32946308c9b099e316c5ee8d3d1806461c6478e0b1b2a0f3c0ea8caf195226d40048d591a56301c5bc912f1e76172c5df880d14ea35524dacc191f4938564b58eed138a133c73a4dc1992e343c56a8cfb1dda298c1cb8c4b189e159c6528c611936216c357846f1dd239c48038eb31b6a277c5cd8c5b17ba25ac69e8c03230e271489784cf180e323c7058d590cf63d245df8a751aaa20342ef8caf079e0ee253acb2d1a9d41ae67d8a63072e312c52f906b08de3acc4ef8c2ca0d7325c7bb8d0f18c217ac657801d08520eec5de8ad519f6297c872906b14c60e5c6258a75179a298c1cb8c4b189e159c64889df213e04fc5ee8e83182529d68c38bdc9d9f29ec53b8ecea0d7298c5888e0b191e45b2588cb83072e35546a18fbd16d200f40b68dc8a1cb325c64d8c0721ca34f252fcc971eee343c63085eb195e10a41dd8ad514be298c1cb8d2b0cf63ef46aa8e0b191e45b27decb9d101a3d2252fcc9714c60e5c6258c4f0ace329464d8b87180e316c69e4f779eee325c67d84a31922297c6738fbd18c22d8c6578eed146a0e4c2cb8d7f01163b8c5888a63072e312c6278567058641ac6db8db516ba2b646aa880d17ba461c6098db7168e3d2433d904c9eef382c647916ca00f2d6c0d18b32a0fb2d6c1a78b329f7b3bb451a83930b2e35fc0458ee31d06179a5b1ceed146a33ec1c984a31922297c67385971afe179c6998f5516c633ec2518c9114be339c776891b138e27445078a350726165c6bf808b1dc6179c474896b1652421473b82c323460afc08c8d7496c7438474588fb0bb20b0c6ba4a5f99f6297c6268c9719f63bb451a8b111d8e297c5ca8c611d0e2d8c5d68fbd07263bb451a8c9718c2326c6998f55177a116c5478caf1c161644839907d191e25ac2f38c09136626e467890071b513ef66d7868d12d60d3c6da8ad91e012d8e7438b95192e33ec1c98eed146a298c1cb8c4b189e159c6528c9b18b62f744b58d3d1806461c4e28c07191e2e247058b6315b22a3c6d78fbd231e135c08f85d11e9232a45df882f07723ddc6884b63992e3f42881ceed192e326c6c48dab123617646374fc19a663d540799006989b3bb451a8c9714c60e5c6258c4f0ace329464d8c5b17ba25ac69e8c03138a301c6478b2518ce1bbc2678d111d5638aa763ca63072e312c5c48c2da30e2f72803c0891d15)) (q (ReplayFast.packedGroup 6 0x343c52f8eed1af60b5c4fa8fa31a6643847aa8e7b13ba325c53183971896313c2b38ca51922326c77684a305ae3acc8978e0314b2296c55b8bd3147245fc8a88d550d3a36bc0028c431526433455d49f5a25e382c4f090b09af734cc8708a5f1eaa39ec64b8b6d1a1e298c1cb8c4b189e159c6528c9b19d627848554ab794b6296464b8c9b14c60e5c6258c4f0ace32947018fa315aa2adc8a3800509ae2a4c14390429db30a1c79d4ea7894632446738a5f1dda3d544e9813f05ae1e3c7598ea71d023b647708ee31af628e473f810b0a860b0c7298c971dda28e46308a5f1eaa39fc83589f5195e2db46878d331c92297c7aa8e7f0586150c085906b16a2280c1d689ed13e227ac0e58a291c1a36dc6938b5d1be2377a724ce7b12d6128c64b8c911dda28e45e98c61146e36d45cd89fd14be2ca472480f71ce9392659489db14be325c531839718c2326c7768e491cee106c4068b211f2234dc647912d215e300c6178a1e9af7274c75984a3192e32446738c61195e2db46878a5f1dda35ec7bc89d114be39cc51d8e7d1e4e25ac52f91371dd939f683588291d660b5c64b8c61195e2db452f8e6d1cd63bb469985430586394c36589eb18ee39f44b589c51de2342410f901d00c13de667d8c991ef246045df89e506ea401c8cd8db5177a2b4c12f917c93cb2efc4f28a63072e312c7058c671aaa0e346be49e5991e45b26bdc9d30946325c6488ce718c232bc52f8d331eaa39ec6bd89e5192e2db4687912315aa41ac7538a63072e312c5ad8bdd0f5e300c60c8c8f1aae46446334d7b99223bb47aa8cfb1cfe16bc7bc4d179dfa345a6bed1911afa30642a78dc49afb097c7004e7d98fa3bb2724cad51e7a310c5adceed138e325c53183971896313c2b38ca51936443462d8bdd12d6300c5948c8f1c6a319c8088fac93cb325c5b68d0f22462b548358eed14c60e5c6258c61177e1c4c4f28b4716b63cec6da8bdd1806323c7058c671aaa464472449e5992e2db4687912315aa2efc4b58b3113ca042c3c78ee31d6604fc5a88a5f16aa2d0c73e8d7d178a245c6cd8bbd1af6325c5cd8fd09af73d2435685331bfe2f1c7298bc11b9939264698f0093a7128c6488ce716a2297c5018eed1a663d544e989df1e4220a473f8e7b14722d644f18e7896db297c5018c911dda34cc7aa84a3146a2db42b98eeb1d6639244b58b6d0ae63acc7db8c9714c60e5c6258c4f0ace329464d8d7b18b62f747c38d3d182627446758bdf160e301c5c2862f1c86346c5b38dc922921eba7c3cb6d0ae63acc4d98f8714be280c5988eed146a2d544e28d1319ba34cc4d98f551cf6278c5948eed138a28d453183971896313c2b38ca51922128c59f8e7918b62f4c7d690d71d69337608c8f1c9c93339c4e989df105239fc5ac8e490b5e438473d514999f23b9a7c3ca5f1a663d547f28f871cf535ee5018a5f16623bb451a8b55138a344c4d98d331eaa05e46bd83b5083e39ea6bdceb31d62280c6bd851f1e3d2db65b68eed1ff228d45018c9714c60e5c6258c4f0ace32946488c9b09464524891810b072633746c68ce702f2316c5ee8d3d18062f7c6478d1b1c16319c2b68ca908b62c2c7c78c1514c145266488c9916da3bb47fc8a351406128c8a48bc50c5a339c4ae8d8d02f22dfa8a8ca63072e324477684a3168e2e645ca8d5517a60fac73c4b7f992e298c1cb8c4b189e159c6528c9b18b62f7469e8c0317be323c68d8e0b18ce15b4654845b023e21046de8c931b9545267768a35140625746bf4a5f9406325c6488eed11d2297c6878a3518f245245e2895d1afd45262358c971922297c6878c791f6e452464d8a63072e312c6278567194a31845bf89dd19d635448a88caf1c660b248a380051886433464b8a63072e312c6278567193632b2719cc0718b634f25bfcc9714c60e5c6258b7f193631bc6278567194a316a8a3c2c9192e36bc5cb8fd0a2932dfc870846b14063bb46998f5513a620a44b589d91c5a2cc44e29148a2a3298c1cb8c4b189e159c64b8c9b17162e148a84e438592439252fcc9714c60e5c6258c4f0ace32945bf846b1936297c6758c5b18dd45265018b551dda3d5408581192292390a52fcc9718c2297c8a38caf14c60e5c6258c4f0ace32945bf846b1406326c719882913a627848554e33992e298c1cb8c4b189e159c6528c9b18b631ba8a3cb7f21c211ac5018c911dda34cc7aa8fdd1aa23c8478f89d9167e042c8a34a5f96fe11ac64b8a63072e312c6278567194a31846488c9b14be2dfc7198c9714c60e5c6258c4f0ace3294297846b1406326c5e180431052274c70190ab1c723f4252fccaf1fba354462d8c6e93a732442518ce7213e2992719cc9714c60e5c6258c4f0ace329464d841f18b631ba5bfc46b192e298c1cb8c4b189e159c6528c611922326c5bf909f18f23f746878caf1c6642744738fd113a62cac55b4e33992e32445bf909f18f2343c6308fdd195e280c53183971896313c2b38ca5193638cc47383b51c06297c6618fd1192e326c53183971896313c2b38ca51c063e8c4e991189c67325c648909f18f2343c6308fdd195e298c1cb8c4b189e159c6528c9b1c662d3c7e889d316562ada719cc91213e31e47ee8bcd1dda271c2c1846b16aa353436e85af148e38cc4b549d395a63e8c3468c191aad38e616490d09c67) (ReplayFast.packedGroup 6 0x128c6488bd31d6203cc6d58b631a6643847aa8eed123639ec0798a070b22184473f8a3520e6179c7348b3b167218a468987691af12d8e5128b629d63281c77685911a6643847aa8eab123639ec51a86111cfe41cc2b98eb11cd22e3c8708d331eaa44547ea4b8f93ba128c6488bd3171e11645df8ea714c60e5c6258a971c16319c6aa8b9d1ef52a5e5038eed0b223d5464b86111cfe34cc870891b1cf628d48398e690ae63ac44ee8bbf1936323c8578c03185e34f454b901e980b03cc4758daa9ef7325c64d8a63072e312c6278567194a30ec77c8f7b180a346c5b58e6718c62e1c426815b1992411c0b68aa32176428a7bdca63072e312c6278c9719363dec2b68a5b14b2325c64d8a63072e312c6278567194a30ec77c8c35160a39745c3816d19913dee8c38ce9185e3dec69e901e986b15b45b5875d18692a5e54b8fd49cd33bb44e2896a9d573bb42c88a351eaa3aac73f90731dd60a742b984a319222f4c7368e6b1cd2281c8708d3314323a0473d89c720ba3bb469990e11eaa3a0473d8a0f0b2228d47558e7f20e6281c8428d3321c23d547408e7b1dda271c2c88a351d5639fc83985e7072639b47358e891a4228b439e81191ae9348663b8c7d043d3a2669990e11eaa3a0473d80891dda164451a8eab1cfe41cc77585e71d12281c1c98573094632445e98e6b1d4e348463b873d1b1e147c72882c30b4e289475c8f769a433bb451a85911cda34cc8708f551d0239ec4e38c7d043d4216842896aa0bb41746908d87167a2ca439e8b6318ee24f4794848a9d033bb42c88a351eaa3aac73f90731dd60a742f38e891d020e4c7368e6b140e34cc47d85d91b0e39444f38a2f145a363c0e58c7718fa27cc10f4eab9d563bb42c88a35140e39e44ae8d8d0ae62d045af896b1dda27142678eb496bf3bb42c88a35140e39e45af895d1b1a3bac14e808b1dc2179c5b08b591cd634cc8b08d891d12438481d828505ca361c7e08de0a2c331dc63e91609d57281c7768a351cf22d7c7aa859112ba3634775829d1d5615cc2518c9116b2339c5b08b471682290c75390e114c60e5c6258d331cf625ac71a8d3321c23d5473d8eed138e133c75a4e359c6a419674389eb98ce2f746478c0299072b6c7e58f011aaa17446414d899b1227ac6d151619cda39a410f8f59138a3ca271acec7192e31846da8bc31cda39ac53183971dda34cc4ed89c71c6a02248b08c7720ca0e5c5de8da310123f7431d887b1f3541966d7868d000a135c6588be91cb6419464b8a63072e312c6278c9b1dda3f2c78683b9175a37445b48ce5162141966aa8e0b191e45b28b0cc9718c236d47368e691936298c1cb8c4b189e3bb410f848b15b62eb47948f0100121a346d79161181234ac6744fdd9dea350c29d8c829d4f325c6488eed14063a9c7ee906505ae414c8098ea714be43847768d331eaa39dc759809b0f1e3b8480989d3179a325c6488ea71fba297c7368e6b140631847768d331eaa20a4144917f1d4e0a24414809b2026274c7d18c911fba448c7cc85d915aa2ef42a18e53179633d43468c191aad45fe64c8e7f147245fc7268b41168e2d7c6da8da1082e0a144f68c7715d234cc52f8e6b18ee2b4c4e98ea71dda0f3c5b68fa30a66355a574cd8915d225ac2678fcf1bc12ba663e8f589b43404c4e98fa319223a9c7ee8a5f1cd63bb46998d871b420f3c2898bbd18ee2db429984d715d2380273bce7b138e086c73b8b2912d5414e7758d0f12ba450a832cc911d4e3f7452f90e11a663d546a890651cf52db6569901313a63e8c52f8e6d14c60e5c7768efd175a2db436c89c512d52db681680731f35404e4e98fa319223a9c7ee8a5f21c23bb46998f5509462efc30887a512362f4c73f8e7b15aa411408585d91aa20a24809853309ae04fc5de8cf5179635d45e38dfe93a732447538fdd14be43847768d331eaa128c67389d31d662db473d882920a6184473f85d918f1414e7538c911fba128c67390e113a620a47598a5f20a6176463cc5430586394a829cc911dda3d5467d90531cfd2db67538a5f1dda271c48d821b1cee2ca44b54ea7a1c2325c6308c91195e3a9c6488c7916d93a9e6878ea7192e31846578eed1af6271c52f8a63072e312c62785671922326c2518fa313c225ac59489f511ce39dc5df85af156e2f4c35685330f76135c56f8ad5172a33d46d78dff15a22e14655910d0a5637f24faca5f192e31846578d7b13c2326c53183971896313c2b38ca51c0627d2753d09f1d4d2ade6488eed09462efc2d7904517a527864b5869d08b63bb44e38a63072e2ca469b8e749af7325c6308caf14be438453183971896313c2b38ca51922326c7768d331eaa39ec6bd909f18f2343c4f0896b156e42c48558ceb225e0b5a55bc96b13ba325c648909f18f2343c7d18a63072e312c62785671936128c55b8c971922427c63c8d0f1f46290c661902904be380255bcbd315aa2e5455b8a93170a436a549cdaf09ae410c1438cac9af7438464b8c61195e3a9c5318d3321c2297c7aa8e7b1af6325c5b68d0f13c242c44b58a93170a436c8724a93992e2db44fa8d0ea0af002c5968f7ca1b7280c53183971896313c2b38b2517ba436c60950b1872e312c5de845b0d3a1eac6338c831aaa350c8588b270fc62d3c675881120ad27d664b90d11fa135ee4b58c9716da))))) (q (q (q (ReplayFast.packedGroup 6 0x3f043ac915d220639ec3d28f98a32f3bb44e28a63072e44dc73a8d55101a0e348cb50d7992e33ec7538a63072e312c63086af21ae32bc77b9147156a461c5ee514799f641ac8a34ab5992e298c1cb8c4b189e159c6528c9b170e2ad28a3ca63072e312c6268c6720da325c7558d0f232234ac0048c191ea13bde44b8ef6989b323c8b650d7a1ae323c8b65123991e300c5ee50d78d5e33ec8358a63072e312c7058c6721ae325c7558d0f19f641ac53183971896319c8c8906d1ea20b146588d2aa1af325c7558d0f23223a9c53183971896435c5a28c9715aa33ec53183971896313c2b38ca519363d445c3853318b63ef469e8d55180e0a545ae8a4ea1af461c5ee506d9d4e298c1cb8c4b230e2f72755cc911dda128c51a8eab11d241b467d90d7192e41b467d83931d5623a45038eed146a298c1cb8c4b18c22e548918c4d1a2235fc2c886ef195e451c6338ca708b636bc7538c991eb1451e64b8c611dda41b467d8a351d5623a46268d110b2232bc3778ea7228e309286bcce70c5a46aa626d06d22462e5464b8cfb18c231342568caf21ae3124647916c989b41b48918b95192e33ec1c98eab11d2281c7768c61228632bc86b8c49191e45b286bcea719323d62836ceab11d2281c7768c9718c232442518bd320da197c31690d6a0db339c8368cf314c60e5c7058c9119863aac4748a071dda28d47538c4d14c60e5c6258fc318ce3a1c22d8c971d4e39e46488cc31082116c76b88591b9539e67e88b971d8e36ba626cca9105e1a8c6138ec7189a00147ac8cb11b8141b6657859112ba340a626cc97189a31227e1ceed1d5623a45038a350dde24f44ae8c26a25b325c64d8c8f184a44b46048d1b1a562f8c8cf4c4d972e3f4286bceab11d2281c7768a3512ba35fa679cc8f22d93aae7768a35192e318464884a31d5632bc67990d7189a2f1449e862d19ce3f0c6618bd320da39e42518c910c5a339c49e8eed146a382c8a890649cf3323c8b64c4d989a128c64b8c911cf23d5473f8f8919ce31847558caf228e435a836c3eb20d9451e64c9146989b3d5473c8e7f094632447c48ce721ae2ec46264e79a1ae128c64b8c911f12339c6308eab195e33cc7368e6b140e3bb451a8d331486330c73c8b4716c2292c4ae8d7f01163b7483286ef1ca23ac42458c770ac6360273cceed146a39e4599834f12d539e67768a3519e639e464183eb192e32445218cc321ae128c7c48ce718c23aac6578db5172e3ddc5df8b8914c60e5c77686ef1f3637044cf8bf1163221646978aeb19893dde7bb8eeb0116394476e8e6d1cd63bb451a8d3318fa15d463b85631b013dde2518c9719223e246738c611b6a2e5c7768a3519e639e41f58bbf1486330c86b8b891d5632bc53183971f363ddc7df50659712298c1cb8f9b20ca36bc63f80049eef2e244cf8bf1163221646978aeb1b99320e6798a071dda28d44ae8d7e9f1333cc7768a351f12325c6308eab195e435c6798a071dda28d464884a31906325c6308eab195e435c5038a63072e312c6278567194a324464d8f5509463ddc8708c911dda34cc7aa8a4307d616bc6618e7b1bae325c6308eab195e2d145a98b4d18e6325c53183971896313c2b38ca51936316c8b68d3d191e40cc6034dd799e632445218cc316b22efc0458ee30bce435c7558db71bae18047418bbd192e31846578a63072e312c627856717ba300c6098c8f11122e047058d4303c22ffc7894f7797a639fc7bb906b16a62d3462d8bdd1a7a300c6098c07191e18bc63387832201320e6418bd31eee325c53183971896313c2b38ca519363d5459f8b53169a39e462d8bdd1cfe34f46018c1320d6301c647862f18ce1e0c8804c8396b239e2639d0d7192e277453183971896313c2b38ca51936316c5ee8cad1a7a304c60388890c5e2d9c63950d79d4e298c1cb8c4b230e2f72624ca63072e312c5e2893d189236ba891cea71d8d33ce64b8c611d5632bc7538a63072e312c64884a319e6448c2cb8ce721ae2f1449e8fc3230e2f7286bc4a3192233cc2cb8ce721ae2ec46268c82a1af33cc2518c971922165c6738c611d5632bc753914719323d627e1cea71d8e2e5453183971dda32646d78f9b226e25aa626d123140e313486b8fc299073a9c53183971896461c5ee5147a0ca448c5038f77168a2e548a38daf08b6313264cc00519622c7a679ccf31eaa325c73f8c91193231847558caf1d4e28646418db498ff32c46e04f5994c60e5c625918717b9320e2518c910cbe339c5cb8a63072e312c7768ec720ca320c4b5800b1f3636bc0028cb11f7e461c5ee4c838946324432f8ce7190641947378e7114c60e5c7768f5918fe3df4596896a9eb329247368e6b1dda28d469991570db220bc63b4c839dda27144b54c7f9f3631fa832ca63072e312c8324f9b88b61a747cd4c7f972e320c63f4cf39eaa39fc5248a071dda2574679808b127a1bbc76e8f589d633bb4267896a9ca33bb44e2896a9eb339b47358eed1a6631f47758f5918ee158c6c04eeb9dda133c4b54eab9eaa3aac25683631cfd3aae7768591140e28d48708c911a663d542518eab0c22246c5e98e7f1cf641cc1c988fb0bb215cc7758e51053a3ac449e8f77180a41ac75385a71d713ac65038eed0b223aac7aa86111cfe34cc870891b1cf60e4c51a90730bb23bac47d8e51053a) (q (ReplayFast.packedGroup 6 0x33a27d1c49f095a303a7f5cc911fc22afc5818feb198d2f665ec8fd0a22f198c5ec8fd09d57313c625839714c6035c5de82c9026618546298c6d1a7e0cec3dc8d94a13b325c49b909c93df325c674918713de34ea64bcc971d56343c88b8fa319223a9c60c8ab51ea2339c6614ea7956a002488b8ea71d8e34aa568cad11b612ad67538a63072e312c8c38bdc99cf325c7558d0f222e3a9c7638fa319aa2b4c7e8507b80de358a88bd11720f61bdc357896b1662128c6488ce7156a2f4c5ac8eed14722d5c8708e7116a62c9468b861112fe02347258e471b3630b45a18fc10bba369a68bcc971d56343c2518c9119ce2ad45e9907b060239c45a986af16b231846578d171a66465c1ba8cfaa32f41ec64b8eab1a1e128c6488ce7156a2f4c4b58e7118c232bc68b8b2516a634cc8cb8e7508e23bb44e28b591472298c1cb8c4b18ce01842a28c9b18d60fac65985cb1dd244dc36c5117991e45b264dcc9714c60e5c6258c4f0ace329464d856d222d34ce64b8eab1a1e128c6488ce7156a2f4c4b5907b1ce2345c59289671dda27148708a63072e312c6278567194a326c6998f55052a0eec6358c670ada38a45908c5b1a7a2f7c68d8f4b1d1616bc2f28e369ceb325c7558d0f09463244673896b20f639c468b8b2512ce3bb44e290e114c60e5c6258c4f0ace329464d8d331eaa39d414a83bb18d6319c2b68e2918b634f45ef8d1b140a3d2c8578d849ceb325c6488eab1a1e128c6738ab517a641ec1808e7116a6382c37b8b591986298c1cb8c4b1cea319c8c8896b164a3bb44e28b3114722d5c8708a63072e34cc7aa8e291c563b945908cf11bb23a147578f4d1296172c745899d1efa16bc6a18d55077212340f0827d1b96324c6834d179c1625ac53183971896325c6308eed175a133c005834f18ce35546da9191071a2b4c57d8d16a26f325c7558d0f2322298c1cb8c4b189e159c6528c9b1626346c5ef8c5b1a7931ae53183971896319c64b8e0b1aaa0e346358fd09ceb0dd46ca4e718946325c6488ce7156a3aac6878cc31d4e298c1cb8c4b189e159c6528c9b18b62f7469e9187180e35640048c1904be325c7e88ad31c0941ee64b8a63072e312c6278567194a326c83d8e711dda128c64b8c9119ce2ad45e9896b1cde3aac6878a63072e312c73a8bdd1806323c7058c671aaa44dc57d9056a26f325c7e84e71980e316c69e4e75964a27142678e74a0af2b4c8c889ff223939be7378e7120ad41ee64b8c611dda128c6488ce7156a2f4c83d8caf12d63a9c8708a63072e312c6278567193634cc7aa9137165a2ca473d89dd19e6382c6aa81e917ba32b48c38b871a56267c58d90cca26f3bb44b589c514c60e5c62591371cea133c7ce815b13d53e7664b8c9118c23bb42518ce7156a2f4c83d8caf1fa2298c1cb8f9d192e3aac6878c6b191e45b2635cc4b1c16319c6358d5499f736745168d96a0f728e483d4ab5956a25ac64b8cfb20d6298c1cb8c4b21ae31346338e6d1c1641b45e28eab1a1e3a9c6278567194a326c5ee8c5b230e34f4682912317be3e446aa8d1b1dee301c5c3915d22052ad664b8cfb20d6298c1cb8c4b21ae31346338bc51d56343c2b68ab49cdb325c7e84ef7965a2d4c14a9196956b3d441628bed2275465e77689c50dee259c8708d331eaa3d2c7148da9215f1794745506d992e33ec8358a63072e312c6268c671c1631848368caf1ce23bb47e891231aaa40244b5506da1ae2f1464b8cfb20d63aac6878ea714c60e5c625906d215e2de45bb8ad5192e298c1cb8c4b189e159c6528c9b170e2f7462d8c0312d634f46478c071c16319c5929196a15f461c5ee506d992e3aac68790d7178a41b47a882c5196234aa86bca63072e312c75390d7189e33a48b650d7992e33ec7558d0f20d6298c1cb8c4b21ae46446338c8f22d9435e64b8eab1a1e2b5486b8d56a0fb20345c950d7992e3aac6878c611dda435c51b8db5173633ec8358ad514c60e5c6258c9b058a14cc6588f4920fa448c7de808518ce32bc8578c8f1aba302455a86af1ded41f664b8c611dda435c51b8db517363aac6878ad50a663d241628cb119f60b0c531839720fa382c6aa8e6d1dda225c40e8af90d5e25ac73890089cdb32bc1439141192e326c628507d991e300c5ee50d792d6325c6308eed21ae41f46da906d1ce233ec8358a63072e312c7368caf201239ac5c38ab5191e382c6aa912318cd39ae86b8e711dda325c6308e6d195e402483e8db517363aac687906d15aa33ec53183971cd63e647f388d31aaa382c6478c031dc62b5464b8c9b181235640048c191aad3e6667d906b14c60e5c6258c671899448e5cd8c971d56343c56a919111a63bf42998d56956b325c64d8c0318123b8e6178ee29fcf3c0477e80090a663f9a735cc971d56343c8358a63072e312c8c88c67191e45b2736cc9718c23bb486b907d1b6a2e6c67d89c51d56343c8368e6d1cd641ac56a8ea714c60e5c6258d33156a3bb464b8c6121ae41f46da8cfb20d6448c5928b9b1dda271464b8eab1a1e2b5473a8bad1f323d4255acab51a56457433d91031f7a3d248c88d37177e106c63386d9077231dc087912c9f333bfc4235123992e3aac6878a63072e312c8c88c672245440e64b8eab1a1e2b546ab515d858a32c46954ee3912e43847768d331eaa3bdc04683a11dc6) (ReplayFast.packedGroup 6 0x406652e8a031a7a3dac64b8937213231bc67588291fca02bc6038f1b16ce1b445a28b51197e2e8c5e787af19f23b9a65fca551c7632fc14282230db9324656f8bda9fbf325c3f88fde961b2c346484fe19fc232427f6cfed19213fee7fd8c909947328c6484f619ec232427b1cf6319214016044900497a72e5456e841b1e753b3e5c08fdaa2eb2d445048f209fe316bc5ac8ff0a06340c48a04a99953211448ba4eed992e1ac44b58a5d1a7a334c5ef8eed180d41064718f32951701cc77e49e993d23c827a0cb8b026636ba4f4c9e91e393bb67a58d1aa1370ec48824bcb937a1d0c80e4df996ce1b446dd4f538c5e08c47a9904c94df1b445b38a7f1a5600244cf8cf9163629bc6f24ceb992e24dc6754b2795b61a0c4d181bb188e33b455a8e9e993f342c6428cdf193e2f5a7c5cca518b532b65698fd0a27f325c49b8a03169e239c7188a491e4131464b58a5d1a7a3dac64b8bd91a162c8c6308af5172e12c46638ad317ae097c6ff82c50a66211c5f68e551dfa2c645d68a77180e456c68d875d22da31442b68de698a32f645cb84b11ed6342c569825f1bfe211c58c8a63058a14cc69e8e551dfa29dc6038bdd1962370466f8b6f172631445928c97126e080c5de869d0aba314c587909918de2e3467580f3214634e45a2913f182531466288b25192e24dc5878c6f19d633a469d8fff1a7d31468148c52961f2c940618089138638c2531cb85022236c253bd19d0c2a04cc5c94db785860d0c3118031169a34c459b8db694f729ec53b8e5e987b1a3460c8bd915a612c46ab4a5398960e5c5dd8a5316462b165c48bd9172e2aac5b78d2b0cf6267c5f88b191a5e36bc1558831158a428c7f58a85208629641438c3d1c212c8e5918c9094a7312c1cb8a531fd607845dd84971e2e2fc442c8dca9e5b125c78b4a539f7e312c1cb8bbb14a6312c1cb8bd91f7e2b645cd852b07022bc47968c4b072e298c1388b0f177e106c143880d18da2d7462880091ab22f446568f8b0ace0a545938d3b1966002c4b54f2d9e921ab45ec8ad917363d2425b8adf1e59294e529841b187a37e420d828718a2153c6e54df995e2148c6fc4a5398960e5c5ec8ad917363d243568dcc9bf3372c2a7846d1d9a354c6588f091bf21d3478b4c3da28205cc19b83c9188931465ec8ad91832293c7d48a6315be1fc45878c51195a331c2b38bd71a7620bc64f4a4f8f8a355a7dfcc4b072e2f645dd8fbf149e2e6c56c82871e921ab46e24a4f9f7e293c5dd8c4b072e3fac58181e1187a03bc6e6846d092e32c478b4c3d98960e5c6368a5318793efe5278bbb18960e5c7df8c6d17963efc6368c4b072e2f645cd8ad921363bb45878f41177e25ac5968a8b0ace32b42959141079205cc0ee90409e832f6456c8b9b16de3d247a0867b14b63b3a84dc0091e7645045df841b1a562c3c5c38bd1195a3e2c2b38b2715152f2e7f58b0303c2294c61ec9d713aa2f346488b0f161a10a414a8d3f187a3db274dca5914b6383a545ca6304e234fc6a78d3a9ddb2f6456c8b9b16de106c55a8f410cf6296c7674fbf98960e5c5ec8b6f17762bec7df8a4f1776312c1cb8adf03c22c0c62583971dda2fc442c8dca9f7f3fac56c880d1e7a3cec7a08f3f191a32c455591411f7e2ddc6e78a8b1d353b3e55591411d373b3c74d4fbf996234aa776cb0f15322f447dd4a4f98960e5c53187f1147a290c6858feb149e338457a4a4f97b22b4c24b825f1c0a0b146588f1697cf1cfc5418be694a735645f888591b952eee5dd8c4b072e32445318343177a0be43d5842d044212346368b0d17b22afc5798b5d14a6290c7a18feb1f522b4c5278eed14922c045a2825f092e33547df8bc5066e2be45e58ea09ddb1eac5de82f9091a3bb43d58bbd19222c3455f8af316ba12342168bbb14c60d0c1388b53164e426c6cf89cf176e13545e983751b3a2f2c12f84971c4632c478b4eed9dda2cb44b54a4f94c60d0c6488b0d157e2bcc5ae8ec717ba300c5798a6306862c3c7da918919d2316c69f896b1a7a0cec5968c07213629246964a5398da312c1cb8bbd19222c3455f8af3198e342c5818cdf19ce2f5c5298ad917362d745de8c91161a2afc5318343161e330c5e28a4f168a2cf45a98b51180e34f44b58c5b00163ed484d8bbf20323cf2529cc4b072e32445868abf1a16337c6738b0315e6294c5e28375223a3514647916c94a7312c1cb8c91161a2afc5798cc71a16337c5eb8a63126e277c2a18ce705862c0c56c8b9b16ba0d0c5878a4f15f22d1459e8b4d16a6294c6038c091a7a323c617896b201e26c4625839715e62d7453182710e4a0cec84d8cb7177e2edc7a488c50a663bbc5fe8cc115e2158c8418d72a01f34fc6a2856719d22ad46098231201d3bb65878c071a7a32445868abf21363bb419d896a9ddb34fc2b38ca518b52f4e69f8567194a2c9c5318203161e2f7462d8c0312d634f464789b100162f7c6788da91a8a276466985e5092e43c468d4ec796a20084580518986ea2f7469f918899872b645cd911d229614cc6ab511d95b22ad488e4ce794c60d0c7f58a431f5232445868abf190a2bcc8d18bd6961b2c34596896a94f3298c55f8b031e862bca53eca7d14f23502582cb6b16d22c127a8cbad00e631b42148d5e956b2e6c20d8f48a0fb2b640ed8f3d1df6106c83e4ea79a76))) (q (q (ReplayFast.packedGroup 6 0x3a1e635821e9f8731ac2454c4998d61b6263ad19718e92be671b8af8996744dc6594da9939a36a26d1ce291b45367e89b8d9e9abf44dc6af4d9d9c6e36726cccc9b1b31363e64d8d969b2b326c6ca4d939936364a774cee91b1d36365908d8c9b172c846c54d879c52361a6c2ca871b09309663583b89b07326c6c14d8199363602607cb21181d35fe5908d7e984f2c846134d77950e35da6b9cee91ae535c67748d70981b2a1c6064c99a26e313c69f8c6d1ab62cb419d8b0314922ee2653c93d0ac61d8c5908ee9184e28cc5818a13142e35c27accf5915b62f627accd3b0ace3d646538f6a9eb334ec2b38f5914ba32945ef8c5b1a793d6656c8feb1eb2194c68d8c8f0eba3bcc553849f0bfa3514578913d0fc2047c5f68be09eb32c8456c8b03140e25746814ca7994a316a8a3ce752246469a56ccad917b13fc664b8bcd1e3632440108ff0a0f3325c51c896b166241e2896ca5d15a6398a70fc25f1c3d3b8e3e28efa94a32c846c58a51184d3e6689b8b3f167a32ca735cb8b059243428aecce922d9440e71b8b5d08520dd46ce4ef7a252325a705ce0b191d448e7af87531a1d41b656b8d571f820b1285ccb7921712dee5b98b7aa15f42bc630516b8da23b9c5b3916b001d425e73a9096a1a71b448694c8f991e45b28c5c9cd192e28148958b25137a2cc45a990c91b520a548c590c6953b2a1c64b8b291386389c5988a0f0daa38c45028d85153a376a736c9eb195d31362b68dbca1af116c868506b94ba2e2c5e88f6c9adf3ba46258af1072e342c5098a171add27ae5798c609f3b44dc5dc8cb316ba3d82679ca5d13aa275c7ab4ec79c6e2d647635057992e38dc7ff85eb16822cf45805077939a2c9483b4c939642327a8d2cc97137a246c59491a49e9b39d424491749d5f2a1c5068179181541065418b6b20813f6664b8fd91de53a167748af110a2363a772d183192d38ae5cb8663219d42be8578cc69eeb2c847ba507d95962b34564904320fa01bc6f75191a26e09545dc50af99222f5a716ca411c59302600481731e3142d650790b4a167297464b90b31812456c68d4e378686325a590c7f1192d38a64648c969eab171c64b513784e2325a774c725192d31ae2018c969937035c64b4e75926e325a8cbc623192d27361018c96950f1ac464b4dc7950a2a1c6e34b43939a2d0a699ca5d1a7a2f7c5338d1a9b4f3af458c8db11dfa1d440398dee9f8332c46ac4c2d950244f26cdc13f020e361c52b8f1ea28b0ec45418d2b2046451433d502395ba2a0c1d890229c8f2e246954e4b94ba398c56491949e072f8c89d4f07949a3c1a863ca0f140a1ac46c28ddb1c621da471f8f03218d345e52e84f70bca31ba854cb2d137a42a2738cb871ece35842408f8ea1c32e1c6954c37941a28d461b50839dce347c7c7508d8fe21ac4186908c9e6b2a0c79a4cc19f0a25aa777c005188612046b04ef5823e32fe2db8be0a033304c8c383b52139403e5468f8b14ab29745988c970d62426469e8a0f13862f7c68d9159140a38fc3b48dda9c77047c85b881b17c12e8e1e48d5d001233e45604ed995b20a1c7a44e0f94b629640048c1b22822de47078f2d1c362b6476c4c1b801234aa8afc14f1b3132b66308cae976b0c542ca8e989adb0bbc8824fed98fa1b444e28c9708063fb48b88bb3140228dc6b68c97080631f48b88bb5195a12048af8c97080631f48b886d1176a2b7c60d82c905f23c6c21b8d0f22762b5450e868303763a3c6238aaf1c0a206c74c4c1b9a3e1ebc67c919e995b2f6c240915f0da210dc6878a1d227632b434181bb19f23a3c623854f1c0a327440d8aaf1d3135b66578af71ada2b246918af49a6f00146218bce9a47348c89d4bb397660ee28b8ca35105e0ee278dcc97126e331c57989df17ad3fb663e8c97126e2eb41a78d6d1fda0e5c6858c8517b2337c5eb8abf13be1f045798af517160b248684fed8902457c2678c4b18ce323c8b64d6d992e24dc6578af718c2331c5ed8adf15b22e6c5eb89df0f822bcc57a8b8b096235b4780918f128a3cec0998d6299c7278c10d89db1662271464b8b551406100c49b8a43147628e471f811919c6391401081cd18fa3fb46298caf072e3c6c1a78af718c2331c57a8bd70902097c8b88c6115e634dc0998c1a9e3728e48ab8bb38a8a1b627f6c6d12276268c0078cf91cb62c6c2a78d1f059207a47f68bb308a237ea7f2ca5d12d6271464b8fe51e3620a46378b290b5e38c278dca5d1fca427469e896b138a325c50189371e3e417c78d8a49180e2d1459e8e31213231bc05786d116ce3b9c0078bdd16362f3c8908ba31282304c71d85670102313c62a8c4a9fcb297469e8c97126e3f9452e909d12d6271464b8a03126e2744594900b19a638c452a8a5d1a7a2d145a7900f180d295678d8e2714062d544e28b31192e03dc08c8e3e9fcb42646378ceb1fca301c52a8b6714fe2efc7998cf91dcd295652a87532031295652e8c97126e280c63788291e362d1484c8d3d19d6301c3688b6712d63dac52a8ba3179e1ebc67c8ee694ab325c49b8a0310523c6c5a88b450da202bc7f289c50806295471d8cbf1ec2020451a882f18fa3b9c1dc800f00162c6c7b382c9026601346298ef4a01f1b4489d86d10902403a65bcb2320862c0a807c00f19962c6c5e78b6917ba31b46098c4f0acd) (ReplayFast.packedGroup 6 0x33ec4de8fd7153a31bc7b38ae3177a34ac33d899f16322cd45718bbd1a5632c450b8a11142a2b6479e907b0762021468a8e7918da357c5d68efb17b141ee56c8d2b19623cf4004867b1cb62b8c5ec8f011596174483d4b359fc2298c5ec8b6f21462f4462d8ef91eda329458286151932159a755d117178a2aac637896b17b22dbc5cb8bd118b63db46528d590ace19ec6278d3f1d5642a47a98c6d16d2428a745c95d1fed27ee502896b18a6194c7a689bd1fae2a746378f6717b22e5c4ae8c0f1a06450c6c68bc5127a28944fd906b1d16284c5088b351b0e2ef42448ae320ad3a2e502896b18a626f47eb8a9d18de3d9c4d989b11a163a2c6cd896b137a314c7eb89b3153a26c44ec84ef1a1642bc73d8e2f1ece2f347928b2d1ca61a2c7134e53965a26f45988a051b0a21d424481251ca60a845a187031bc5366e8578d9b18de41dc69f8d3b205a19ec72350778ace329462d4d9ba0ae12246cd4ae395c6391a7a6c9bd10ea361282bcfb518b53d9e6298b231ece2c8c6298ba120ae1ee444688ff1e9a22343dc896b20ee10bc44b897f215e342c4ea89d71cea34fc65d8d3a9e9b3d3465f8c5312d626f45cf8c5312d626f467e8e0b1e9a25ac83b8a9d20d92e7e69f8cfd1ce932fe69d8d451cf2159c73a8af1194a277408f8235197e45b462d8ce91f823bb282bc96b1646314c83b89bd1fae2a7482b842f0f52225c4bf8e75215e313c6858a1514222e7c69f8e0b1b3e31b465d8d3b20de28045ec908f15f62bc44ff85331f49415e4b589bd18a63f5c54e8c6f16463d3482b8fb518b53d9e7d486531ff625743168c0e9977382c836cc6f17a2316c7b6906d1f69367e5968b5d1b3d2e7e6278c4b12d626f450290a918da35dc8488b9f15e23ab46ccca5b14b20dd48af900d0b6e366462a853303ca2ebc86e8bf31cba0b046f94ead9a76133c75650a195f627fa82bc96b20ee3d3467d89bd1fae39d46278a9d17a23db47e082c520ae42847058d3f21222732850cfc1058a428282bc96b20ee3db46278d3b2012415c6368d3f16d221340ad8cbb18e22c1c6958ccf1ecd27368068af09c171f145ec4cfb953a26f47eb8cfb170e2f447b64cfb98de34e47c54e758ace32944b58a9d18b631ba7ebc7431fad3c1e5948e27141e28145988e09230e19fc85483b5218e38c46ed8fe306aa1da47838e3ea16b2d5467490b49b132b5c88b8d5696432c8c6fdcf1b0042324285fc1cd0f8242ba788cfb51f6e2c5283ec56717ba45b46098ecf19d12b362b38ca518b53f667ec8c8e95972b2c5668ac916de2aac5c48d2b0cf6267c5f88cb11d7a2c6442c8db11b5e1d4483e8b8915922b34695899f163236bc6d8875115562b2c52d83371d2a2dbc33d8a7b0012354c55e82c90266452c7888b6f16ce3e5485181111cc93c4672e83c919b62bac7888e65217e410c53680190f4637dc32c8e5ea17f2e2c695817319763f044cf8b7100c6351c85f8cab000a36c283ed07d1cca298c57590a30aba452c5568def0e7e37ea863d0c7192d42a68548c96986f2c8461b508da11a325a660ccc1192d316664b85c7162a0f946528567189e312c529839718aa342c5098a151ee607244ce8c58a2bf326c8af4bb398d62eca8b8cc6b22e13fde5908ff69c5338a46c451759cea45d27a8d1371ea12c3e5878c9694eb44dc53a49e99cea27a2532ce7514c93da65908f68a1fb43f464b5005a00a325a7d1cb211f4536de6db8c969c6f38dc64d8cfaa1bf326c6258bbd0f561a7462a8c6d029e437a8d5cb212355327e5908c9e9f6f39d47db4d0d94ba34326a1cd431c1540ae8158c9698df29746374e0394ba380a4efce7513bd2cd67148b349aa339d46a84fe99fd2325a7facff5192d3df689b8f7c9e873d0c64b5009a26e40228a1cb212285460e8c18c96a34f39d48d351a39c6e468a68acc6b1a29315e64d8c5699c32c846705129a252325a7f1ca871fc52c265848c969ff32c847fc50959cea4252844d089192d272e4e689caa2b329748ac4e599cb2323a7e9cfd3192d45965439164a26339d48985133950e44ca7a5ca871e95449e5439126a1232a1c848508f950e423a8add15b192d41968958c969eaf29747ab501b950e406a864d0c9192d40868108c96a1db43b464b505f9cea417a845cc6b21153ffe7ff8c96a0df31ac8375151a002325a839cb2120e53ee673a8fb89f8b3f1464b501d950e407280bd017192d3f5e5438fd6a07340e464b500ba016325a7ddca5d1f753fce7f98c969c4f389c64b4f859f0a325a6a7d1371a9d38c67188c96990f321c6474c819902382a6aacd551c153d7689b8a11142a2ef40998f5c98bb39d462e4d4d9cea353273ccef3191d35166a28c8e99a729746694e6394ba398a8cbca5d158539067208c969c9f393c64b4d31a32e34c2654cca91c1538266338c8e98e329746384d3d94ba34f277cca5d1df13db652e8f6c9a5b38dc6964f97939a3e5a678c9cd19e13dbe7148f6e9ab744dc6ad4ead98d63ab2722ce45192d38fe71f8c969f233e446474f93991e3e4c64b4cfd950e33f2605ca8718152c0671b8b009a4f38dc6934aff9cea2bfa681cb211a0534465908d109a3b31ac68e4bb9a26e2ee2645ce2919153d567aa8e089c0f44dc7034b179cea2c5a790ce751e413c7e73a8f1e9bb72a1c6ed4dd9939a376278ece751e39)) (q (ReplayFast.packedGroup 6 0x451469d4f0397b22dbc53d8a5b1cb945165f888590cf6281c5ec8ab512ba3fac5818451146633846e58d7f16462ef434e8c989d970024765867b163e3ea46858d1118d6314c5188bb118b632942b38d3b15061cfc86e91451e462e445658a789a2325ac58f8d0b1f5224f437789c5099e31f46884dc79b8e433472e4b1f963e3c0c5c48b23170e2e0451e8a3f215e28c45e88c5918b53c0e58f8f031f522c1c5188fa3141a24f4186896b137a35dc2558c2714022f648548d2b0012275c4ea8a1514262ec46258c6d1eaa294c57d8f6318aa2b2c8af8f0106be3aaa7d1cc4f0ace329462d4b079a362f446794b1f963e2f446794b1f9e063d9c68d4f039f523c0c7ba8fa89e073c0c6938d0b18d6314c58f800919f2281c5188bd912ba2c1c33d8ad9156a34ec7d14b079fd6316c6528567189e34ec8ab8adf17b22e5c5788ca71a7e116c88b8d18a2af2a047c04fa398b6159c6524c6b927a127c6358a33215e150c7d14c6b940e41cc6c58363215d349e59189fd9a1624f467090af193e46ac8d18597058627f41b28d271c4e25aa781ca13142a28447818b2318d632942b38c4f22ae3d546294c6b98b628c27aacc4b14a6315400e80bd029e3d528abc49f22ad3c0e5188f031a762a04635800919f2299a781c567194a316a635cb891a55455e2f58ffb1b45344651a8a071a22362c8578c6b22ad2e8e52d8a59170e4384537867b17463972518cd3d12d62f7c5189151180e2e1c7818f6b160e2c8c69e896b146245446038ccd1c063f041628d569e073ea47818d1b14de2e8c7c74f0392d630347728c6e960f34f44b58a3122a2301c5ef8b070476346c3688f0321c12c1e51883751a7a25ac8a88c07170e133c6ac899f16363b946ca8b07177a43326c1c3750bd640e46c190af145a225c57c4a319a7a28c44b58b25201d28c66038b8714623e3c0b98f190cf625ac84c8b2913862b845918f6b06ea3b2469e8bdf12d640c45968b25137226dc5948c07160e2e1c7e08a6f1a560b1468d899f21223d9c58d90cd177a07a46c78c81175e16dc11a900d17c140c669e8bdf12d63dac5558fab2062301c5c38d2b0cf6267c58d8d89177a10a42f58e711ea6433462986d115123e3c84c8d1b230a336c4e19091025232026c4cd3d2062301c5c38d2b0cf63dac7d58ad31b12335c7f54ec99f52338464f8b0321fa2b646c4500f95c22c8c80790311f5128c65708b2312d6276c6378a3113b631bc69e8bdf12d6301c7e08d2b14de0b144cf8d1b163626f460690a91ece43348488fa903d23204636900d1cf128c65928b53077633c2570cd3d17be2e245708a3115c22a345c48ba51dda34ac53f800919f2299a518cc071a5629bc4cf8d1b16363d9c16490cc95c32e244b58d3d1f1e42644e18b291c4e2eb433f8bd9172e2b14603900f1f52380c7f3cad31fcd2b165ec8b9713822e240b98f19133e2c647608d3d17be2e8c66d8d1b1ece0b2456284511ea62b826c4cf6b1f562afc663896b15be2e6c5eb82c315f2225c6298ed91f7a2ad46c450319ed63eac569896b16a60eec6d48cf11a2e31bc66989c30112389c629833b1c1e33e460c90211c0a39e412f8c6d20623faa807c96b22a22c947b58d0b127a403c7b58b8912d6342c5188a4314663fac24b8dc1001233e47648feb140e34f45ef895d184e329c1868d1b204234cc89d875d1cf22a845358cf715e128c658190af15b20e4c7d18c531a5619ec7de9043050e106c6c4500f96460eec8d18ce1215d362684c8e79138631b419d8e26a04334f45ef8d1b150234ca898cb2d22612cd661e869d08b62e5c7018a6319863faa898c3eb1771380e2588bd89f8b26f45988179146a3f127c5c96b137a2d145c58b891f162d144b589bd1c0644c459a90209c072e247da8b4512d628148b68c5b1c0633a45928f4b1a2e31bc86490651a7e2f646c48d3a9f173ea47c58d3922622cd48104f8b9ece2f0c4b589bd140a2e847c58d3d1dda301c546900f164a456c68b8da92192426451a8a33146238c43f68db8966b0ed42b8906a9ecf25ac6298f67166a27ec5c48d39153a45924fdc9fb17b145968b28a87179545967c58c6e93f73d9c4fd8fa922ca2cd456b896b172e12c46c48efb058a14cc4238efd1d7a2c640398db11b5e1d445ee916d1bde3f048c38ce918da42a469f4efb89622b5c6ab4b3598a630ec244896b212a2c247b389bd140a2f4459a8ca5162a159c1888a9d1eda18bc6c28c4f0f7223fc69f8af1222e047c30a815b216e3bea59acc5b153a407277dc7871b7930ee4eb8c3aa03b3dac6378c3b957e3d7c6a85165a2ca314c61d83051a76159c652896b137a407454e8c5b18dd30ee8b28d3b0ace329461d89fb1f523d9c629896b137a28147eb8a9d1e9a31bc7b68c2f18063bec4b589bd140a12246c24efb99d23f0453b8bd8a2cb314c8b28a0512d6314c4468f4d137a3f5c63e91a513f63ea47b38efb166a3f0453b8bd8966b2f447b64efb92d6314c44691a5137a3f5c6378fb518b529de00281db172e12c45698a771df533ee099919d17b13626258902d0a6636224fdc96b18a62f244fd912319f6194c54e89bd1fae3ed462d8c6e99f7314c4fd896b140a194c7a68bc9224633ec54e89bd1fae3d9c7558f67166a2e5c5ec4b359556314c4fd8363095a42bc685896b140a194c7a68bc92246) (ReplayFast.packedGroup 6 0x44b46b44ff19b3a44cc80887af1d9a3c241e48d5319f239e4546909916ca44e47f489eb17ba3fc48c34fe99a7a2f7c68d8e791ed6342c1cb908f195144e60949138a26739e46ce8c4f0ace34f45ef91331cf2313c6ce8a8d213225ac8b6912919d144ce68d913302b62a3484c896b1fd2314c6578397199625ac54690991fd2056c24083c91ed63edc84e89e31fe227ac30a8d1f1106310c71d8ca919c63fb2665d13b1996304c5ee513399d245b27f8cff118c136766278cd31b3a34f45ef8d1b12d645b48998ce8971b2be469e8bdf1a362e348bac41f22ea353479cc021215d2e36674916c9b3b3e3c6ce8b67174a2e3452d8d3d174229fc773901f22d61a0c4d1800f037633e45df8f3916363afc62390391b3a3e3c773800f16322c6c4d18e5b0d063a3461c8a5b19f245ac79c8ba5174234f480f875d0da22d9c5c68c7d13a22e2c5e78df914e204cc1648f0b15be2e5478a8ca11cc23d9454f857b159e2b424e8cc7d1b3a3e3c77381bb188e2e945d08d3d203e2efc5f686830eba1b4453f8b8d19a627446278e6f1a1e3efc1cb8bb5189e334c7c78d9d0da21d745d28ba11a7a407c63e8e6f1a1e45ac2b38af917ba461c6098a0313d2277c84a802122e12ed64f58caf176a25ac4e28a37069e30945d983cf19523bd47044bb59b6a2dbc5698aa91f4a32a40578513050a21447748baf05ca2c7c5da50399cf20ec439f88e31f2240e463b8e951d3e29147c88bf31d2230e43ae86d112d63dac69883971aaa2cb47438a7314e225046a18d9114e62dbc2e88ac721ce141c8514d919b223e745fc850710fe398454f8aa50af621145778c569f3b439c5d68f9d094e22447364e959bda2b5c7024c779f1e3b9c34186d10eba268c0078b1b207206ec63b8bb11f1e2e3453f8ee70d06268c0dd8ba5174234f480f83b11f22238c39f8c47001e3af458d8bbf17da45ac3ae86d116ce25ac7b58e9f148a3a548888c6b072e355419d8b2d1f3a10a427e8e6c9d2b3a5c74a8bf31cc63f7c2ca84a51dbe2b6c53989411b5a3cc46dd8b791dfa00646fb8f0f1c453b7e6b08e991b5a24243b58d6498ef382463b8c7b14e635ac2e88a1d1ec931de70e90b9219e398a62bcdf315613a1e70e8d611cc623c45da8fdea0733e3c5c68a7f1dce268c0dd916b16ce2e2c81c8a9f21462e5c50e8f64a0733e3c5c68fdf143a3d92635cd0b1f5231ac6294f918cb23a7c0cc8e631fbf2dbc56d8aa8a2e342bc6574fbf98a64074674916c9a1f3b9c63e81bb188e2e945d08d3d203e3dac07782871a1e0e5c7f5825f1c0238147058ccd1c11343e7c9896a9cdf25ac4e28bbf1ed639bc6878a071f7e45c47ef839701de3e42687c96b138a2efc7b58af51a1e342c1cb903901de0a1c7c88bdb14722eca737c96b138a2efc5d08f6b1cde3dac7df8397146a281c4b58bbf13623a1c4f5902b18ae42ba743ce8718ee0b442308edf1ff63dac7df839712d603bc1438d551f222cb47be8ca318ae29027fdccaf0b223fec6c68a231b153a1e51a89c51d0e31242c88f9121ea32ba737caf51a1e342c579839720722f0c07782871aaa3e445ed8b2d1a9e39bc2388061211540e66878af315ea32bc81c9009010a355262bc9df19d245b27dfca07177e342c591902b160642bc14385970726450c6294fdf905e3f7c7fc831b1ff639b258fc9411a8537b66f68abd178a0412698cd0b16462c0c705902b15e92cde4178fde9627380c5894a47a30e2f7281ccaf51a1e32bc579903917b536766698d3d180e2f746759186a1cf15b48738c2c95f32d448ae4ecb9d9625aa5a6c375169a0f940188af91b3a291c59b8d31215d3b2e7658a1b17b13b2e5188c5b1d962cf47ff8b1f17b22b4c7df8b45194a159c6278bb11a76315c69d8b1f17b2426c7818efa98af2c8c5a68b151fb6002433d8c19201a2bc462b911b15993efe5a28ca50ace313c58f8bbd17b23efc8688b229d9728c462d8ca50ace313c7658b8916463efc5188c5b194a159c71b8d3b1d962e0458a8b8916462e1c6278c4b17a22c7c1ba83e5006236748818af9166e2d045ac8c6d1a6231d485781831a1631647208f7318a6158c6d48af1063e08d46cc4e379462316c7658b89164632942b38c4f1f7e38da765cecb14362f62765ca3118b632942b38c4f163e3b2c58a909b16460dd47df83e51b3a2cdc4e68a3118b632942b38c4f1d96426c5918fbf1c6d273669d803118ea2ea40c18f191c8200242b18c191399426e58f8bd915a62dbc4e08bb11556380c5cb909b19aa3fac8a28e5521463bf47a48d6d10ca2e4a84dcbd9172e380c5698b6f155634ec66a8efb1fd614cc60c909b14f6428c6048a851f6145163dd84d71b5e36c43a88caa9adb35b477e4ecb9d962c7c5ec8ad31462316c6528567189e3efc8a28a3118b632942b38c4f1f7e38da8a2cd3b1fb6002433d8c19201a2bc462b843d15993b2e5918bd9163e380c7ed8cb11d953c0e1628cb11fb52b3666b8c53156a3faa71bc4cf06ea3ffc5a08e369f7f312c5d88fbe9d972b4c1628d56963f28c462d8fa9163e3b2c5c48b231702342c49e8bb1194a2c542b383e5189e312c6888fbf803a17ac62a8fbf18a5344657c91a30cbe42ba765cd2b1d9634445188bd915b634ec5664ecb8cf62aac7658f031f522c7c6858d1118d6314c4b5893d14622ec462d8ca50ace)))) (q (q (q (ReplayFast.packedGroup 6 0x35ac6328dd49ae728d48d590ae975f312c5d7811f0ee22bc462a80af10a202046b985451dd133667b58d9d18960e5c68590991a7a2f7c7c78cd919f2286c68d8c651ece433c3c1815b12d62ca44e18e871b7e2eb47134e879ed6367462583971a1634f45ef8f8f19b233e450d8d1b18ca3d9c867878302b63a1c18191390ba238ac7b451399ed6367462583971a1634f45ef8f8f19b233e450d8d1b18ca3d9c86787830902056c74388831aa63b3455f8cc71e120f2489c8cb915e236f43bb8baf0ee23a1462a8bc111be3a7402b8bd69b7f341c6df87c5023e2bd404f8af09ed3341c6df89eb178a1f1408f8af515e23da464f4a1b8ada10dc6f34cd99f1e3dac6ce8c4b072e342c69e8bdf0f5e33643d78f8f2132286c7b58d9d18960e5c6858d3d17be25ac6499011180e27bc4f591591ed6367462583971a163e3c64989ef13d620dc13c87af0ada2d940078c7b1fae2f143e28cb915ea308c7a18c6c9faf324c5b2800f18f615b45fc8e57106e09e44b590991652367462583971ed63f5c56d85d11502459c6118d071ad62c0c6368bbd023e09545dc8ab1001621127ebcf8f19262d940dd8c471ed6367462583971a1627bc4f58bdd22da3f5c5218ce11fd62bd412f8e00a2b3346c8ac918b22b533664d182cf1d0e3d9c68d856d086e379a743cf8f2022433c2b684371bcd433e69e8c0712d6426450d8bdf1a3645648ad8bad231627ac331845b1a0d27be34686550a9e2af45cb866308b633d46d78b851b9611442958caa992725ac84c8b2913863dac6ce8c4b072e34f45ef8c531ece346c5b28bed192634f45ef8d9d18960e5c84c8f671a361ebc629856d1f1e2d940dd8683086e3dac685896b090235845bd90b9109a18544f58aff17ba45b44f78a811d0e433a649cc0701122c3c7188b03177e2b645cd8f3c99d73d9c68d4fd79ed6367462583971a1625ac8578b0313be2b6485089ee99732f1433187c513d62bd4670916d215e277c8d58ce9146a34ea7a1cf6b1a1634f47a190af0b2e468c696881d180e40446294dd595f6234c6ea50b392d645445928ba5166234f45ef8d1b1dda42cc4de8f4b1a2e42a47f18a8d0cfe31bc71890c714aa32e40df4ff7940e25747fb506592d63d2c8328c6ea34b25ac4e291a5111a3f5c63751339a7a301c8998ceb19a542d61da841f18dd3676627856712d63674546909913862ca485a8c9319b22ef48948bdd230e389c7db896b151a42645948d3d04363e5c84e8a47180d3ede6298caf072e313c2b3896b22663e846098fb718c237ec09986151aaa0cec7044a479f42304a6fdcdfb13d544a669e8bdf1a362f748c391291b3a2a3484c8d3d230e0ed4649896b153a32bc5238c0719b2270c6278f070c2a43b457c89ea99b325ac6ce8a8d2132270c69e8bdf19b238246f590b51b3a33647048c4f18fa3ff44e58ce922d937ae68d8ee51e0e2f7266ccc93216a36746278cd90ada37ac58e8d3d180e25ac54690991652270c4ee8a031f5a44cc5a7913f1e423534657842f1ebe3d8465a8fd0963b33a48b64deb8ada10dc68f8b1d1bd5336669e8bdf1a36291c603815b12d6367454690991a7a2f7c68d8c93216a313c54e8caf1efe318466c8cb515f22bca66cc96b1b3a2a3484c89c317ba461c1da90ec992742d46ce83c91926120466c815b0f06404418188831da63b5470e901917060c1c1888e9d174e31142288f2f196a465a80ccd3d17be367464990b519b21e0c7fe8d1b151a4264627856720322f7266ccd9d1926120466c83c9216a2a3484c8c4f0ace34f45ef8bdd1d223674546896b2132270c66c90b519262f7469e8bdf1f423c1c68d4e91a032346c54086d11ffa408416482f903d21a0c4d1800f037633e47488e5517f22c6c5bd8e97157a25d45c88e9901522ac464a8bfb005a45e47d94e979d2e398c7988adb156a3f7c7d98f91094a1144710517980ae3a72649ccd91b3a313c6498d3d17be301c5238d1b216a15b48bc8d3d17be301c5238d1b12d6268c85a8bb11a7a301c6ce8a8d21322ca44ee8f6b17ba461c5018fad22662d3c82f8da91a162ea48788e58992738244e58ce922d9272e69e8c07151a42644ee896b1396280c7d6836d20bd291e4b58b09148d33666278cd919d245b266ccd9d151a426485a896b1a7a2f7c66c8a8d213234f45ef896b19262a3484c918312d5324e7048c9308b625ac54690991652270c4ee84370ada37ac60a800f1636347c7d68e31177e3712649cef71a3533668948d1b19b2460c7044ff3872e3154591837522bd3366540843712d62a3484c8b291386277469e8f6b0ada37ac66c86831346003c7498be91636308c8088c071f5a38c48058ff3038635541cb8d0b1646324c57a8e0b1a4944a64b58d9d151a44a484c50b592d6367454690991cf242d48c18e08a16b39e46ce8c4f216a3fa469e8bdf1b3a2a3484c8e7912d642d460390651a3615b41e489dd1ed644ec3418e9117e63c2489c8bdd230e3eb48998fe51a163fc27f4ca8d213234f46039005195e44cc674916c9fe30e5c65451339a7a301c4b58a8d21322ca44e189dd169e3eb4501913f1a9a42ba85acd9d079239e46278a8d216a34f45ef896b0902056c899878320221ebc0b68883163633e460c8ecd1aa638747848ff117162d9489c8d1b1fd2423c7e28ca915ea0e5c7018faf1c3e) (ReplayFast.packedGroup 6 0x27aa504ca0919d245b285acd9d18960e5c7b58d0b1a7a2f7c8cf8d1b19b242d44f59189141233645be8d3f12d640747b58d9d18960e5c6858af923123bdc8ba8c6e988f2ca471350b59ed6367462583971a1642d457a8eef9ed63eac61e8b2aa16b407469e8bdf233e346c66c8b7d1a7e25ac4e28a0d02f236148b690b519d1467e6ce8c4b072e40747b58d0b233e2bd45ec8a350da229647778c47105e2bc41518de71346003c67c8b1b0a9e281c4ae8d7f1a3e342c5218ce1187e3faa68fd0af1606165c5cd8ed913d63e3c1648d1e987f210461f89ea988f36746258397203a3dac685919f1fee2bd26e3d01d146a33645be8d3f1b3a312c1cb8f6b1a16362c52890af039a33a48b64eef978a18b44f58b8b172e0b246d7800509ae3bbc6218dc6a33f28648cf8cf90a9e06ec62386831d1e003c6ce8c4b072e1b4466c8bd913822b4c7028c9d0da22b4c6918ac7233e06ec6238e0513463b6412f8fea993b3e3c2408437193a3e94557881b1d852df680e8f6b1b3a312c1cb8d0b1a7a2f7c4b584cf16fa346c6c18d9d18960e5c80e8d3d17be2df468d8bd91ed625ac6858fd31eea40727e9caf5210604cc6368b2d1fa5360e4f58d8318a63b9c62583971ed6342c4b584cf13d6360c6298bd9199a2ef40f48bbb18da3fcc59691311a9e2c0c5df90ed0da2467c6918bed158e3cf2876c6ef15e93b9e8cf800f1636347c7738f8e9b070f3c6c15083a33a1a340028cf91886420a5bed01d12d62714772823b18de2814605501d9a7a2f7c80e8d1b1b3a312c1cb8f6719b22df46a2896b137a34ec7b58d0b17b245b467490b51fc643b457a8af91cd627aa80eccd916fa35146ce86d10eba40747738f8f21ea07a468f87af19f2379a87ac96b1b3a33645be8d45203a3b9c84c8b29138631b419d8e269dcf2e843ae86d1174a3dac62583971a1625ac69e8ee7203e43d40078bbf050e31b458d8b03165a0cec5dc8bbd085237e45c589eaa03b36745be8d3b18960e5c629901d1ed63674625839719b22df46a28c6b18a61b4469d8d0b151a120484c8aff12d62ca44e1833b1c4d2bfe6368aff16d22e2c69b8cfa95ff27ac57f8ce922d940766698c3b19d245b2844cd6320892df666c8d9d16fa34fc7b58c4b072e342c69e8bdf2112276c5b38a8318de407439f8f351e8a2c6c4d18ee71a3632e44f582c91f16433280ed08913b633646ce8b7d1a7e312c1cb8c53203a33a48b64cb9940a3dac6ce8c4b072e342c57c8cb922d9422666c8d9d16fa34fc7b58c4b072e342c69e8bdf12d63e3c84c89c3211225ac84c8b291f1e0f242408cd91b3a3dac62583971a1634f45ef8ffd19b236745be8d3f1ed6312c1cb8d0b157e370c5de82c903d227ac6368af916ba45b46fd8b009b87367484c8f8f07921204625839712d6370c7c79099090233646ce8b7d1a7e2c6c6b08a6d1b3a25ac84c89c3140a3e3c0948af10eee376c85a915c94db25ac4e18b291c4e2eb453683c91d9a2efc71890b519d245b26e1c0bb098a07f46e1841b1fd6015c7094dc39b8643040948ab0a1832ca44e190c11c4d3ff668d86d11ffa45ec5de82c903d2268c00789eb18da2c6c5ae90b92322003c75f8bad17b22b6c5938ded1dfd46468c88cb316062efc882508998a63d9c68d8ffd21122bfc674916ca11327ac0998c6d2112086c674916c9bf737ec6744ecd9b86153c2368ec51d9a354c6ee8c950e9a315a5becc4b072e25ac5be8ba51ed6312c1cb8d0b1a7a2f7c4b58d2713b631bc5418b671ed6312c1cb8d0b1a7a2f7c4b5873f1ba63d1416289a31dce346c4de9091181a2bc48068af49a4f31ac7b38d1b203e1b445898bbf11c627ac636842916ba2cb419d8cb296fb3e3c84c89c316fa349c854909118da2bc45b484f303d204a48a68bd89a4f0f242408f6b1a1634f45ef8d1b0da23ff48bd82c9001e06ec6938b1b188e2bd485c8ced164e34345724b7d879212047b583971a7a2f7c6358f6715ae346c3688a8116fa305c4d1800f03762c6c6238b7b1cbe19647024cd99b3a312c1cb8cd917b132e68ba8ce8944334f45ef8d1b12d6301c776915b151a288452a500998a640246364d039a0642ba66cccd91ed6367462583971a1632e45d789eb172e38546b98cd91b3a312c1cb8cb91ed6342c5b58baf13d62e5c70a856d1346003c8168b1b1a7636ec899915c9b772d9c5c586151b7538565468d3d17be346c7768f671f16056c5b387831b7638546d74baf93b631bc5468f6b18960e5c6858d3d17be2ebc4ed8c6f1ed6312c1cb8d0b12ba33848578b03193e23ec161859723462e6c7278d19205e325a68ccbbd1782112c3658c5518a62bc43b882871a3208d46e1854f1d9a354c7848df4975f2bd45698baf14863fac12f8d69058a211c6218bed18f635cc68d8eed1ece056c60087831db52ebe68590af160623ec2a182c3175e2e6c5698ed90a66293a5d7cc530bb2225c7274d7394fe44f265ccb6b19b2276c6378f6b1b3a312c1cb8d0b0cc61f145648cb913d62bd44ae8ce1215e2c0c64f88fb0586165c8d183b11c9e2ef48ca8bc108961ab46e18c5296d733647b58d9d18960e5c6858b6b1f0a25aa5b5cc6d16d62f1433187c513d62bd46708d7296d7234c5b58c4b072e276c6378baf151a34f45ef8dd511a615b453f8d6b07e62fb489e4dd59a363bb47b3815b01de)) (q (ReplayFast.packedGroup 6 0x159c7048fd91502389c5ee8bad067635548cf896b22a20e5c6258c4f0ace29ac6a48a810eba002467c8de8a33f467c82481bb18262fc45a58d499a923d1c0b983971896313c2b38bf7209a2e246098dd906be0eec6a189eb21e232ba6ecc96b164a37644ce8d4321e232bc5a689ea9a9323ac5894a6b94d229ac5408f4702e61d745a28b4b17ee304c4cf83371a92351c74e8d4b15d62dc47d985df173a2b748528b9d15ba3c8c87150a59e4609e441b90a49e6725ac69e8a6f180e1d74867839718963ccc2b68e091fb232f47a38b4514fe1d74695800919f237a265eca7f197a35548208cf91bd13cce53f8f47233e06ec67c8bf11e6629fc573919e9e673ccc5bb8d2a95cf06ec5f889a314fe3d1c5558d2b1e2e3cb45ba84a51cca2b9c554502b995e27ac81590ae94df3d1c5c38a6f0da23d1c7c78d5d001233e489d50cf9e8e34f48678c07174634f45ef8d1b141a25ac4de8f471a7a433c603913314623614329809f18a6406c6678cd31c12336c0948af0a19f44cc7b58f471a7a2f7c4b58ba5164a433c8128f47200a314c8678ba1204206ec5f88d2b168a2f8c4b58b25226636a45de817317ce3e3a812cd1b137a456c5108eed20362f64546902518de2b6c52a867b1c62462c5198bbf196d40167b58d0b1e8e34f45ef896b1e9a346c8028b4517122c4c04689eaa00b433c5408f471a56002467c875d1bd13d3650686531e99433e69e8bdf219e3d9c68d8c53200a367453f8f470eba28c45558d451eb215b46f289a303762fc478b8d2b094a453a802d0cf18a625ac59291331e8e3dac7c7909902e633fc4e190051c620b1c587867b1cf23d645df8c6d20e22c0a867cba51e8e28c47b58d0b1a7a2f7c8678c8f14f23d1a647cf47226628c46478a9914fe467c2b68d9d1a892a667a3896b164a3e3c84c89c31c622efc54c4c8fa1862fc433d8f471ed62afc4b58b252266331c69e8bdf1fd62f5c5218ad91f7a323c53f828715fa3cda647cf8f2132270c7188bbf196e3d24316859716f234b46368c8f192e3bcc0b99001225634046338d1b17de0022867cd1b1dda41945ec8a8d1a8a383c63290cea1873d1c5558f2d1e2e40946958feb094a3e3c5ba8b7715b229fc14390c2a2673d1c5188d3d17be44cc5488d451582345c8d28d1b18a61d742b68a791bcd2b068998f4714622a446a28d3d17be301c6678f671a361d747a390e1001233e45604a7999f2383c5ec4ccf82b63d1c3c18d59199e39c2548cf471a7a2f7c4b58a911e8e29e460d8d3d22662f7c53c8d1b15021d748118ad91a7a434c6038a81175a2fe454a8bad076246545ec4a95a1320224629841b0d25408e4d18de898373fac24b8be295232a447a38ba117c6408424b817319f23fac7c78c1b16f2408a548cd1b137a456c7b38c07188e42645b38a830e7e40f28d2c0f323492f8e7a38f1717c64082869ca810eba3d1c36890d3233e2a4424b89a31f1e3e547f54a799e8e3dac69e8d171ece301c5c38d2b0cf629e47a38b871a56267c58d8fc108da25ac16490cd1b9639c47c78a9502b62b146e48b69190d29e65ec8adb156a29e2899cd3d17be44cc68d896b138a3abc7e28a0f18dd44ce69e9133180e2e8c7a351339a7a2f7c68b8d1b1b3b3d1c4b58a311ed6342c7c28bd90eba340c6298e0f19f237a489d8aa714fe15b45348f8f1c1205cc8128c6d0cf60cdc7de8e9d19b311447f54f479e8e33647b58d9d18960e5c6859133203a34fc674916ca03b36746258397203a314c7b58d0b1e8e44cc4b58d3d180e2c945ef915113fa34f47a38c0712d645446ce8c4b072e40746298f6b1a1644cc5ef90b32192346c65e8c6d0d3a3a9c5409035204e3e3a753cea722d927f64f583bb16a627f45ec8cf121922bd46698d1b086e45b46748d3b164e45ea65ec96b164a1d3c19d8cf11c4e270c63750c992d62c9468b8a05219142ce6ce8c4b072e40746298f6b1a7a3d1c603896b22a2342c8998bdf168a42cc69e8f47180e2d2c5a28d9d18960e5c80e8c531ed625ac8a88d0b22662e8465e8abd172e41f469e8f47180e2d2c5a28d9d18960e5c80e8c531ed6342c8998d3921a22f7459a8c12a0fb2bd449e90df20fa45b46748d3b206a40847c789a30e7e392a83ecba11b5e1a340028cf9196241f48108d3a997b36746258bd9072d42ce68d90b32152345c6748bd918da3f8c69d8af51c0632f280ecf6b1b3a312c1cb8d0b1e8e44cc69e8c0719b22f0c80e916d19d234fc69d88eb18d62c4c5a28b5313d62f647018ad7172e3bec86885331b4e211a589c96b164a36a467891a5811231ba80ecf6b1b3a312c1cb8d0b1e8e44cc69e8c0719b225ac8a88d3f19d245b28cfc75d1bc93d1e6ce8c4b072e3dac7d58d0b1e8e27ac5cb8b8b143a467c629901d19b234f45ef91a51a361b446818af515a6380c589908318a229dc5b48b67148a3a8c621914b1f1e41848a250838da2367462583971ed63eac6858f4713d62e5c5c58a1d19b234f45ef8bc915a6380c589908318a229dc0998a451886452c89091449a071644503895d1a0628d42c890729e8f367480e8c4b072e467c6298f6b1e8e342c8578cd916fa34fc4ef915ca33f367462583971ed6342c80e8d3d17be467c68d8cd916fa34fc4b58a091dee42d469e8bdf233e346c80e81791b8d3bde57a916d19d23bdc6378b8d1dde) (ReplayFast.packedGroup 6 0x2a0459185eb085e356c7b791a718da446c7b98b051f023ee47ad916b1ccd38965818ebb19da3ea25acc5eb16b22c0275dca03127a25746d84e6799f23a6a5a7ca8114cd2d263e08c5c967b3b2c75e8fb517a23be45ec8ca50ace34ec56d8c4f14062d1459e8b5116922d3c5918b151df63ea4891893d12ba314c733895d17b22e5c7658fb5194a159c69d8adb189e280c164896b1d762ad47f58ca7022219245788d2f0fc2210458c8e249d770b245ec8b9715b6135c6978daf02220aac5648feb08362f4c79f8ebb1e4631b44e4833b1c4d399e7b98e671a1636c458190af156a1f044d18c0f061a1d8c68d915715e136c60e68a331afd3af662d8b8695972e1c5ec8ad31d96380c5658b87172e2ec46298533108e3bf475e8b19175a316c7da8ca5140642542b38b15189e34ec5c28a6300e636bc6d88e6518da2ef43a88a43208637bc5df8f5d1f323c046854acb9df634ec2b38ca518b53c0684b8a8d821642ba891cfa9224624f44ae849f181d3c665c481731e32267c58c867b2086396c5468b951b5e3c040378acb08b6459c6b14a5994b2296c7084bdf822234ba69ecadb1a0a33547f54c2f985e2e1e4b58b871a7a2f7c5988d1b153a31bc4de8cfc96632cc4368913b16623d1c0dd8bf121c12e1e5988f47170e06ec5f890e0970f2e1c59886d122752e1e7a38b31170e29bc69e8bdf12d63dac68d90991f1e39e41cb8d0b1462314c7d48d591f82333c4cf82c51c122c6c8668bbd03d231b47a48cdf226233b46a24f499e8e2cc46ac867b1fd62b641438f4917362f6273ccd3d17be346c84c8f8f1e8e2cc45c38a6f189639e46258d3d17be346c84c8cd3224e311c81f8f471662056c4b58b8719923e4a893ce09140a449a73cce79226a42647c78c4b1cf22a0c7a3896b16622e1c8548d5521ba4104471816d1d8a433487981e91efd44d6704815b226a32bc57a8ad719ae2d9c1d88e6516623d1c5c3867b1a552d9e7a38b3115062d9c81e5131801644c281fcb311a7a2f7c68d90991f1e25ac81f8f851aa9311e7a38b31170e0c0c5f88d2aa13325ac5469099188e3b947c28c06988f25ac4de8f4716622a3484c8c47175a12045378d5d19b6267c6588b1b21022cc47a38d5d0012306466d896b137a29bc5189091072e32a462581291cf232bc8068af4a103301c0db9081148633641cb8c4b1c12056c8088cd1195e2bdc57a8ad31dc542065988f471aba267c58d800912d626f45469099188e2eb42408a6f215206dc840896b1e8e2cc48548d5d133e2c6c33d8f6b1ece2c0c5ec901115b22ad46a25081872e312c704815b202233446578af715ea2b4c3e28f00980f2cc47a38cdb180e42045218cd9072d301e5988f471aba267c58d867b1ed642041cb8f671606404456c8fbd180d336666c8f66980f31b4704508196623d1c6258d551c12056c8404b3194de25ac5988d3d17be301c5928a7f2132270c68b8d3d180e29bc7a3896b14d23d1457a89eb171234ac0048cf918322b9c5338aa71e9615b47ec8d571896380c1cb4d179a36345c8ad8a0520ca38c454e8d851bb629545108777149a3c1431081bf0aaa42a48634f459ed6342c1cb8c4b14fe3e3c69e8c0712d63d2c7a2856d1fb129a653f8f8f086e3d1c69e8c0712d629a469e8c0716a602345894a699e9615b45348a0f15ce3f640b98c4b072e28c46298d4521863e1433d833714ce31b474e8aa71f7a33627a2ca0f15cf2a045334a0f9e8e06ec5f8817319fd3d2e53f8f8f1e8e44ec0dd8bf102e633fa53fcd3d17be29fc4ed8c6f12d634f47a58c0694ff346c53f8f47141e29fc5bb8a6714fe268c5738f44941f34ac0048cf914cd29be5378a0f151a3bb47a390cf072e312c4b58d3d17be29bc68d8a0f13b631bc6068e0902b63f1460590f7147628345248d59133e2c6c7388dbb0f0640aa506ca3312d626f45988a0d16ae38fc6258d8d16ce2a0c81f8f451aaa2efc5b08e449b1b39e415a8d8ca1ef302c7e290cf072e312c69e8bdf14de346c50790f71816433c1cb8c4b12d634f45ef8a6f1a36283c4ed8c6f181a38240ad8f471ab2267c58d8e711b761e0c65789eb0b2e42ba87bd0f7219e0e5c625896b1a7a2f7c5378d1b141e276c6378c0d1c12056c7a38b87226a1e0c73c8e711ff230dc3d78ca9178a319408f8dbca1ef32bc8578a4521ee3e5473250f7941a39e41c98a351b1b05e46c64c0b941e276c6378d3d17be29bc68d8a0d12d626f43298c0a9f8b3d1c5c3867b1a55283e84c8a0f1a7a2f7c5378d1b219e0e5c625896b1f8a3e3c4b58d3d17be29bc68d89bd219e0e5c6258f4721ee25ac84c8b291f1e34f45ef8a6f1a3628344de90cf072e312c7a38ba51a2e456c7a68a2114aa3f8c7188ddb231628045198e09177e1ddc65481731e2e19ec65190431cca2f6c4888cad14ba116c7c18dcb0a2a153c42c8e2b1da13e0e52e845b1b963e0c42c81991c562b0a651c9eb194632bc55a8db4a1ef301c5c384811aba336c4cf8b1b21ee38248549091061a35546548b69058237246a18bbd127a457a7e2cfc51cf143de7c78f471aba267c58d8d3d17be29bc68d896b21322a74867815b202243dc6578bbd0c2a25544f58d430c5a02f46884a6f94de15b47a38f331f1e05cc89d81bb17e233fa537c96b1e6642644e18f8f1a7a29bc6038b251e8e433c1cb8c4b189e))) (q (q (ReplayFast.packedGroup 6 0x2e5c56d85d108b6463a8a1ca350b221d4c8a18a231b1526be5cb89ae9893284450b8c489e373c6c75d8a3319212ec65d88ae7194a159c6278ebd22a2075457883cf18a629447d48ecb1f6a38047018bd91e722b4c7d282c50a6630645f68be91f7a2f4470d8b4f17e538065738ca50ace313c75e915103aa2bc45288fa91c0229447d48c1915f62b5c56a8bf31c352bee60c853317623af48a883cf18a63ef470d8bf315162f62700c5b71c012a2e57d8a8a97e72b9c6528567189e3af48a881d515e20f3c629884114a23ea438d81e517e614cc72b8f09046a35025d8cebd22a20f3c6298a511f522b9c6528567189e2ec463690fd199a3ce47018ff5148a3fac5ca8fa70a6630645e9914b17b13e9e5738ca50ace313c63690fd14a23ea479c8e031d7a33348a881d51f4e2bc27facae7194a159c6278c6d21fa2afc6638ff514a23ea479c8e031d7a3334685915103aa2bc48578bd719321c6c6ff4ff595ce32942b38c4f18da43f45738ca50ace313c6368ebd1fea45441e78c5314a23ea46668f391606380c5fe8bd31832355a87ecebd22a2104450a8a1112d6357c4e28b2d21f92ff679c8ae7194a159c6278c6d1d7a3fd45818b9514a23ea47018ccd22a207545788bb117fa14cc8a58bd8a2a32b9c7658fb5194a159c6278ebd22a2342c51c8b99215e447464591511e722e645818b95223a342c8578a3914a23ea47018ebd199a2b9c7658fb51e821a3460c8d569e833d046a84c8b98da22fc27e84591f32357c6458da31c52273c10d8a5701da3c745db89f913ee13547e189bb13b135465018d51234e042c78f8bd104363db25ccd1511e722b9c6528567189e28e475e8ff518da2e645218feb14a23ea47018ecb18aa211c58c8a631e2128e65288fa922a23ce47018ebd199a2afc5738ecb1f6a3d7c88e8a43147229247f58fab172e31542998c991dfa2eb40398c25138a25aa62acf3914a23ea47018ebd199a097c6ff4c9995ce32942b38c4f18da3ce45218feb14a23ea47018c4b108e2c6464c8bbd02fe33d44188c5499332b9c652856714862ec464c896aa23b314c8a88f39160629447d48e031f5644745d88a511f52454479c8e0316062e547d58a1d157e324475e8ccd187a31745ca869d1f7a20346d78cf50d5a1eec79f8b77170a32ac6468dcf0482373262ed14b0a66355a79ccd0b15ce3b2c7da8b231e723af45918ae71d963ed45aa8c5d1406299408c907898bb342c5918ae71d963ed45a88c5d215d3ce60c28f38a2a33af44b59151099e2f447b98bd914a23ea45738ca50ace3ab456b89d713aa313c7ae8fff1d7a25ac8a884cf17a23dcc77c8bd915ce32942b38ead1422275450a8c4f1ea229d47548c6d18a62bec5828dd09ebb2c8c5cb8f5d20d601cc6608c6c9ba313cc0f48dd118d237127ffcebd12d645442678bd11ee62f645288fa915ce32942b38ead15ae275c4ea8ecb1f6a313c6258fff1f0a36545978c6d177a2bec0398d8115f62f141ba8fcb16461a347a04d819b02053c2b18c5515e241ac591842f18a63dc41c08be90d5a3f22835ce0320d6463a528cb8715ce3b2c7da8ebd127a28d43778fc714a2362c0e690af1a1634744b54d959b2a289c6c950a98a66400c8a24ae798b62e1a75dca0716a2040c78e81831afd425684a8b149d7b2e1c5ec8ecb1d7a0b142998bed17d2316c5e88fb5194a159c6278d3b1d762d3c5c38ebd058a2f4475d8cf318b632942b38d3b17da3d9c5738d1a969f33cc4b589d51df22d3c68d8b0921523dcc63681e9160a3dc275dcb8717b23af462d8ca50ace34ec56d8ecb1f6a14cc55f8ebb15be290c78d8bcd18d62e1c55f8ecb1d7a316c7da8ebb15be3c6c65285671a7614cc822841b159531ae635841b196d3aee5c38abf17b23af462d8ca50ace34ec7658fb51832153c4238b1917623fac5818ebb1f522d647638adb194a159c4238b21172e380c77f807320522ef464c896a96b33aec7d48c5315963d7c5918b5116b13b1e7da8ebb1f5232942b38c4f1e223b1c5918b97166a2e145ef4ec79d8e2ef42148dc509e631b275ececb1d7a3ed465285671a762f447128ecb1d7a3ed45e88ef9194a159c69d8c4f17b22b7c5cd8efb14862b7c59e8ecb1d7a3ed45e88bd9194a159c69d8adb189e2f2449e912318a6106c5a48bd7190a25ac6798c0f02062ad459186ad21be3712607cbc92246314c4ae893d17b22b6c607830d1a362a045338ab513453bee7d48efb16463c6c55f8a13142a27545088a1712d633cc7a88d5b17b22b6c5938bfd1c0a2d3c5788bc71a36158c1548d709ab7314c7b385eb085e346c6ad91a715021d746368de90bbe2c145594e259fd638947f58ca50ace34ec6278ecb1f6a280c4b58f6f19da3ea449e895d194e2bc48bc8b0921523dcc8468c6d020607a45918c9b17b2281c4ae8adf194e2bc44208c4b127a372c0fe8b191aa62eb4564807319ea31b44188c55029e05fc6cb4d5390821f846e5854f1aa629f40fe8b19073a21643568a5b046a37cc5398d6515da3a7472e873f232935965cb8d651a5e129402b8b731cba2a0c8c65179846a21043f08cf31a362d3c3418bf31be629cc8bc89d719e6346c5a78cf912d63a6c63890410e7e407c6369137220d3dbe679896b13aa3be465285671a76313c7658fb517b22ec46298f67212a448c68d8b151df6) (ReplayFast.packedGroup 6 0x3c5c7968b7516ee12948628fe09f6b3ed408191471e2245ac7b949d79c163ea44b58ad7194a159c6278abf13ae27544ed8bd11eae2f547e38a351a3633ac6b78bf5023e3dcc5848fb517ce30a45de838d19ce31b24eace0b1f523f1c5918a3515ae2afc4ea89d717a23eec6798c2b0ada1a0c4d1800f03763a4c5f48c7b17e233fc7da81031e22451c7d08f6c99e7382c7d48abf17a23eec6798bd515ae32942b38c4f228233ac2408d1b0f0630046b78c43025211b46e551419c163ea44b58abf17aa2b5c6528567189e28d46798ceb1f763dcc68d8d6f1612047c0948fb5228230a433d8bf11cca21648bb51479c163ea47e38b2302062b5c6528567189e18b451a914718a634b46118c6c99ff05cc67f4abf95ae3f1c55f8f1b1f6a342c6528567189e2c8c3168a3517b22b6c6708b03215e165c6db91a3162a3b3c33d8ab51736314c2ef881d18d92b5e62d8b869c172f6451a8e0b15ae355c51a85d1205a382c4238c7b1a0d40b65c38e0b1f8e2c8c5ec902d168a2d4462d8d3b1f6940b65c3902d18a62f645de8e0b146a2b5c7e38b2318b632942b38c4f160228d45ec85d11c162b5c5a38efd0a66355a580cb0112fe341450a8a1112d6293c6cf8533151631b2816cb87205a2e1c1c68bd9146a17445de8e0b15ae3f1c5918c6d16ba2c346588b0118b634140108fb51aae14cc77e8b791a7940b66278567194a316a682ca351a0a2c0a658cb87146a2b5c7e38b23168a2d4462d8fb51aae0b146588d2a9f8f2e1c7e3902d1f6a316a816cb87176240b469f8567194a316a816d02d222e28644e08bd9172e2e22816d117146a40b45ec4b898cf62e247678dc122893f1e5c38fc71f52380c51a8bb118b632947f785670a6634fc8168bd89f8f2f645c38bb11f8e316c65285671a7e2f445e28bab146a26bc68590bf1e222e148c78b871f8e2f145e88bb118b632942b38d3f135e342c85f8abf146a314c61d8a031ebe3d5c30a8f671456346a4d7ca35205a268c4d78c2c9f8f2e1c51a8bb118b62f4465285671a7e445c7e38d0b17b240b44d789a3185b30b46754fc792ba2e1c5d58fc7217e2ec462d8ca50ace34fc51a8db11afe42bc5008bd90ba235440ad8c1e9aa32e1c5d88c5b194a159c69f9117146a35444d78c529e372c8c3168f1a9407280c58b821b167e3c7c80b8a8c99d733cc6754b9b9736441269dcd3d146b2e1c5d88a351a7e159c6528c5a946b2e1c51a8d0b18b632942b38d3b1c1e3a2c5918b89222e30bc7d48bd9172e340c571845b18a528d65c38c2f1f52316c65285671a7628d46278e0f1d162c8c5c4911712d62f644e28b9718922b8c005853b18d93a2e5c38e0f185e3ea43168c5b17a232942b38d3b146a3a2c8d58cf91a163fdc67981791a3615b489d4e0f970e30bc7d48e0f146a34ec2b38ca518b5383e5c38e0f170e30bc7d48a0717622b4c2b38d39189e34fc75d8b23222e2f645cb895d2286316c5e88c5308b62cdc5128cc71422285c4b58cf31a2a271468d8c490ada2eb489d8be51a0d331e55f8d0b198e42fc7fc8f1115e22e146d781a71dae21645e08ba902162f5c3f0811110823a825e0cdcb178221047278bd6966f3aec5918c2f1f52281c8a18c5308b625745cb9117166e3fdc6bf8af102f242fc685896b19e6271408f8d1b189230c46268bad154e3bf41674e0f9a76159c6528c5a9d7730bc7d4862d1d752b4e5c38ca518b546ae6178fa90c5a46ac56990ae9d1730bc7d4862d140e3a2c5ec85911c1e314a569cc2f19c23ea2617cb87185e34ec2b38ca518b530be5c38c2f16462f645698bb113be316c6528567189e34fc7058a4f12d614cc60c90a11c1e40224efcb8713be3ed462d49df985e2c8c4ef8a0316aa2f645908b8714ca2b4c5d88c4f1a7e382c6ab8533214231b45ae8b2d12d529962b38ca518b52c8655f8d0b164242bc532811920f12cb65088a15165a002c7034c2f97b230bc5558b8b1c06300c5d88abd172e2b4c53b8cb11656314c8ce8ad31c061a3460c8d56a33b467467d8bbd0c2a382469f8d45229631b48548fdb19d226cc4b54b2b955630f45954aab970e2ec45558d3f0ace329462d4aab9c062aac7018bc318a6116c4238b1919ea30642a78ec11db22f6455e90d7170a40a46558dcb0a563a6a555cd5715a62f625e1cb871db2380c5e18aab17b22b4c8448dff17b2097c7f58ad31c06358c5ec8ad3172e2f0c76c8e031dfe234c72d85331aad358e4238d569bff37fc6b1909518b542265c38bb11a7e159c6528c5a9cb7396c8444d63972e14cc4238c191cb6428458c8d6314c63cec7f54aab97b22e245558ed91c062f3455e8b6f172e2b4c7f38cd51fd6428c7ed8bf114b1428e85490a3208a21945564a5994b22e1c5918ad91d962e246048c5b194a159c69f91171e322f6276cced917b13d7e61d8f5f234e3db276cce0315a6355c5698b971db2314c7018bb10a66211c58c896b1c8e330c65290951f6a159c5c28c4f1a7e34ec6d790a1177a26cc6364cc398b62e1a723c2c51962391a76cce0317b22e5c5698c3d1db2116c34e8cc322963fac29990029db32e1c5698b971c062ec46d78b89170a316c65285671a7e293c2998ed9222e42548148c529db33b6473249b3801626cc4d8900b08b230ec5018f991abe44c484b8a15021638b2805c21b2015425684a8fb4a31f)) (q (ReplayFast.packedGroup 1 0x2e1c5d88a351a7e159c6528c5a946b28d44ea8a831c163ea47e38b23157e2b5c5e889d70ada44f434189a3001e06ec7498be918f62fc47da8a351a56) (ReplayFast.packedGroup 0 0x18962e1c6278567194a316a625cc4b072e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040181010000008000040480000000040400810400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040181010000008000040480000000040400810400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
  exact peel_all [8,34,40,47,58,66,103,106,114,135,160,168,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b20,b23,b29,b33,b51,b53,b57,b67,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
