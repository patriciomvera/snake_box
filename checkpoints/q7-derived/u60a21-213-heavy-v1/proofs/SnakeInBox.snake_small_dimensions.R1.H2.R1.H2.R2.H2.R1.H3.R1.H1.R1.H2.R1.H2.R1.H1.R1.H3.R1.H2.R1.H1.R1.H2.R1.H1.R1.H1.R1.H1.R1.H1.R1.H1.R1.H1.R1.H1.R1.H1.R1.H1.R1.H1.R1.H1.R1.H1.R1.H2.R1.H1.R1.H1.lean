import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 139105067032699)) (leaf 464718308107)) (.fork (leaf 134704738771141) (leaf 4522493))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 58039191)) (leaf 136901614280857)) (.fork (leaf 62127843385361) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 767577834835439091427274276902)) (leaf 454248047345)) (.fork (leaf 53008689) (leaf 39192829977))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 47832447000599)) (leaf 56351433)) (.fork (leaf 4342093) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4522453)) (leaf 58006419)) (.fork (leaf 647) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4292941)) (leaf 46440415236)) (.fork (leaf 55530505150469) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4407755)) (leaf 134705544077493)) (.fork (leaf 4432411) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 55024167)) (.fork (leaf 812149115899509316028228730888) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 66526963769429)) (leaf 965653078595662189055595044870)) (.fork (leaf 62125695672361) (leaf 4473289))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 120406926254107)) (leaf 25839664226311)) (.fork (leaf 101716972740661) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53331750395921)) (leaf 62128917192777)) (.fork (leaf 44535523123217) (leaf 4571551))) (.fork (.fork (leaf 4391269) (leaf 43488321625)) (.fork (leaf 4210967) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 87421577420827)) (leaf 53332555767885)) (.fork (leaf 48051224604) (leaf 54483429))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 53332287348761)) (leaf 4522389)) (.fork (leaf 871577492225609516479488393248) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4440501)) (leaf 4596271)) (.fork (leaf 110511187435657) (leaf 4587991))) (.fork (.fork (leaf 4424177) (leaf 139103053717709)) (.fork (leaf 457066963705) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 139103322218709)) (leaf 124808194449539)) (.fork (leaf 42334217707533) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 4325665) (leaf 140202699514015)) (leaf 473980461859)) (.fork (leaf 136901614297269) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 128107668906181)) (leaf 4342043)) (.fork (leaf 4407767) (leaf 451160662759))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 476799378221)) (.fork (leaf 4309265) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 970595771292620742025836265480)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1168683104938148213610415063128) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 56515293)) (leaf 4309293)) (.fork (leaf 37934560485379) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 58384737)) (leaf 42336097181701)) (.fork (leaf 1158785629363652716749034520660) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 118208171532423) (leaf 61029808365607)) (.fork (leaf 53331750395977) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 35738356146207)) (leaf 56171187)) (.fork (leaf 70927023349823) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 58384681) (leaf 1158785629363652716749034913876)) (leaf 136903762026697)) (.fork (leaf 935920755438411884356153589818) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 457335431929)) (leaf 48933703852103)) (.fork (leaf 31339638497305) (leaf 463107498759))) (.fork (.fork (leaf 4325685) (leaf 4538755)) (.fork (leaf 4571527) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4440571)) (leaf 4260161)) (.fork (leaf 4276565) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 980510172086854270676569718796)) (leaf 4391281)) (.fork (leaf 52883652708) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 812149115899509319876720754696)) (leaf 18144022437905)) (.fork (leaf 76425118900227) (leaf 54319569))) (.fork (.fork (leaf 7194383321030331514884) (leaf 1010224360840251973481186525208)) (.fork (leaf 57645927) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 65427989127267)) (leaf 1247920940039705215139034103928)) (.fork (leaf 47834058006599) (leaf 4211015))) (.fork (.fork (.fork (leaf 42817151055) (leaf 693292363247137775041065943048)) (leaf 54122937)) (.fork (leaf 96218744217647) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 822053844696854088489839919116)) (leaf 53330676293649)) (.fork (leaf 4374789) (leaf 4243813))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 140204577906811)) (leaf 113811198828687)) (.fork (leaf 69826572574767) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 118209782145159)) (leaf 4587989)) (.fork (leaf 136905641205941) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 89619258433539)) (leaf 732911280207620468745741565960)) (.fork (leaf 101716973494325) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 46734412161093)) (leaf 4571547)) (.fork (leaf 29138736029701) (leaf 55417431))) (.fork (.fork (leaf 4440533) (leaf 4325717)) (.fork (leaf 5014110) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 57730333745221)) (leaf 57088803)) (.fork (leaf 1010214688548219814063071363096) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4227393) (leaf 54843921)) (leaf 1138976170883411369896696709196)) (.fork (leaf 56908557) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 96211495673871)) (leaf 105015105904687)) (.fork (leaf 96214716899371) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4538769) (leaf 827006209390692394298373619726)) (.fork (leaf 24740152582149) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4538849)) (leaf 120407194820635)) (.fork (leaf 4243795) (leaf 478410187567))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 458677773053)) (leaf 1178595087991454503742496538716)) (.fork (leaf 473846227747) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 4456889) (leaf 57219891)) (leaf 452368769771)) (.fork (leaf 4407711) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 66526963769417)) (.fork (leaf 29140078370853) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 911196409186092210183895384112)) (leaf 98416693764227)) (.fork (leaf 1178595087991454503741959667804) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 99509896421429)) (leaf 4473301)) (.fork (leaf 4211023) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 461630923525)) (leaf 673482905652376172523805573128)) (.fork (leaf 45636067449) (leaf 70925010083873))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 136904835915977)) (.fork (leaf 54532587) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 67626072694811)) (leaf 439079592649)) (.fork (leaf 140203907735727) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4588009) (leaf 54499815)) (leaf 1119161876109595754168954421316)) (.fork (leaf 85214231748619) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 48934106112023)) (leaf 250)) (.fork (leaf 56630687948871) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 31339772813353) (leaf 14844413698051)) (.fork (leaf 4227353) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 57990033)) (leaf 443509318355)) (.fork (leaf 96214716899367) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 455321920243)) (leaf 139104127393965)) (.fork (leaf 130) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 69826975031351)) (leaf 111610833232003)) (.fork (leaf 4588017) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 66526426882073) (leaf 57731139264581)) (.fork (leaf 66526426767385) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 43435608825863)) (leaf 4522491)) (.fork (leaf 117111747322053) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 43756789853) (leaf 138003542139035)) (leaf 35737416605713)) (.fork (leaf 35737953558581) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4366867)) (leaf 4489727)) (.fork (leaf 53331750035473) (leaf 125906229502117))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 96217938927759)) (.fork (leaf 4497955) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 688339999733990172990103502854)) (leaf 54876693)) (.fork (leaf 4276503) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4211031)) (leaf 671)) (.fork (leaf 100617059360903) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 53221707)) (leaf 4210999)) (.fork (leaf 911196409186092210184164016208) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4538779) (leaf 55531042086981)) (leaf 106115691372703)) (.fork (leaf 123709622493385) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 53286355050)) (leaf 846815667870933741150711365654)) (.fork (leaf 55528894341157) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 435992208065) (leaf 99517815234611)) (leaf 4522465)) (.fork (leaf 4506001) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 56875785)) (leaf 99513654485013)) (.fork (leaf 120406926319643) (leaf 4440549))) (.fork (.fork (leaf 44535523156041) (leaf 58384727)) (.fork (leaf 139100905971885) (leaf 57728186064937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1163730740281207899548793618518)) (leaf 35736342749201)) (.fork (leaf 4210971) (leaf 56711925))) (.fork (.fork (.fork (leaf 56679153) (leaf 47380054034)) (leaf 123710025162911)) (.fork (leaf 4210975) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53332287348821)) (leaf 58383297)) (.fork (leaf 58022805) (leaf 136904298930389))) (.fork (.fork (leaf 55531042021381) (leaf 85221614641283)) (.fork (leaf 4424165) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 127008827564131)) (leaf 955748349207967563039883952259)) (.fork (leaf 990414902064898750246514917392) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4587983) (leaf 135804116066455)) (leaf 41877512257)) (.fork (leaf 35738356211759) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 53025075)) (leaf 4555235)) (.fork (leaf 68727597867061) (leaf 120406925860891))) (.fork (.fork (leaf 123709622493337) (leaf 53002939)) (.fork (leaf 4505993) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 52642485)) (leaf 44535388905541)) (.fork (leaf 623) (leaf 4424141))) (.fork (.fork (.fork (leaf 4506097) (leaf 4440525)) (leaf 4440493)) (.fork (leaf 112711552868493) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 16084304263614980227)) (leaf 4473241)) (.fork (leaf 1208302022488926717672722595944) (leaf 4522489))) (.fork (.fork (leaf 58384741) (leaf 4325657)) (.fork (leaf 792339658304644129070137081888) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1138976170440675999679115264076)) (leaf 35737953542169)) (.fork (leaf 34636696870935) (leaf 56498907))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 1105924)) (leaf 4268551)) (.fork (leaf 4432411) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4342101)) (leaf 55056939)) (.fork (leaf 4424133) (leaf 53188935))) (.fork (.fork (leaf 17043571204103) (leaf 117110136316053)) (.fork (leaf 58186665) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62127843434573)) (leaf 45501833335)) (.fork (leaf 44535388905489) (leaf 4440517))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 62129454243913)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4497955) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 85221748859011)) (leaf 55958169)) (.fork (leaf 439213826761) (leaf 734096635537178628))) (.fork (.fork (leaf 57056031) (leaf 56859399)) (.fork (leaf 4309361) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 121510330671253)) (leaf 4276521)) (.fork (leaf 95115071037453) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 55941783) (leaf 473711993635)) (leaf 57269049)) (.fork (leaf 455456154355) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 56302275)) (leaf 96218475782191)) (.fork (leaf 4538777) (leaf 62127843418185))) (.fork (.fork (leaf 4489697) (leaf 4342113)) (.fork (leaf 68725718556749) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 23 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 85222151577731)) (leaf 98)) (.fork (leaf 4473237) (leaf 43085619283))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 643)) (leaf 53331750412365)) (.fork (leaf 16079734143533146123) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 136903762043093)) (leaf 122608365592731)) (.fork (leaf 66526426865689) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4555257)) (leaf 4506063)) (.fork (leaf 132507057627309) (leaf 57596769))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 1084509830141125496230477217846)) (leaf 62129454227497)) (.fork (leaf 4473267) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 57285435) (leaf 62129856897071)) (leaf 72018749874179)) (.fork (leaf 138003407855771) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 55040553)) (leaf 30238650343447)) (.fork (leaf 4358441) (leaf 41743278143))) (.fork (.fork (leaf 66527500754985) (leaf 18144022437911)) (.fork (leaf 54303183) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 1089462195056333739222426124344)) (leaf 105015105675311)) (.fork (leaf 673482905652448238364382035976) (leaf 4374825))) (.fork (.fork (.fork (leaf 54696447) (leaf 836910939368709853920291733522)) (leaf 470758843163)) (.fork (leaf 46734143692805) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4342041)) (leaf 96214716899343)) (.fork (leaf 53823291506) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 134702591025205) (leaf 472369652513)) (.fork (leaf 615) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4325753)) (leaf 45631544647683)) (.fork (leaf 58384725) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 871577492225609516479219892256)) (leaf 435857973953)) (.fork (leaf 4424149) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 62125695688749)) (leaf 599)) (.fork (leaf 4506031) (leaf 56335047))) (.fork (.fork (leaf 56548065) (leaf 698225385127853240133640929290)) (.fork (leaf 66528440279095) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4243717)) (leaf 40669405231)) (.fork (leaf 822053845287203943693542834188) (leaf 4440451))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 18144022454287)) (leaf 118209782210711)) (.fork (leaf 99517816021045) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 2163392811492445440261135065858036871672676356)) (leaf 1188499817268446144018875940960)) (.fork (leaf 443643552467) (leaf 64328208916533))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 55827081)) (.fork (leaf 72019286728707) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 107212249784323)) (leaf 1138976170883411369896697167948)) (.fork (leaf 464852542219) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 56367819) (leaf 127005338427527)) (leaf 56630151028807)) (.fork (leaf 136905372803273) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4243781)) (leaf 95115071070253)) (.fork (leaf 95117218521101) (leaf 57252663))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 5021748)) (.fork (leaf 62129453998121) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4489645)) (leaf 53331750412361)) (.fork (leaf 457201197817) (leaf 53401953))) (.fork (.fork (.fork (leaf 55450203) (leaf 437468783299)) (leaf 463241732871)) (.fork (leaf 4243835) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 577)) (leaf 56628003282983)) (.fork (leaf 99509359501333) (leaf 4243757))) (.fork (.fork (leaf 57729796874309) (leaf 127008828055651)) (.fork (leaf 4538839) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 42334217674757)) (leaf 51944013910)) (.fork (leaf 1079557465668652625655670014100) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 62129722695761)) (leaf 4243821)) (.fork (leaf 437603017411) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 53331750412305)) (leaf 85218258313243)) (.fork (leaf 1188499817268455153417153937504) (leaf 96210421866511))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 124805778268291)) (.fork (leaf 132507192058031) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4358523)) (leaf 46732801122309)) (.fork (leaf 4243837) (leaf 4235779))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4268551)) (leaf 871577492225609516479488393296)) (.fork (leaf 4473335) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1178586625400023222798062420060)) (leaf 629)) (.fork (leaf 53330676293663) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4571523) (leaf 4489665)) (leaf 673482905652448238364382052360)) (.fork (leaf 1228113899115955198964373258352) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 66528037642341)) (leaf 4555181)) (.fork (leaf 53795217) (leaf 4243789))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1228113899115955198962762645616)) (leaf 792339655980340863884071403552)) (.fork (leaf 4473315) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4522395)) (leaf 473443525411)) (.fork (leaf 4456905) (leaf 51272843340))) (.fork (.fork (leaf 44964896879) (leaf 1247920940039705221737177612408)) (.fork (leaf 1010224360840251973481320841240) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4522495)) (leaf 52822711)) (.fork (leaf 123709622509781) (leaf 4588013))) (.fork (.fork (.fork (leaf 4243787) (leaf 464584073995)) (leaf 1084509830362490931463398277174)) (.fork (leaf 83022322917507) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 58219437)) (leaf 4407799)) (.fork (leaf 124805644050563) (leaf 470624609051))) (.fork (.fork (leaf 49796268086) (leaf 1183547452611514839356069757022)) (.fork (leaf 4309317) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 14844950634499)) (leaf 136904298930377)) (.fork (leaf 127008828317795) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 54352341) (leaf 1262776220732490710621275799678)) (leaf 55433817)) (.fork (leaf 665) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 5021876)) (leaf 61029942616163)) (.fork (leaf 437334549187) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 67626206978075) (leaf 4473223)) (.fork (leaf 645) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 109411541508227)) (leaf 57731273482279)) (.fork (leaf 4571573) (leaf 53746059))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 53762445)) (leaf 74225826193411)) (.fork (leaf 655) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4292973)) (leaf 4358509)) (.fork (leaf 68727060930605) (leaf 139105066262651))) (.fork (.fork (leaf 450892194535) (leaf 70927023808625)) (.fork (leaf 80814775779332) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 438945358537)) (leaf 639)) (.fork (leaf 4530727) (leaf 4571545))) (.fork (.fork (.fork (leaf 4325659) (leaf 4260113)) (leaf 119311307415701)) (.fork (leaf 48934106505241) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 72018481422339)) (leaf 990414901474535384244131266576)) (.fork (leaf 70927023825015) (leaf 84122371432583))) (.fork (.fork (leaf 55614063) (leaf 130307497681093)) (.fork (leaf 135805189939383) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1143928535577249675704961974350)) (leaf 4260193)) (.fork (leaf 113811198697607) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 70927023824991)) (leaf 89620063739907)) (.fork (leaf 64327403610181) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 649)) (leaf 136905372803301)) (.fork (leaf 122609976598687) (leaf 4342033))) (.fork (.fork (leaf 138003407790235) (leaf 132507191861423)) (.fork (leaf 434515632827) (leaf 121509793800333))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4358445)) (leaf 4588001)) (.fork (leaf 140204578660475) (leaf 55990941))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 53975463)) (leaf 122606218076311)) (.fork (leaf 100615985488007) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 1010224360840251973481320742936)) (leaf 911196409186092209084383756336)) (.fork (leaf 69826572574823) (leaf 4456911))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 460288582399)) (.fork (leaf 4407731) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 50064736314)) (leaf 58384717)) (.fork (leaf 4473317) (leaf 55777923))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 43433863536647)) (leaf 1143928535577245169356555534414)) (.fork (leaf 70927023611969) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 62126769446957)) (leaf 822024830477183337389646970892)) (.fork (leaf 131403384741935) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 841863304062557166928214392852)) (leaf 54335955)) (.fork (leaf 4391241) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 55630449)) (leaf 693292364427837485998026178568)) (.fork (leaf 57662313) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 1129071441495734758279226654792)) (leaf 4301323)) (.fork (leaf 4276533) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 990414902064898750246649167888)) (leaf 56892171)) (.fork (leaf 4325697) (leaf 69825364353055))) (.fork (.fork (leaf 4587973) (leaf 742796666782183246296282071052)) (.fork (leaf 96217938911367) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 56154801)) (leaf 4309253)) (.fork (leaf 461496689413) (leaf 4358465))) (.fork (.fork (.fork (leaf 4563499) (leaf 137997098901595)) (leaf 4456945)) (.fork (leaf 4424129) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 70927023808609)) (leaf 66526426882133)) (.fork (leaf 127007083520135) (leaf 62129856700463))) (.fork (.fork (leaf 55220799) (leaf 136905641074869)) (.fork (leaf 4522421) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4227369)) (leaf 464315605771)) (.fork (leaf 1247920940039705221736103870584) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 476933612333) (leaf 106115288703129)) (leaf 110510650499207)) (.fork (leaf 1059748007188411278803332268172) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 53332287234073)) (leaf 103915996749877)) (.fork (leaf 4210951) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 130307497500845) (leaf 26941189365777)) (.fork (leaf 4506061) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 57072417)) (leaf 53332690001951)) (.fork (leaf 53205321) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4465183)) (leaf 57731273269289)) (.fork (leaf 473577759523) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 673482905652448238364382052364)) (leaf 140200686117039)) (.fork (leaf 69823216672815) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 95111044505613) (leaf 4522391)) (.fork (leaf 732911281978543928618877485064) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 119311307448473)) (leaf 4342049)) (.fork (leaf 4440475) (leaf 133))) (.fork (.fork (.fork (leaf 4456857) (leaf 732911281978543932467369508872)) (leaf 4211047)) (.fork (leaf 48933703852101) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 125908377215173)) (leaf 841863303177095435342177665044)) (.fork (leaf 118208171548823) (leaf 87421577519247))) (.fork (.fork (leaf 140202833862871) (leaf 69825498701855)) (.fork (leaf 127008023044231) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 76424849481731)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4276505) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4588005) (leaf 633)) (leaf 87421577486363)) (.fork (leaf 140204713140347) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 139104664461493)) (leaf 53942691)) (.fork (leaf 57613155) (leaf 58384657))) (.fork (.fork (leaf 70926889525313) (leaf 48185458718)) (.fork (leaf 35737416605737) (leaf 4391297))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 454113813233)) (leaf 1158785629363639204299945443412)) (.fork (leaf 50601672770) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4407775) (leaf 109410601984131)) (leaf 4243739)) (.fork (leaf 970605443289509498214958530568) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 443777786579)) (leaf 70926889394241)) (.fork (leaf 105015642808479) (leaf 476665144109))) (.fork (.fork (leaf 58384665) (leaf 62128917192783)) (.fork (leaf 4587977) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 27 7 (by decide)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 124807791796355)) (leaf 48934106603603)) (.fork (leaf 51407077454) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4555261)) (leaf 4505997)) (.fork (leaf 58399683) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 53328528744465)) (leaf 436126442177)) (.fork (leaf 57105189) (leaf 4456897))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4456849)) (leaf 5218911)) (.fork (leaf 80823433846787) (leaf 119310501748873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 807196750615330164414538596358)) (leaf 4440573)) (.fork (leaf 4587981) (leaf 470356140827))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 119311441666201)) (leaf 54680061)) (.fork (leaf 55204413) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 1109271653573455062323789299776)) (leaf 4596271)) (.fork (leaf 464449839883) (leaf 4440469))) (.fork (.fork (leaf 96210421899303) (leaf 172)) (.fork (leaf 124801482793059) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 70926621089889)) (leaf 911196408632676376074215096368)) (.fork (leaf 812149115309177476872504115208) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 125909316690019)) (leaf 53582199)) (.fork (leaf 59928820162629) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 140204578889967)) (leaf 4399639)) (.fork (leaf 4235779) (leaf 89619526868995))) (.fork (.fork (leaf 4506083) (leaf 440690401997)) (.fork (leaf 55401045) (leaf 56629748359175))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 46574649350)) (leaf 136904835801289)) (.fork (leaf 137997233119323) (leaf 4522487))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 70926889590881)) (leaf 767577834835439091427274276886)) (.fork (leaf 56628003266567) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 4260209)) (leaf 4571537)) (.fork (leaf 1228113899115946189564484649072) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 107211712913411) (leaf 467805692693)) (.fork (leaf 53778831) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 35736342749209)) (leaf 134705812644067)) (.fork (leaf 767577834835412069279418597398) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 470893077275) (leaf 57629541)) (leaf 139105067180253)) (.fork (leaf 53959077) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4424089)) (leaf 461765157637)) (.fork (leaf 56187573) (leaf 58384765))) (.fork (.fork (leaf 122) (leaf 15976151900248694787)) (.fork (leaf 4424161) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4489713)) (leaf 140202833862815)) (.fork (leaf 1134023806189555049689116655690) (leaf 4227345))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 1188490447982663666200514658400)) (leaf 4325655)) (.fork (leaf 70926889525345) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4587987)) (leaf 4456953)) (.fork (leaf 52212482138) (leaf 4334095))) (.fork (.fork (leaf 42682916941) (leaf 452771472107)) (.fork (leaf 4301323) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 140204444672215)) (leaf 87420906365063)) (.fork (leaf 58203051) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 51809779796) (leaf 118207768879239)) (leaf 69826438291503)) (.fork (leaf 58384761) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 30239724216359)) (leaf 653)) (.fork (leaf 69827109511271) (leaf 4456929))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1109271653573446052925511303232)) (.fork (leaf 822053845287203943693542785036) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4342039)) (leaf 58384685)) (.fork (leaf 70926889607261) (leaf 44025258081))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 585)) (leaf 1064700371882249584611865968782)) (.fork (leaf 635) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 475054334761) (leaf 106115557138605)) (leaf 53332287332425)) (.fork (leaf 56482521) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 54663675) (leaf 681)) (.fork (leaf 99509627953173) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 53332690001999)) (leaf 4440531)) (.fork (leaf 453979579121) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 53598585) (leaf 66524279119897)) (leaf 140204444672231)) (.fork (leaf 458543538941) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4292891)) (leaf 123709622509769)) (.fork (leaf 35737416622125) (leaf 4424081))) (.fork (.fork (leaf 55530505183301) (leaf 62128917192781)) (.fork (leaf 56531679) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140202833862863)) (leaf 1005271996146377638875499642902)) (.fork (leaf 575) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 132507057823917)) (leaf 4407803)) (.fork (leaf 57039645) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 1247920940039705221737177874552)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4588027) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 135805190037703) (leaf 125907840344261)) (.fork (leaf 4407759) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 45099130993)) (leaf 66526426865737)) (.fork (leaf 106115691372719) (leaf 58384695))) (.fork (.fork (.fork (leaf 4260137) (leaf 58384705)) (leaf 67626341195803)) (.fork (leaf 55073325) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 15971647750865510403)) (leaf 70927023743073)) (.fork (leaf 55761537) (leaf 139104127590573))) (.fork (.fork (leaf 40132468775) (leaf 38655893521)) (.fork (leaf 767577834835439090877182820374) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 72019286745091)) (leaf 46843117578)) (.fork (leaf 44) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 657)) (leaf 35736342700049)) (.fork (leaf 66527500755017) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4473303)) (leaf 123709890928845)) (.fork (leaf 123709622509721) (leaf 5014111))) (.fork (.fork (leaf 4374801) (leaf 62129722466349)) (.fork (leaf 827006209981051255601953816590) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 131403384938543)) (leaf 139103322218701)) (.fork (leaf 21441483431939) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4506057)) (leaf 455590388467)) (.fork (leaf 583) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4538831)) (leaf 931005867666333555936184696888)) (.fork (leaf 1143928535577249675705230868558) (leaf 4391245))) (.fork (.fork (leaf 4571585) (leaf 4555191)) (.fork (leaf 940910596906454227163330347068) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1218209169838954549289179250796)) (leaf 4530727)) (.fork (leaf 99515801968661) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 7129)) (leaf 4506085)) (.fork (leaf 458812007165) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 134705544192197)) (leaf 1153833264669796396540917596242)) (.fork (leaf 631) (leaf 26941055115281))) (.fork (.fork (leaf 53565813) (leaf 65424633258007)) (.fork (leaf 54494462076) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 1257824460501553204927940493436)) (leaf 136905775440087)) (.fork (leaf 4522423) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 42145980485) (leaf 66528305913909)) (leaf 125909315919971)) (.fork (leaf 4555201) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4563499)) (leaf 53332689952847)) (.fork (leaf 136904298930329) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 56122029) (leaf 990414902064898750246649135120)) (.fork (leaf 68726792233005) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 625)) (leaf 87421443301511)) (.fork (leaf 53332689936415) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56924943)) (leaf 4506089)) (.fork (leaf 68727329169461) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 124806046703747)) (leaf 56138415)) (.fork (leaf 931005867408065628105368862776) (leaf 66527500509225))) (.fork (.fork (leaf 4292909) (leaf 475322802985)) (.fork (leaf 1015176725534081272640691126410) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e6645985a0972f09043844b9587c6029a5c9c90d0c192e462298108971f0ddc01e4b8d927618ea5c5c2df0f592e26241813e970f21fc2b24b85842a1b325c1c3ad00f92e0627681ae96ff25dc3404b7d863e1f825bdc8bd0b5d2de6127871896ef13045614b7583022b0a5b9c8bb15852dc62d58ac296df09245614b6d8e262b0a5b5c65b0ab12da632d86be96cf2b0c1e285c694e329c45614b658a022b0a5b1c02315852d864b58ac296bf0c445614b5d8fb62b0a5adc17715852d6613e8ac296af2b0c39e8ac496ab2b0c06a8ac496a72b0c2758ac496a32b0c0d68ac4969f2b0c1a48ac4969b2b0c0088ac496972b0c33f8ac496932b0c18e8ac4968f2b0c37c85c6968b196c03c4b438baa2b0a5a0c65b12e12cfe32d8850967b196c1bd4b3b8cb6119419c4b398d3a2b1259bc37f15892cd649f8ac4966719045624b3185ca2b12597cac5005209ba596cac50cf209ba595c90f15892ca63078ac4964f0ac45624b258f0a2b12591c45515892c860858ac4963f07645624b1d86f22b1258dcac30d062b1258ccac306422b1258bc7e315892c5656284c515852c4e562871b15852c4656183f715892c3e56280b515852c36562891915852c2e562861915852c2656282bd15852c1e562894515852c16562824504dd2c0e562870d04dd272e4e58ac496032b1412f8ac295ff100c5624afd8c4e2b1257dc2c915892be632d81b695932b240874af78efe09ea57ac00f15e70cd424a4abd957a14441564aef959e12ec055826095e3211431284cb15da14b41f88af1157a2a1456e82d708020ab419485110496045c0a68aee95e30a941b482ac95df179c5724aed950a15d45734aeb8dba03745724ae98aea2a1c573c74915cb27cc1b84add9572257c5098a11046e05ac3348abe95c72b3c4dc89b715c626dc56e826095c7249452882610b7619ec0554ae18a4e24f256fc9730b4e098256ecacf062e02ac385867b0a4e16ec49e8a5304362b6256dc8bd0b5e099256cc8e515b2263c4c8886708de01fc2114ad9956e205406b874300fe219c4ca846e95af2b3c25d80ab04c12b563098acf83be2b4e3d8821b11ca2b445698991132a2b3a569cad305021b543d882e30436249403f8a2b08dd2b4e06b8423102a2adc4c788671446289423789250bca0b8c36a4ad19326265c567c955156e219c566c74310292b2e152836907e12b261f3831701de1bc44ac854701862334069880a958f0ecc2374ac391c62b0a562c5dd15871bbc1e44ac187be283c3804abf87be2a9c3804abd92022aee4518ab992be0c1a55bc65b0a812ad63e884d8956705b426c4ab1914e1362557c51709b12ab60fe84d8955713641398196955313644008196954f136419d8196954b14e42e34aa383d6171a550c6af0b8d2a7e1c685c6953b01542e34a9b929e171a54cc1cf0e592a5e3d4872c952b237c3964a938ba61cb2548c7370e592a3e20b872c951b1a343964a8b8e5a16f42064a898e5a098c2064a878e5a03042064a858e5a249c2064a838e5a1e642064a8189b206cc0644a7f89b20d340644a7d89b200540644a7b89b225e40644a798e5a1ccc19c4a778e5a104419c4a758e5a033419c4a738e5a201c19c4a7191ee171a537c36b0b8d29b62e3802f04dd29ae19c80950e5929a619c88ff0e59299e19c85fd0e59299619c82a30e59298e24680c894c3052c0644a5f8ae6032252ec6db0191296e1ff80c894b3032449087fc94af032416287fc94ab032423487fc94a7032443087fc94a3032429d87fc949f032439c8338949b032420c8338949703240688338949303244068338948f0c542e34a45867212e40644a43867205f40644a41867222d40644a3f867216940644a3d90260ce251dc97b067128e61918338946f1f9c19c4a358672047c0004a33867221740004a31867214cc0004a2f8672079c0004a2d86721a9c0004a2b86720e1c0004a298672013c0004a27867225240004a25867219340004a2386720bc40004a219266065a50fc633032d28761698196943709dc0cb4a19832e262426c4a17832e1a4c26c4a158662065a509c19704ce1362508c19712561362507c1970f3e1362506c3bf04dd282e044826e941317bc1374a07852609ba502c75904dd280e2e8840c9403104c20649ff901210324fec4e3081927ee0c5840c93f316e420649f7881a219439649f5881a14fc39649f3881a0f1c39649f1832e04643fe49ef832e21643fe49ed832e14bc3fe49eb832e078c3fe49e9829e09ba4f3c88b04dd27962bc826e93c7088413749e18dbe09ba4efc3bb04dd2776476826e93b717ac13749d9851e09ba4ebc75104dd2756137806f0b8d274e2e5826e93a309bc13a85c6939f09bc26e85c6939b09bc0cd85c693970fa413749c984aa1ff24e3c0b90ff9271648e87fc9387187c3fe49c18ffa1b9406449bf8ffa021c06449bd8bda1ff24ddc7fd0eae03224dcc7fd01ca03224dbc7fd09fa03224dac7fd06b203224d9c7fd003e03224d8c7fd08da00024d7c7fd024e00024d6c7fd10c600024d5c26f05ba171a4d4c87d04dd269e108826e934b0ea413749a3800217643fe49a1843e00024cfc35100012676000883b0671266e00085130671266600087a10671265e000886f06712656000854d0671264e000839d06712646000806b0671263e00088d30671) (q (ReplayFast.packedGroup 6 0x2e1c3f84bb595ba2ed41564cf58f2a2544376882b10161f6439d80a103a6158a679cbef03192b865388b87118d2f8652c8a57062e2f84442826115a21c2c57089249583019458987c695732aac554823715722eb45604cf196f604143a287be983b034c60e4cef981e202a676c45f068933ae2048b51119d33865c38b2d19c133a637a842699cf1ddc2e680fe99cb2e9454f82591285338e5d28a9f04b2250a670c8171646150a60acc15079d2f7619f8bdd15b5337e5bd89db0a42057a66ec87b0e69336e11b85fe99b329c42db4cd794e629d40f44cd5847a22c43398103086209ec2c08af1071d334e0b188fa99a32e1c538898310ae133c3a68942999f2e1c53887f098770cd43fc4af785ae31040f6815d052e00842ce884b15ee1c145788c3a999b2a9c565c3df15960ab2665c3910dae0b2a5ffcbff0ff133261aa82e8998f05846544c93970e29c4649849c998b2e1c538849b04b2133c4a18cc397fa002256ac43915aa16ea660caf3130532565c38a71083e325265fc54b04e1308e422852d18460fc2655cb83195532f6382810299770d540524c239556308a65ccb4310b617c2611cc23141e1c041568bad196f0da411b82a4996b2cdc4c54cb388820f542c887cd158132c63c788f298ef27cc63b4caf854e001c50a4cad9036132a654ca71195132ae3d5878299532e1c3f84ca798fa0fc42968844994b173c6464ae5950e305c5724ca3972a262a650c9750161327e263819e993b120439a4c8b974a322a64dcaed0995322e31b8c8a99332e9c37b4c978b021d741034c4b9896211264ac49d19272f8c2db4c9190161cec26a4c8f813e0f7c55c85fe991b2dbc3388c029917164c4e74c898b0210c4339823d00ea02844b486c30fb220ac44c8c2d026e146413c83f9015a31ea643c5cf150229f463d891512361adc4ab4c858a320cd40564c8395d2132a640c4410e0231fe3e683d498fb129411b82a506d20ab2636c42918da15d263dc45d14da044a607c4e9181d2eee0c98bba987f30fc00c4abd957a16b2620cc4104b9305e60b85e6957f129455f4c6798ce20e263cc91712ea0ab263bca8506e2211415680dd12ea1b7448b86a298eb09ec639c51f0d9131c619a851898d702843ec882b0dda25443ca88c5036a020c5548c6b07be0ab442286dd0b22012440d82bb09961fbc18d8625006e1dbc1c7809f0b02118c2188c3094432e7c33a8a21038131be1e78355072d31b6156884506d2312a635caa907be0ab442285910d4611044ba891698d31f641f04c47988e1b1261acc350141319e3808c658f9a1bea527cb93149d318e20e858703ad318619a862098bf110455fc3d50b221f3455f4c03968e300a62ecb8f0d59314646d8c5098b70cd44774b41947e2d025d8cbb1055931665d882ac98af1c543be4c55853a19ea611cc230559314e24b843098a32d1c5bb87d7180530c63398c30989f094c48f4c4d8d461b72625c3f10a592f965f288cc98932d9c41f4c478ee614aa622c3550521310e14e812d00c6162a562cb8315892b0e4918950958b0ebc3678ac502362b0a620c97f187f0a1c60bc14d182e2af41254c2d81421f64616882a987b19cc3824c27984e162a61dc673071e30e62c08430986f2ffc3104c358fb2132c41586250dda0e3c4a8858111321e5421881370fde19cc01b823d070a01d2619cae70fde00da618c23d00e92aee1b48abb013d30be45f878a985b160444c8431026e19cc614823d04f201d2615c4c70ca530a64988b570c61309e031880b025a1cec26a8404984b1014096806298472aa41ef8acb908a2ae4565852c949f293c53c8a7f0339308606e88c4983f2bcc0fa4c1d919a306e37880c30a8e256260cc7490995305e08b8844982b0d541954c0380ee252c60186c498272e942134c1180f60d1c607c5c1177724a40fb8661079a2eea606c95510cd302e09b807511320f8441587d898132c0c5908c0792b628042a44c05897a2c842a44c038ee60b0a600cbc70d0d2fee5238a8114f62fea5ffc33510ad2ff622f811497f714a45e6819097f308bc5fbc80b03461cec3fb4bf5942e0e7a4e7c819139e0a125f9cb47150e2a1419586870582246c3c88515167628fc5218a6e97e326945bd8301138b057c4e2822c97df2b5c21c86f112b2151c06188cd01a6202a5f6cbbd12492fae378880b12b2034c2a388cd01852fa6511846e97cf149c385826097cb034c4054be3867e04ac4344ac7974a16cc4a14ad193322b1c5684be1862e18f4293870b04c12f4e5c38bd297bf28a45178ad897bb22fc0d44bdb948e2f645e688ca97b3291c552841f0f112f5e5238a7714e6232c5e6885497ab1dcc48a4bd382c21fc25e8c355079d2f3e45f833e979b24543b989869797131c2734bc985862f1e3b981c8978b188419a800e97870d1422f80089783244c2934bbf81de0c5c567870b097619ec29384390b7606344d98a27124a2b645dec93d04352eee2848aee9773289c5168ad895cf15d45734bb787be0ab455c8bb5854a0da25d9cbad0e012ec611b82a506d20fc42968844975f11042c883de975b257c3344ab9957205aa55dcabb012d2b563ef8ad4959f02ac5674ad390a62b4a5d5c65b11392ea62fb8298974f1d7c21a4ba581d620ba5d1c50503852e861b18026973f25bc33b4b9d86261f725cdc4b702f1) (ReplayFast.packedGroup 6 0x6626d1cba905fd36865c6808a9b3f2e341e04d9d971a23c26cdcb8d044d36665c883ee9b2f2e9406d4d95974a13ca6c9cb9f0ce936465cf80249b1f2dec1164d8d971a1ba26c5cba50e8d36264fa87f29b0f2dec44d4d8593361eda6c1c9bf0fd136065bd84989aff2dec2c14d7d96f6057a6bdcb910b5130d65a3807694bb2e343544d6f974a01126bccb7b0321335650c89629ad72cb46b54cc994f62e6c4414cc7937e11fc5b083cb02c2331c3da8cc9065534fe5388d3e988f2e1c6234aeb93c2301a682cb951a0932a65b08ca899af2e3466b4cd9970e3362645c2f3191530264f08c0898532e546144ceb975233aa55fcb7f1a692d165248b4495f32c0c57c4bf5965e2fd2560cba91581345e5bf8d1699eb2e543ff8b1509b5273e5d289ce97e327a45f84bd394e22f4a67ec9d7097a33f263bcb61198d35266a4839295db2e544f589ef065a2bfc26d4adf94e22d8469f4ae3974a0b9a56ecb91121621e40e285a89ab328d40c68d59065e1c9c3cd839902c623ec52a884515a229d45398a29150a2b745d88ae315be202c15682a515da0a7422c83690b16018c096840509aa31dc67a873b088223142b18abf15d6074c66a81310d4601d438a8d7914ea29cc5bf82e10f1e07a41fd84e10ca634d452e8d6e9af31c946bc89dd006a35da6bcc77d153a35e45cf8b99070a118c61a4d7993ae35dc5d082e7186e14d26bbc9cb164e256a61acc3515fa34126bacb7b14ee29cc2fc8bda9ae704dc44c882a9ae3117c2c64d6f971a2dec53a8a7305c21e3c2df8bc503d135b65bf85bf001e0d1419a845f092a15144798a5f0f8535ae5c3805f0462150a6b4cba10eb534ee5a18d3a99ff2b442938a3519fe0a740c64d67951232626b2cb830f05358e5238ada98872e0c2284be196f60a2c2df4c7798ee23143ca89510dda20ac3ec80a103a6158c39d880a98e7260c5388d3e9a973074364880b03a6147c2b18d4b18e61cec10d84d517c21014621818c95d32a7c42a4ae595ca0ca4312840109960b5c6118ae899ab356c66a81d29ac30cd43834d5f86be08f26aec83113b233825f4c47d10561ac43764c0d96760d543c84995972203c267dc7d7174a2a8c4fa8b7319f5343e2f282810846343c4ca89911819343e5f48d0e99a71c9c3cd839919a5356e0108c11852e2ae60ae8c6d83da310662080bd065231b41528ab9085230442ba4d599a26175c4054c0f981e202a6abc329080130764058c1d177d2ef65de864710892ef64748bbc9aab19546a9c08f15ef13fc25a8cef8c1635466a883a719dd344e09e8aef95de344c5d88af698232ec416b4aef9846344a5dec34f0b6a2ef40928655011e13fc25a860b15de289c6a883a703562334061854712b21bc40778ae2977b049432a808f09fe12d43058d51074e06ac46680c30a8e25643788bbf05ae049432a808f09fe12d4305803b0d922ef460882af02ea06fc47a846b05ed304649c8c1095df06346a883a703562334061854712b21bc421c8aee9aa300ec364837517792fbe5f786c90a3e28cc13d4ad795ae35425f7cbef1aa328c40c64bbd99e609ea639cbdf04f526764ce8c7317792676517827a959b2b3456bc43915ad2ef65f78acd945a063255bcacd156d34566a78d150a4d353e6a78bbd133a26446a64d4f933235244924d4d92aa2b626a5ca3504f533ce51a8cf29a9335246a580c9112a0ce26a5cd4b0ffa1f540644d4b800222bc19c4d499a92352c00085970671352e3fe830d0191352606481570671351e5c1829b110135164eb89cb116e2c7c2a44d43975209aa568cbdf043628cc517863d127a221456889249a832b5c51a8439031934fe5c385b69a7b29dc53a8b910a1534ee5ca8a7914e604745b887a49a732dec00788570b7e0a2c0224bad8bae0cba5d8ca1314222ec262ccb8311012b3e56782609a472dfc1144d2f93ea2c0c5898d2e988f2cb407689d903e533ee67d8c4705cd27fe5d4849f13fe198a5dfca5914ae29545df82609a230e242134ae7946a09ec57381031422284c3828d1115d2348c3808bad18b1344668886729777034c5dd4d37985e06a2674c93519d134d63758b4f11e534ce4f889eb141213442454d31927a15b2697c7f31622068457c84a7051134b648186bd13a534ae4358475054e0f5c112879703e6017c4e389bc9a53152c23a4d2788ea152c3cb4d259706159a691cccd15d134863ca89509a3f2b8c4058c1d01dd3476376882a9a37272c0fc4abb95760ab268cc65b03b9340e312838f0b0210c433987051556266c13d8103031a158c5f786c90a3e02843ec882b0dda254449182d715c6340c4054abf9422284c55f4d1788962c443024d1599fe03bc37889590a8e030c46680d31015344e2ba8429065202f40f6815d052e00842ce884b0efe1c1413d867315da344621884cb0b0218941c74d0f81ae108c40a8867131e2ada5d8cbb11a1b33345d94ae7946a2a1c572827b0652040c3828673086216041c786250802132c16b8c2315cd342e36b83909a13147c1074d0793ea2c0c4ad812f120620743448af9162a1fca682c44113d627bc5088a1315ba2afc2ff826d013e2cd40cc4d038e760a7426a8c25984a162a680cb8d129628ec29a4cff862e1c2c1304c079396301a67ec9cb039a2ca40fc4cfb968e173c03b4cf9940e0d5c06d4cf794e2))) (q (ReplayFast.packedGroup 6 0x2c1c301804d0c912c1658285550d12362278eca170ee6111c6244f1b8ee61c5c6dc4f19960a06546c44f17942e02646244f15942e18046244ded8c4637b269acb7f0da611fc69a4d338dea26a46994c059396277c6024f13974e05a2788c9cb07353c3e4e586b89e1b272c4ad4f0b9716211a784cb89019d31764f88c5c9e0f2e6c53d85689e0b2df44d688049e072df44d687309e032cb45c3805e9dff2cb45c383949dfb272c4ad4efb9396152277ccb2d170e07ca77bcb2d170e150a77aca4b16fa113a5c9cb9314fe137a779cb8714e2133a778cb8714e2231a777cb8714e20622776cb9d14fa168a775cb9b14f60862774ca7b17361b425c7ca77171e2a0438f4ee794ee2e3c540825693632e4c4d8892c968326ac22f850716812d165808335041a2d12772c05d08de219c31e8d069dc72c043b986c716893b86580856116892da65c48a7316d12dae5c48a7316d53b7e4ea88f909261b9a76ec9d50aaa15f43734edb93aa224c3734c3593ea117c2af8c349db327d419a820b18693b5e4fa87730d8a30d276ac9f5074a30d2769c9f5027630d2689c80b0346344c2eb86909777202c5dd81a2975b202c6898bac98ab063462a85ba95ab2b540c64cd399a60632768c18d053a0c5a767c18d087212ea766c2610e4a169c22c4ad384c21c943858ad2977b09842d3810e98cb0ab41ef809f0e0231945de80f709852ef63c68bbc99430ab4650877c996f32dc1564d09855a0c6c15d4c1786e200dc3a487ee9aaf0dc416b8c171aad32f61b88037182e1a1260ccc1906e1308661083709aa70b5c23e8d531246015a61fc2d7006e30fc2004c6d85ae10a46ab4ac395860b5a6aacd55058e0b5a57bcaf7045604da629c13718da314a55ccab90be6081a608c27b0d8630441af8cbc9ab709ec03a8d5b1162040a607c27b0e6a34246074c3d84f630f40814ecb805616ea764c3df013e16443b74c6798ce0f7a63fc09f0e0231fc3b74cdb99b6027a620cc410a7a11f2763c6b108f9357e36180751822357a762c6c300ea35444b483e09d871b0c4b480a099df33bc18786c298d301d46348d50957b21143be8abd0a59313662688449d83211402480829d7f00dc2148684993b00dc40d87ee95df2bbc64e49d38dae15444e94af98dae10ac57c4ebd8dae0e8a75dc6d707693ae636b879c962f152c1a58b169d6f152c06f8af89d6b152c11d4eb38a960812556c12b0f462ab2546c12b09ca2a32537c12b088629ba758c12b13193abe095859e9d5b117c0d38a8c9d57117c07c8a6e9677117c38e8b3a9d53117c2bf4ea788be1faa752c45f00653a8e22f82ec9d43117c1f24e9f88be0faa74ec33506862a324cdc3350bc6266a74dc335016e2cea74cc33506053a5e19a87e49d2b0cd40544e93817e0a2457c4e91817e18b2747c0bf03dd285647c880314293a3647c887313a53a2e47c862a9d1323e41664b5989c2084c5ac4de789c21a846f34a5b89c2132452d4e8789c20ec44cd4e8589c2060c59d4e8386aa153c5564e8186aa0ba46f34e7f86aa1c8c52d4e7d86aa1d044cd4e7b86aa128a73cc35502f539de1aa80ca9ceb0d544604dbb8c06156c6dd4d838c060c946c149bd8c0608944de4d858c060bac6c24e738c062412738c603063139be30186089cdb180c1d04e6b8c061212734c555067a2852733c55500262c5a732c5550af626f25fac55504062fd2731c555103a2be2730c5550e5d397e2aa82689cbb15543214e5b8aaa048a72cc55511b9395e39282430569395639283e708b1394e392891315a534c6492862906fa0512687c9250c5234c46874e518ee621c45564e4f8ee600345464e4d8ee623845ac4e4b8ee614545374e498ee6096c52d4e478ee6187459d4e458ee61eba721c773081d39063b986349c7f1a5c5fa4e3d83622c5a71dc1ff13a538e623b89d29c6f223c4de4e3582a626f2719c491137938c60258d849c5f1d2c57c4e2d80d22be266ac4f919a938ae4118cd49c530b3c5564e2788f22ab2712c3ab16b1388e41e8a6e9c43011c6f34e1f830a296a70ec8c314b5386e2d88b3a9c3306d44624e178fb2028270ac0ef062d384e1f3810e956f121c55b4d07910a2ade1d98ab69a732e9469c4d2f9a5e341a64acb9f192938465cf8c9499a32e946684c6b98d6352a5edcb7b17b532c65bf8cb097af2dec5eb4ca5971a27d45518ca499cf2dfc67349c596f6271267ccba519f12e565cf895699732dfc65c4cb5972a32d2707cb97088938365cb87709c172e540014e09974a250a703cba50c8938165d283829c072e7c0304e01973e0bf25c8cb91053d37fe5c8843a9bfb2e443b34dfb972220ca6fccb7f121137de5cc82509beb2dec2694df396f6232a6f8cb7b0b7d37be5bd87f49bdb275442f4deb97420a526f4cb83020d379e4df87b49bcb2dec3df4de3970621326f0cb830a45377e5bf87769bbb2ea424f4ddb972a11ea6eccba90e51375e5ca81329bab2e541684dd3973e19726e8cb9f0f85373e5bf83c29b9b2dfc0464dcb973e12726e4cb9f12ad371e5cb88249b8b2e5c0714dc3971a07a26e0cb8d00a136fe5bf85f09b7b2e3429a499b933610826ddc9f70d8136e653580b29b6f2e0c10b4db5970605026d9cba90b8536c65d480c49b5f2e7c4b64dad96fe03fa6d5cb9f038136a65cf85029b4f2e7c1b04da5972a) (q (ReplayFast.packedGroup 6 0x276c64d8c910ac6074c70b8c4b18fa24bc6118af1071e29d453b8b7911521dd43c08c970b6637fc0b2889f193e30bc56f8e0915ae27545968ef7161e38e281ccad1146a30947c4500ba016372a81bc9db206b04146f2503395a228d47c450319922158c0e98e171a3a2b0c5548aab1fbd40be648856303a6385c68e8ac315522aac8154bcd979a35e2816c4af06ae3432802cb23200940ae25783571fbd404e7f790129eaf18941c78cf3192e3d5a814c1291d1617d46d78d930bb6185c65749cd94ea29dc04889cc9ff327645918f0095d3291c53b8a7315d1406e4da89b30d7607ec80d8de49c0729ec53e8d4b1c06402c7fc4fad953e3eb2813c46119454096312838f14ea29dc68e8c97158629f46fe865f17213fae5778feaa047400c8088c90a04340044b98bbca03f325c21e8c30a03b096470249ad95f626a47e349a393b607ec35d8a33145235fc6c78d17134614844d289ad1a0d406e68b89a5030e07c280ccad71849405e5928d6b1e022ecc00e8ccca02b2954809cac31922404668e900fa01e158a804c625071e30e470b8d1d1586400c60b88a111fa19948048c96a01f385c0e94fd5946a384c6488fd4a01b30bc704500b97aa1ada642cc85185140267e48f5314ea29dc53d8a7d1fde3fe462b86150b662f445c850078fa606ec7ef4a6f94de1c3a715cbfd01ea38aa7fcca7714e63fe2802cfab1e01400e5d88c231585400651a8bad19a527362d98dfe9b031aac6cb4d7f9afe27346c04fff9f923d4c63e8f4d1896324464d856303a6385c68e8ac31ffb2aa45558cb29ff7338c7614ff998f63b0a7fbc3f5166e38fa7faca0d1c7d3fce593813113ae301a7f8c9df1e013fbe5558aa9196e3fa45db4fed95a228d47c44feb95a228d46488c251f11323e6478cdb1fd3283c5d94fe792e63b327f2c9d71aed3f8e4ec88311dfd3f8627d830b1fbf2ecc5d74fdd94ea29cc6de4fd9826234a47ec87971e012f265e48dc29fb704146bf4fd9894a13ec1858c5e9faf326c62584fb0616343465b4fd5984a3b425f8c9b5136628cc5148bf11a0e07546bf4ab794662f7c5148d319a62264c4cb8999156d3f4e7688c9118493f465428f669f9f313c7508a29167e335a7e6caf1071e33cc6b98f569f97276c0828d86982f15d47e48a85182d3f266798d211a3a3d5a6edca7914e62dd46ed4fc789a238b27a9ca851ea53f164f98c189f8737e47e0ceb50f2d3c465938f109f7f294c5288e469f7b2ec42ba4fbb92aa01746a48e849f73126c7794fb7936e31545674ad795de3242566ca551d0536e65838335049a36e26a0cd41159a2b5c7234bff9b622ffc5714fb59c2a3ed45f38f389f6b3b3c5674fb38c4a27cc6ab8c19184615d27d8c3370ff63dcc31b8a071582333415b8bb29f5f16cc6b74fad8b6638227d5c7d3037634327d4cc691a3a1894561838f1a9630e46184fa798aa2b3a7d2c4ef04f2370c6148779149d302e7678ace9aa3354400584d118153e8e17d8d649f3b3b445694b179d6a36b458b83331f393e865908efa9f3f31e46264f9d86b63c227cdcd0b1f333bec37e8de49f2f342c6f24f65966e3d927cac78f03ca3e4e6b98c689f232c8c6d64f8f9bca1bf47c6cb211df53e2e0bf8efa9f133b445f34f879c2a2f9a7c2c4251efd3e0e61c8e171d863e047b78d729f0330e470b8ec3001635ca7bfcecb17cd3df67688ad29ef725cc5de4f799326265c7bbc9551dc935566908d551a3a385c6a54f7590863c627b9c94d0c6e362a7b8cb391e313dbe4d48aff1c592b963128ae51762320a6c6ce171a3a0e3c7638c391ae6325c7618c31119207141048d8c9edb02446f94f6b94d6299c07a8c42996712946594f69950e3d9e4f98cbc9ecb382c65a840713613d867b08f4c9ec7312c63e8f61826235127afce151ebb2f9460d4f39944e353c79c8993132e3b927adca870aea305e4f98c169eb32a1c7a94d1f944e34846aa8d1d1a3e3d5e70b8f449ea731347a94f55950e3d3c7a9c9f318413d463bc8dc69e9f31347a6cf2518f13d2e761894d19d13d2679a897313723d247668f389e933b445694f2d96ee01cc2778dd69e5327c44f58f291d853d1e4f589ed1b561a646d44f2b937226dc7958f47159e29444dc8ecf1e563cb27a3cf3915a93d160e98c750ac6309c67f4f4395a23ce47274f3b9e762eda7a0cacf1e6a26e44db8ecb17ce2b4479c8c3d18aa158c6134f3f9e6a26dc7658e531caa31545688f31984a30f47984f3d9426284466d8c8f1e772a9c5d94f3994623cb2515caef192230947958c1b17ca33745738f269a1f343c51586290c7a0512515ca2514562b6279bcecb15a53cd65d6876519a63094799cae71e63158c6484f2f93722b9c5dc85631a6232445de8c250eca25ca796cbed17713cae70a8be69e5305244e888889e4f3b445f34bab937626e46a486b503e22eaa792ca131422129462f4f23959e26e44db8ed118aa294c5288d4d17ce2fb26b6cb9f1ad9321e53d8c86980727d45c68c029757255402e8baa99c315bc5bd89e519c2332c3df4c93973e324a646cb8d13ea3232628c9f515363142683c05d08de219c492837d1a0d2ade02e846f10ce18a40208ab69e432cb45c383650a8533a65d28a0919d133165d28cc497f72dec54f8bfa958f2a745634c49942e04ac4838c489e3f0d541f98db89b13) (ReplayFast.packedGroup 6 0x2dfe54e904f96da3c727ebcfd7193640e48278abd16fe308c578838f189631f40988ad1146a3e246128c9115ae158c0e98e171442143464b8d9119fa2aea510cc9b15a228d47c48c251922158c0e98e171fae2b5c81c904f157a2dfc6118af1071e312c65b8c7d1442318c64d8c23145e28cc81c904f157a2dfc7eb8ad1146a3e246128ad716c634fc3438e491c8a00245fe8ced18e631c474a8c9f173e28a42fc8d871be229b46628ae31c520d745b68f171b1a2cf2510cabb1fba33345db8bb3153a28845cd84611ae62dd46248f1701fa327c8228dda9b232d8c69f80091ae22732510d0391156326c5688a351f123094648856303a6385c68e8be7189631f44688c2315e240044b98a211b2202143368b9d0bb63b347638ecb15be0b6c0b085f91ff73a041954d8d9a7633227facd3b1ae53f5e81c8c9b189632dc63e89d91fae2f6464a80ed16262ecc66686171fe92dfe64d9039189631f435d900112e62ef455b89a713b622846c74c95a072326c6258c7d125e27647eb8f00a09f326c6258c7d0ff632dc2c7902d13ba28244a68d9697b340e464d8c4b18fa24bc7eb8efe9fbb185c50689671c7f2cc471f4b2b979611ca805ca7714e6402c63d4f4b80622dd478b4a5b9a8a2fda81ccfd12072326c5688a351f123094648856303a6308c578838f1872296c7a58a4719362cac55e8ad1146a3e246128c23146628bc53b8a731fba2b5c828824717b238a424d8ef100121a1c6768e490bf237ca52dcec3148e296c6c38abd15ae3f7664d8c4b18fa24bc65b8fab13ce2c847804f4b99362cac55e8ad1146a3e246128c910ac6074c70b8c2315e20e3c61c8c4b196e31f47a589dd18623f744ee904e9fbb2b5c82883fb1fba118c1c28abb1ae632545bf85931a193f765688c9b189631f4098900112e6335c7ee82e117423b345938efc9657296c5954d758f8237445f18ef094b7291c64d8c2314b617e46ba8df30d1e06a481d8e8294b7326c6118a33145e29dc5398e1d14b63a7c5fe8bd919c638a281dcc2f19c52cae64d8ad1146a3e246128c910ac6074c70b8c2315e20e3c61c8c4b18fa031c5958c9b189631f4497813120752cae56b905102ca0ae44e68c971b0e29b47048ae30e9a2e84778800919da2f84595864f173230c40e2855d1b412cae82882b91b0e29b47048c9b18460964714847315a228d47c48c251922158c0e98e17189631f40fd8af1071e40044b98dcb165641442398dd11b9605944e682b91936312c63e80c718462bc45198a2f16c634fc004868719da39242fc84570a4a37cc7288a6d10222b8c5d0835d1b192cae55d8b2b20a20ae40ac8c9b184628cc5448a2f150a2d8456f80090d0e33b472485f91ff637cc1708a6d15592cae7668b2b102235cc1468afd1b59361e6c385f902c22fc46f94d879936308c5198a2f1c3a387c6768bcf1be610b47784bf197863bc2556cd6915c53fee5bd85f91ad940ee4ec904b9642405e7c6809b1ded32565048c9b189631f43fd89dd1ee52dfe59a8a0907ea19bc71f503d956637427a5cc9b157a27746118af1071e30e46258c7d0ff63d2a802c7fb0262304c11c8f0ea0733f448008973207240147e89039200225cc568903d17ce2ef45bf8ab6a07b40e4800897315a22ef47668ab7134e326c6258c7d0d7640f455e89e902ce363a802cbbd156e276c8008973177a2b445f38c9b18462bc41c78c391922158c0e98ec31c2e312c63e892f196e28cc5178a7714e640144ed8c9b18462bc41c78c391922158c0e98ec3146628bc64a8c9b18462bc41c78c391922158c0e98ec3202e2a7c64d8c2314ee29cc5b08adf198a00243438e9f2096394280bcad71936308c578838f187232442b181d31d862a7c4ed8c4b18fa24bc35d8cb714ee29cc80b8abb057e40ec64d8c2315e20e3c61c8ec30e1e2f5461786b71ff62ab281dc855135640ec6f24c95957a325464d8c910ac6074c6118af1071e30e476189db189631f435d900114ee29cc1808bf11d96361c56b8b611a7e00241958c9f1d3e11cc63d841f176e3a0c5038457208241346e84c9598621e3c8278ad716c234fc64a86870656327c74190431c91401676690051936308c578838f187232442b181d31d8629dc5399053193632442b181d318462bc41c78c39189631f44978cb720022c8c80b8d5d1ad63bdc7908abb1d962ecc5c28d131c563fea829cad720a2091c15c8c7b1ff6414a802cabd200a2b5c828824708e631ec5cd84ef083e35cc5db8e29166e281c24d8e3f1de219bc3438abb1c92115c6e88b9908c630c418089a2a0a7107c71450519936308c5198a2f193e296c0b08ef09c57115c12c8e2aa09f326c6258c7d125e32dc7d58b211e01413633782bf1575361e18089db1936312c63e892f0d7632dc7d590411dfe27444548d86986f0d745718c371b79412e20f8c7a955b372c20f8aaca0933fe456b5045969e34fa5f8c30117e12dfe4d38b7f193632442b181d31c2e308c578838f1872312c63e81fb0d7640044ed9037208a3b2c618904913b6326c6258c7d125e1aec5919046a0932b5c0b08ef100123f3c5cc838508c635cc55d8afd165636b2823cef711523792822c9a7046a363a802c9e72009410e23984571ba1410664d8c4b18fa1fec6cb89fd1b2940fe6278dc2a07b269c64d8c4b18fa1aec4ed8de52077)))) (q (q (ReplayFast.packedGroup 6 0x3ffc6128f88a08341046868ab713b63f546c79039184a364470189a503e214846bf50419f923d4c63c900115a2408455b89db1fda30947ff8be70d763f6c7654c7198e236f2657c4af06ae32ba71fc4af0712365a822c5e9115636ba6c6d03915a228d46c690451a1a2adc71f8b9d208205847789039201a29dc53980090d0e3a7c5fe8d7119ca31ea6c6cc17204630947c45045a072411460b9023184a3fb2822cfc91ea631e4822903920422adc71f8fc91ea6363480d8d8d2072408455b8e3f1f923d4c0b38ddb18ae32546124ddb8d762b445e08a351bb6315280dcfed184a325462b830120362ba2822cfff184a3fb280dcfed207218941c78c391e822b4480089db17ce406c7654d8d9b1a411471fcfc91ea631e45688a351c7e1aec7ff8c251f1138fe71f90391a1a2adc7ea8c251b22380c4ed90249c7f38fc7e48f5318f23f2c7ff8c251fd938fe7e48f5318f238fc7ff8c251fd9339652a90391f923d4c20f8e5119ca3ec47ab809318ae2ed48098c2515a228d47c44fb194ea29dc2c48fb0a083410481c8ad1146a059c0798f571c56043452a90391f923d4c8268c25192a315c82990429c57305c8118c251f11414e54f80090d0e327c5fe84731c123804390841f1ca1410e5ce81611de141365688a351f1141065ce903914ea29dc806816102ce03cc7788f57001216246b88dff1bfa16cc0868abd182d40966c789a503e214846bf4aad99862b8a701c9bb2029406e0828c25207218941c78c392036380c5618d1d1c2e074c2b18c90a03740044b98ad117321e3c80d8ecc9bb7408455b89a7206d41168008ad1208a1aec81c9021156e3fb46129023182e376c4db903920422adc0798aad14f629f46a58e011c2e15146b89024955b309481c89b71586347470b81d30ac632426edd02d13b604144d58de4a08b3b2c5f349e98f1e324a816d02d17393f2e7e48f5318f23f2c81c9021156e400456886bb1fda309464a8c5713d22f9c7ed8eca9f973fb46128fff0d76408455b8b9d20022b445f38ecb1f9626ac4d3902c9b1b3f247a98c791b1a1aec8108ab7207240344d3900115a22f9c81b8eca9b1b3ffc6128fec98e3313c0044e3f8d7640e4806900115a2408455b89a71f963b2c5f34d9393d627c410e4b0f961e2c3471c4c7394f629f47004d3d88ae3a0269dd00112e62b4447584f71d9a34ec7e64d91937240526d3cff31d9940ee5918ef6973b3f247a98c7915a228d45ce8fff184a3e225edca4714ee29cc2fc8bdb1be61a3c0d4903b15992b76312838f18722b7470b4bd794ea29cc5eb4c95976a404a5cecfeb02622e72686d00112e62ef27eacad1146a3e2262fc4a503761f4c62f500d8c4a0e3c61c8cf31d863d126c3c1bb0fa632ba5ebc78f1b852ba6312838f187233cc6188f4495bb347456189ed137226ec4f88f2915ba13440f84ec5996e0c2c27d8f3a973b277c5908c06944308bc67b4fd7977a2ada81cd0391936308c578838f1fae28845ce8ec5148e2ba45eb8abd0bf6325c70b81d31b0e4032762cc9b18462bc41c78c391fae3b0c0e98563192230945688a351f112f5e5238c9b184629d453b809117ae37cc552868f179638a45e88fb18fda37fa5ceca212072326c8008973173a3f5c7d88c9b207228846258ec5157641441238a7714e63f5463d8b9b057232dc6868c7d11a2308c578838f15a228d454f8ce51c1238a42d985e1192a325c6b984bf1042369a64ace1703a6158c6488c251f112e7655e8665177a2ada7eacc2315e20e3c61c8ec303a6158c6488c251fd940b653b8a73153e2154123870f193e30bc80fcef10e9a3822762cfd71f62288481c8c9b189631f44688c2315e20e3c65b8a75146628bc53b8a7316c634fc0048687193e3a7c5fe8d711d8a31ec5cd8e49203e2af481686650bf62adc7ea856303a6385c68e8c970b1237fc6fe87ed173a0acc7148da71d8e17844528d729d8b308c578838f187228d47618cef03a6158c6488c251da2384c55b87c90cca23f47628abd192e0d7464a501f953e382457185b306ba407c0e985631faa2adc3e488fd1b21407e61c901f1c2d32562d98e069f633ec46128ad7164232527d8cad1146a3e2261bca7514e62a7c61b4d91992e31a25eccbcf15bd28867eb8c9b14422af45ec89dd2072312c65b902d18462bc41c78c3918fa36442b181d31d862bbc82884491f623f5c6c88c9b14422af45ec8aef20a205946118af1071e30e42b181d31d86385c81c8c4b196e40b463e88d1146628bc5b18d3f0d0e392469e8e2918e62db45528b991e2e2e6c6c94fb195763ec470b8c7d14f22e642f488211ae630b45cd85e1176e281c71f4d3d93ba312c63e87fb18462bc41c78ccd19f22e8c3558c971222162469e4c73800a326c6258c7d0ff632dc6118bb31c520e245b689cf174236c25ecc9dd2072326c6258c7d0ff632dc5ec80ed02de2ecc67c8ccc94433f5c64d8c2315e20e3c61c8ad1146a28845748ec303a6158c6488c251f1134364b388ab1a1940366798cdd16423252574ca9f15d22f5c387828b2019288664d8c2315e20e3c61c8fd71b22158c0e98ec314424144123900112e62ef455b89db153e312c63e86bb14ee29cc6c789ab10a936465688a35192230947c44a219936312c63e86bb200225cc5688a351f122ef46128ab715ae276c5ec88a91afd) (q (ReplayFast.packedGroup 6 0x41b46738df916b630c45cc88d916fa41dc7638c5b1ea141e680c8ac317d62efa83bc98319ed41d64ed89a5020a13c46f2503593b6269481a4fc393b22c8c7e18df9013622b47448efaa02f275c0978471202d33ce4ae8cf2978b291c2b587791be62f146e1507393ae2c9c7c54cd595763dac07a8d6119a93e8e5358a671f453e961c28fa4a0e336b46fc88d91e0941be5938aea9f2f276c6a28efb1e0a1bf47cb8556a0db2c9c77e882919cd3386082883119c141ae5938d45099a3a244568df8a0d31de46bc899b001d3f065918d5d1f82339a7e1cb231f863bda833c1311df9419663a8f5ca0c72c844eb8d451a4e3c82830cbaf003a336a7afcb8f0a5128f655f8a3d1b81414e63a90531e723d7c72a5053a0a6394a82fca3d1b85417625e80351e1d416e31c8adca0b32bfc715505796c208bc31c8cf720ab33046914f1b960e3c6a4d1c101046639f27aecf5d1bb52cde5f58ddaa0872f04829cf5d1d9d41364aa8d069c570cb47314bd98f022f627d8c9db1f1e22a404d8de51f4234a402c4cab85f632aa818c1711901404e58e8f2095bb0c146b24cab94d6299c6554f8f934a2c844ed8ef705963ae46858f8e9e0f216c0738b8f10aa31ec5528f069a772bfc69d4cf3855639f269dc32d1cc604bc6034d69953e2b8a7cececd1e723e726edcacf1c2a3b3c5f38f38a00b3bdc80dc6991df140e66508ec09b1b3de45f6503398ea34546878be71c2a2e7460d4d0f9ef2343a80ccbeb1e5533be312838f187233bc7618d1d1a962b0c7958c1b18ea2f925cecc7517c93cd679a89731d993f5e01f8b571686332478b4bd9854235f2800c6fd1af93f2e7e5900115a22f646ac900112e613c47eb4bd99d962f9a7e5d00115a23f2c8108ab717b240845ce8ab697b32f646ac8745182e400c68e8e1703a6158c6488c251fd92f667658be69edf002c7b74b9da0022b445ce8d5920022b445198a2f084a3fac7f38adf0d0e327c2398c731c912e767658be69f973f2c8008ad1173a326c611900115a228cc5178fe717b2387a5cecb9d1ab2109480c9032973b3b2c5f34fcba00225cc5de8ab694f31e046be4d9d919213dc6ce4fc994163c627facff5157533962398e009ab335646728fc91ea631e4800897315a229e47ff81311f963b3253ccad1146a30947c44d5999ca35645048a79173a36347e48f5318f240e44ee85f918ee00246768df105c22ba437a901b1ffe24d4802501b95a228d46128f889fe717e463b8bc31be533966728fc91ea631e47ff900112e62b447f98a791b1a17e47e48f53207235646728c9518ae31e47ff80c71c06364480d8a55173a2a245428c7700121a1c6768bfd1ae23aa45e38df31be2273453682e11eae2ba4286851b1bb62b8c69d8d689fe73fcc7664d5994f22e746c69039201a05842fc8a471be606a45e78ae097b7291c0b085f91be606a45e78ae099cb2b4451a8c251f11406e53c8d8d1f923d4c81c901b19ca408c64a8c1718ae2f6c5ce8fc91ea631e47ff8131207229e467f8d8d0bf23434004832b19da2ff46f98a6d1c1209645668d5914f22e746c68fc91ea631e47ff8131207233fc68680091ae227347ab872b0816295467981c515ba3d126accd59202933965688a35184a3e2280dca79173a363481c900d02c217e45238df303522f3c7784fd5894a33e44e78baf095e2a9c640502d96c231dc6608cb894f336347e48f5318f240e48008ad114f23fb46128fff192a04c43fd902d18ae27747ea8ae9203640e48068a4719ca2e7280dd01b1fcd33965b082e119c940b681c900d148e40b280dcb27180d339656d8ced19c93f565ce900115a224d47ea8ce516c2406c7f34ce5801233645ce4fd593ba40e48068a4714ee29cc6768e9f1ae237cc42a8fd5012227547ab876b182529e67e48f5318f240045688fed184a3ffc53c903919ca3fb461290232026305c2868f57192a3f247a9858f18ae36348188d71139940c60048adf173929e67f98fe69f972c9c4f18c06a0273f247a98c791fda30948098ffe97bb2b7c1708bdc99cb3f247a98c7919ca3ffc6128feca04b3ae42ca502f8c2e2cc44b38bf49bb736746d084d10f4e07c2672cfc91ea631e481c8625071e30e46728f411fda309464a8ddb18ae40bc50487fb13ba25346cb4ddb95a240046ed90391fda2b448008d8d12e640940048ced17fa3f2c81c8d8d19ca18941c78c391e823fb481280091ae227347ab868714f240c27e5cae91f963fcc1708ecc9f972b6c6f88a6d051638226edcecb17cd40960988d0d173940264eb851b1a3540c681c8c2511a21cac7e48f5318f209fc6d58617206215748044d2f93ae181c6974a79978e18941c78a7914e62e6427b902514f6352c6148ddaa04b28cc5178e489bb735cc70b501b964e278c1ee8efc94432d6c5104ce5a0723fb461290232026305a6bfcb271df53f5653a8a7717461aac7ab80911bfd404e7f68131173a28cc5178d0d0d0e327c2398c731c9134366128ef1045e3514689500981461b2c0908d98a0832ca437f8efc9b1b40e48108b9d1f923d4c5688a351b1a410455b866511fa3d5c80481610b12343462b8bb5202630947c450099b1a410481c9021156e2e7c312838f18723d047f69009184a074c2b18c909a1b2e7453a8a770b6637fc0b28c9f1de141067e48f5318f22b4451a90410d76) (ReplayFast.packedGroup 6 0x3e443b18a471be6003c6308987178e1a3c73b856b1e56306c4f589ef1a3a34847648bf71a8a04c40978f4f1cc232747d2848f1ae62f145c48cf49f233b1c7c88d4513023a244568dde9f232f1c5ea8e771e56306c68e8d2117ee0c147c88e7516462cb451189eb13de2bec58189931f8604c4435812f1d123ae47a78d891cc222b471e8cf51bbe2ce45c48b7d1842268c5518b8f10a93f0e4ec8b23180d3e466b98fa5193a3d3c0988c049f3730c46038b230ec632446128f2b1836291c57d8d1d1a420e3c098812f1d123d3c73088ad193a2bb46ef8d7316fa37cc2778bcb08e63edc7cd8bf713023b1c2928e00a0fb18941c78c39187a158c8328e171a3a41e483e8cdd1f223f0c4ec8b2314aa2b3c6488c2518aa35741658eb9180d3f0e561907f136e0d4c4ec8b2315f6263c8318fc31e0a2a5c43b4f918c4a0e3c61c8c3d20ca385c68e907920fa33744ec8b23208e158c57d8993132233bc6188f9114aa295c52c8a7b14fa29fc5408acf1b1a324456c8c25188a3f0462a4f9195863cac6488c1b184a3d0c7c8856b0ec6291c8318fc317ee2df446c830520d23b1a7c8cf91152e22b27cdc763148e37cc4c38bd50d1e39d451182fb1f363a04552810d1ebd3b263b183051d91371e5958dca9d9315ac523884920d131fe2528a13142231fc5538ec8a0db41b422d4e2b871e30e461e85630ec62aac5548a7d14f634746908b9906a61d3c7158ec71ae632746e38d45026232cc7cf4e2b948e2e545958df2a04b40946734dc59922393e6128f26a1133cf463c4a979d12301a83eccef208e18941c78c39187a158c4c890651c2e41f46488c251e862a5c57d89d7164e422468e838f187230f42b18f2b0ec6291c2b58d79001e2c9c0d48bcf18c2261c3478c1b15f62e6469f8b5b17ee351474488ad1bf22df446c8cf31d8e393c3bc8dc4a11336b44568e89180d2a5e618907f0ec6309468e8d2106a623ac7638fb702c22a5c64e907b1e9d41f667790470c4a0e3c61c8c3d0ac6419470b8d1d158629545678c91184a315483e8a591322295c6c68ad9071e30e461e8563150229fc53e8a7b15f6264c70b8d1d173231141a9874f1d8e35cc8358dc6a0fb2bec4eb8b2719ce22b47448c06a0ff2bec4eb8b271b5a22b4836ce89180d2a5e5238f970d1e37ca7a1cfb714a629446c68ad89b8b173c6e14dc7977e306c53f8a7d17ee2fe41828b5b1b8e37143438cce9b8b29fc53d8bc71c9e01cc6144dc790920f6c1e98dc71bc23abc1de4c4597321d8c5238e171a3a0e3c61c8c310ad635e4644868f130e003c3e78c4517aa318476385290ef22a8c6e28dc1152e3d0a823c625071e30e461e856315f62c0c4c8898f20ca385c68e9079208e18941c78c39187a158c57d899120ca385c68e8d2119de41b45618f2b1922306c61289d7164e41fc5a78b5b17ee3514098812f1d123d3c35988ad1e4e343c4d28e6320fa221c64e8fb714a629440b08d8d15b20f2c8448e2b0d1635cc61084ef210a2e641a98f2d1d8e3e5c1b650859bbe260476382230a4a3e5c1cb8b94a0fb26447938d0f15f6385c68e838f1bf236b45be89811d8e41f484281611732396457d89911c2e34746908c39186242145298a511f1236346878ad9134a0f2c7318de50f02325c1598b9318b541fe1c78c39187a158c836907f02c23d0283fc38f187230f42b18c91184a41fc59389d715f6264470b8cf70d0e33848418fbf1f12343c4d288871a761aec0988e2d1df63bf437e81bd1af934ee1e58cf706562c9c7958c1b13de27b457d8d1d1a420e3c7a78c9d1f2e3b1c1a98d3b1ae613bc7398cf71306358464f832b0d0e2df44c08bf715ba3e6c5a58aa51e2d39ce6ef83d9115a16547398e8915f2383c0b98efc99c30e3c61c8c3d0ac63244612907f19ee1a1c59389d715f626446708fbf1f12343c44390811ff622b47448c0699c30e3c61c8f40a08f33745968b2313b2411c4c88a55159e32446128f8918aa343c4d28ce0a08f2b0c4db8a11192230947938d0f0ade26948238dad1bf223647458d8f1bca22a425686fd0eea40ec3c08129059611c43cb8e6d1cde3af457c89d320fa3c1478589fb1dba2c5c4be85df1b753a2e4ec86570d6639b47458f211e09411e4ec88ad0b2a3a2c6859046a1170cb457690879d2601b2844ce171a3a0e3c61c8c3121120e3c61c8c311732421c61686871de142266ef89811d8e123c843c1d10a4a2e4e5288f971bce0e5c46b86e11b923d442778b92a10b30e47a0508398723d02840c9d70262301a7fdc3cb19ee260c6b0832b0d0e3cac60d8e171a3a34847a78c9d1f2e3b1c6168ddf16fa26045fb8f9b15ba2a9420f8b4b1e393e5e0e885251d0130b65cc8bc71c86385c68e838f1d8e293c3e78d7309de30b27cdc3cb06e63a0422b8e50a0ff385c1c78c3920fe05847a0507f964e275c4db899120fe294c5288f891b1a343c56c89a507963e6c4d28b2713ae2bec4c78d1d071e37e46d68b7d11b23b1c7cb8e890d6637943c08c9705663fea83fc38f18723d0283ec9a51b1e0d6c731507b964e275c0988c069ff73fec6674f9b915a16547448f9a98b7327407089f31e1141b657d89911c2e34741c78c3914aa295c52c8a7d14fe2efc5678c1b1922309462a8f8913ae2c9c6c68d0f15b241d44d284f10d66254c02c906b1d12398c75a8bf717f2))) (q (q (ReplayFast.packedGroup 6 0x3cd44eb8b27180d3cbe5188f2e9f8736b446c8df89c1b2c9c6034b398ac6309c7be4f9b934a264c4c890371cc93f065558aa91966348464e8c7918993e664ed812f12a63e62836d0651c2e3474312838f187230f42b18dc5208e41e46778ac313220e3c61c8c3d0ac632446128f431e923cac60d89b71c2e41b44c8838f187230f42b18c91184a3d0c7a48e171a3a348470c89db134a3f047cd89a513b60e3c61c8c3d0ac632446128f4917322ce466e8e0d09122c847e1838f192230947a48b99164226944ed8f2b1836284c50889b7131e34746908a391b8e35cc5a18f911e9e32742778ec91b9e2d445ae8bf706ca3514435812f1d2234a47358e6d0f761e5c77c8dcb0d6e390c5e38f2d1baa375c6108a4f171234bc5028b971cc61b8c7818b090ed23492706c38f187230f42b189db134a2e6459c8fb119b93e6e7cd908b1ae6054408e8ec71c1a1f247608e3d152e1aec0988d7d0dfa146c7874e0d987230f42b18c91184a3d244d2908b1ae604740f289ef13da34746908c9d1e9e171409c8e0d189a02bc8444f9b934a276c1c78c39187a158c59c8cdd134a276c68e8d21071e2c847d88dc71f2212246b98f4f168632742778dcb0d6e2f1c79689f318413f064c8838f187230f42b18c91184a3d0c7a48e171a3a34846188fc11f36050c1c78c39187a2e647158cdd09122e640a1838f187230f42b18c91184a3cac60d8a13142234746908c2d16ca2d745fb8d4502623d3c64e8fb708fe2afc3de815b1856313c7218bc708e63e946e58dd11ae6107c2928457204a3192616cc25185a34746908e191d822e640a1838f1e9e32746848fb7079611fc65887bd02b6225c6278e43178e33cc7d28ead1ae6173c6528dc318fe1de48124f9b9f3632446128f49028626944ed8a1113d627bc4f68b031a3a348470c8e2b0f1e216c30d8d7315fe34145e282f9197e2c4c5868da504da23542e48e611a162be42198d7d034a36a43ba8e8d1dbe3b044138c7f1a1132fe4d28d1d1a42386465f89db0d7604c46be86fd1df532fe7608aff134a276c4f589ef1a1231fc59a8da511aa17247448d0b1afa1bf477d4bc59f3e32727cdccdd09123e6c3c7885b0c3632746b98aff1a0a3e7a7cdc143187230f42b18c91184a3cac60d8a13142227ac4f78d1d1a422c847cd8b6516ba2fdc6a28131025e3d3c7308c9d1f6e11fc55f87bd02b630ac6278e43178e11cc7d28dcb1ba235cc20f845715fe2f146d24f9b8286276c6128d1d1a4238646168f4f193a3edc1e5847f19621ef40ad8897189e390c5e38cf31f4a35cc57f89eb13de3b047568d09194a301c63f812f166a39846d24fc19a3a34847e08b990f1e216c30d8d731f362bfc4d289db142227ac4f78b0316262c346d2826d11aa172465f8f4f1a162be464e8d8f1bca069433287751db63a327cdc9a51a3a348470c8f9b1d822bfc4d289db13d627bc6848c7f166a369446a85c91d12342c6f286fd1df53f0661c8c3d1322158c6488c251e86050c4d28c391f8231147a04fc19f623372836cd0f148e1b4c3b1906d071e30e461e8563192230944c88f430ec61b4c5238f2b1836347469089d71af21a3c4c3800f17aa39145798fc117321e3c42d8d7315fe405c8348cdd1642266c783501793d627bc64e8f4f026209b46d28b13180d41b66f78c310d1e003c65d8af313ae3f045cc906d148e37bc0d48bcf187231dc7a0506d99ba2c8483690170086266c5fb8b5d0c72348c5a4905b05f63eda80bcf2b1836405c8318e6117ee2bb45ae86391ebd406e1b2901b1e413d7e6b98b431a453c1e7838bf69337418c34c8d269e0f1e3c73a8a230c720c144d18f071335349e4eb83651a8a349c77c5069948e2f727e0c38f187234d47a04a9798fe342271ed0410dfe3a2402981391b41422e57f908a9f8726944ed838f1872371c7c88d731e9e3b2455f847f1e813b2661584731a3a348464e84ef1b953e460988c069673324461289eb13de38ac51c8b3916c22d0c6e782f5179e31dc7db4b399ae60cb457f8dc715f22c4c2e48e0a9b8f41640978c06978b2cd46324c2d82623012812c4ab1d8d38ae61c8f41188b11fc63b8cc1157d3e6e4ed86bb0262379437e8efaa0fb18941c78c391e462b0c52b8a591a9a36346e28c3d0ac536366c6899917d93c8e7918c25192230f42b1504799de411c312838f187230f42b1899120ca385c68e90791b8a41f47cd838f187230f42b18afb1322385c52a8a5714b229ec53e8a7f15022efc5678d8d19222b646128c55102e036466e8c4513ae2c9c7158ce7115a3a246034c458ec6306c5238afb132631146f981a9179e28845fb8b27204a35127cdcac3192230947a18f9b0ec60e3c61c8c3d0ac632446128a471f6e05846f981a9179e2b827cdccdd164627640a38f9b071e30e461e85631c2e34746908b99185a0d4c3a78ec71ae627645918763148e2f146a281311e9e32742778dc71be52f163b18c91184a3cac60d8a4717ee301c0988f4f193a37cc3478fb705f63e5a616cb9913b22c8c3b1838f187227ac4f78a4715f6385c68e8d21186215ac6f98987001e31846168779178a37045c485cf04f22e846b98efd026204bc7a78e6118422ce47054c2d9c2e34746908c2d193a3d3c0988c049f373e6c5918763071e30e461e8563148e2bec68e856b1be61a3c4c3800f18c2) (ReplayFast.packedGroup 6 0x37146878ac314b2295c6c68ad9177e306c53f8a7b19de41e44a98e7d0d663a2402c89db0ac626a46658d4519ba2fdc6e684d11d6e301a757cbab19e2271466e8fc118622d847574d2f959e158c6488c2518aa3df44c885631b8a343c4ed90750d663a247d6508ba11635ca81cce190db228245058c2118a240e27d8c9a91cc604bc6024b4b9cfa04bc60250719a8a41c2757c78f19253ade5888eb69b9b18e45b08e171ae62d0c61c8c310286216c6e6815b05ea2f1c7578dd516962fe482d4fad964e301a587cc751eb939f64d4800b15fe398a537c1431346225c6914a7993b603cc53c4b79965a26a45818a090eaa34b42388efe9757109481a4ccb9642276c41884251dee332c81a4e9d98ea410a71dc9db1b1e379419386fd1c7634a477d4bd998ea410a4e2c9a7046a27126b7ca0d1c7141965ae906499b32d8466c4ff39732186c6518b35191d41b6653892f17663eac6234a39803a3f7a832c6391a4533be67790651c2e34746909079147241b45138a69145a29945188ae71eb22b642b18c791fe629ec5408aa915563fbc6598c91026230943b28f7b1ade2b9c2b18e171a3a3fcc6488c250eca2aa46908f59200631e45558cb3125e04c435d8bbf18363fbc4e08a8114fa29ec52a8f3914ca29a483c8625071e35145fb8b5d17b2276c5908e9d1f192f6666e8a7117f22f640988d4513b61aec68e8d211eb22b9c2b18a6514d229c45fc8bab1eb62de462b8a9f14de26ac5878e7c97b33ea45bc8c57153e29bc77989ab00122f645fe8fad192d35be6988a471ade34746908f5918f22de46594d6f98ae2a7c2948a6f048e1c3c5388bcb185e33744ec8b211dfa37cc5d0828b1add41b68328e171a3a28e483c8cef0c4a0e3c61c906d14aa295c52c8bbf183641f44c88c3d0ac637146488d8d184a2b647d88b1916c22d7466e8bf706ca34bc6878bfb026235125fdc6d30ec62fec4e08aab1552385c68e8d211c3232cc7608ca11a8a349c6c3886a9cdb32cc3fd902b094239b2668c7c919a23f6c7bf4f8f9f1e3822668c7451efd2ab65548aab196604c45d08cfd191e2ab430d8b8319a22ffc5798c611d3230ec5ab8dc119d637344b28c98a0b32fe45d54e6d929a273a695cb1f1a553a7604d8f851ded39f66be82f91bc92eae3c78ccf17c62e527f9ce171a3a41e4312838f18722b0c7f98e171a3a34847aa81311e56306c573856317562d746a28bf697572eac573838f1cfa337470b8d1d1a422d547aa4bab97560e3c74e4ff39c2e34746908ae71e5e291c7aa8131180a33747f98f4096f3275c098905c9d3b276c70b8d1d1a423d540988ae71f162c8473e8cdc953314ac5714de3883e413a5aac131181139f670b8d1d1a423cac60d8ae70ac63d6461c8f6117ee2fe467b89831ac232ac7a04b0f93b604c43c086fd0eea325c77d8f0f161e2e8401a89d518ae3ebc7c7ccc31de534be6978f8e9a5722dc68d4fb1a0da296452b90651c2e3474312838f187230f42b18dc51b1a2b6483e8bbf183628e483c8cef1f6234ac0988e7d0da635147cd4e7d99ba27643b186d3148e35147c68bf7170218e46f7868f130e003c65d8e7d15e6348c5aa8b531692416c6f184a91532392c5518e9c9a57296452b8d1d0ac637146c68ad920f234ac3698763148e37bc0d48bcf1a7d34ae66e86d30ec62cb468e8d2115522aac6598bfb1c323b0465089dd18f231345238993132227045408a7b164235e44c38bd50a522a8c610844d1dfa21ac6c38d2a9f6341b48328e171a3a2954312838f187230f42b18dc51922309483e899120f2343c7d8906d13822aac5548a5914ae419470b8d1d147218941c78c3920fa264461e85631b8a36346878ad9134a2de465986bb026235147cd81431f522f647368c9696f326948368a5914ae419470b8625071e30e461e85631b8a363456c89c1147233bc5bc86bb026235147cd81431f522f647368c9696f32de470b8d1d1382296452b8dc51b1a2b6463c89a513b6264c4c88a7b0c4a0e3c62690591c2e347469089a513b62a0453f8a7b0c4a0e3c5c681431f362c7c6a2904710d604bc78182f91f821e3c6448c8715fe3b246104f03934a276c4c98991138227144de50599f523e445ec8c971cda351409790591ae639946788fc103ca324a7d8ccdd1a5e264468789a51f612e5e1418fa69a5f10947d34f2d971238b2721c5b31329360e5be89371b06106c7634e6d84662efc60d8a8114fa2fdc7cd8a21147600246b88dfc97b3276c5ec4ec9834a398a7cdcbbf18362fdc5fc8a2120ae260c5a48d6120b52de652c8a571b8a363456c89db132626444e08e170c4a0e3c61c8b79134a276c4e08f911bca3e6c37e812f0a363c3a5bccc3116f22c7c6a2904710d640d44de4b79977e306c5fb83050c722fe44d289db0c4a0e3c0a18b791bca26944ed8a8114f6254c8238b111cc62e2463d8247193e3bca7c8c6b31d122ce625e851b1e1d2de65408a7d16f21e0464b81011d0e05946fe50478d663a24603506da0ca385c68e8625071e30e4561906d1e4528e68328a3920ca385c68e907d0c4a0e3c61c9047187a2ce2537ca6f0a51371e06c8f7e955b2efc60d8bf9155a3bca51cca3915ce158c6488c250eca3ce47f38aa91c2e34746908f5918f22aac659813113ae2c9c6034a399c2e34745618e171a3a34847aa81311e72)) (q (ReplayFast.packedGroup 6 0x25cc6e28c08988b2dcc76b502d98ee260c5798b6108fe26a40a1902d188a348c6b98b991602002c8434d7b9ada3d340988c069813294c5288d8d15b218941c78c39187a158c52a8e171a3a2b0c6488c2520f233bc6048cef0c4a0e3c61c8c3d0ac6295470b8d1d1586294c5288d8d15b2318c61c8d7b18c6324461289eb13de385c4d48f3f02c2318c1e58e171a3a34844df8a531f823d3c8148c9d1de200247538d711dce41bc64b8101021a37f279fcf9d028631148168f3e9af730c411a84d11e520e047448b389813337463189bf18722c8471d8f9d1d7611fc70b8b4b1ae6318c68e8d210286216c7a8899f16aa2e344f889eb13523c947a79039181234a44a04a7981e61e0453c8d7b1ce2195a75dcc31046a13447948e8f87023a246034d8f914212247948d8f1d1e1a7a81fcd6d1e9a04c46024f51969635cc42d814313523ec45c48f5114f2325c0808abf207e1ef27a8c6b31d123022587cd6d161e3d3271dcb2d15f615bc71d8eb500b13cfe5cc8d731f022bfc843d08719e941be4d48a790d663a24837502995f626a444388a11d6a01646c74c899d12322257aceaf15ea2fea692c6711b6135b66268c9c96f72dec3c78d6c9d3b02bc6d14beb97d63b3a7d0cc751bb62f9460d4e3b9352276c6f287750dfa2c0c5908e3b1f413ade75b907d1a3a385c4ce8bef1a9a3a746c64a39941a286c1db4d9984123662809c9d9202535ae08082331bf93c066478b251e0235ac51c4eb79d6e18941c78c3920f231d467789a91a4a04c48148f3f1d6e18941c78c39187a158c6e28f511d761b4c83c8c751c2e3484692862f1e822b0c53d8a7d15522efc8448c1b1922309482b906520ae3adc312838f18723d0475d8c3d0ac637147a88f3f19de34945378aff00162b0c5df8c1b14f629f48448aa90ec61b4c83c8d210ac6270c4e38f9b15fe002c5618b8d04da18bc3128b1f116e36d45628b0b147a2e644a38ca31d8e11841fa88b90e222ecc6354a3d8262275c6958ba10da628f27cdcbf70c723e6c4e389d70da609b44978b2105063be47818ff30f7a33b45fd4ff3957e186c7f98c8f07ea05c47ef4f9b96ba3e6c66e50659ae62d0c42d90650da6412a832ccdd172e3c0c83287bd19da2fea832d06519722afc5fb8b6516fa24dc45b8365191e2b143888ec6a05330c44eb8fc71622301a82bceb70c4a0e3c61c8f4115862efc60d8ebb187a158c6e28f511e7e33bc63186d320f231d482b8d24a0972d8465c82f5179e2b7a51ecdf1001e2bcc6308a3ca0af275c2b1892f02623e0c6a28b4317ee415c8258cdc94df2b3c6138c549d7718941c78c39187a158c75b8dc51322343c4ed907918ea33bc69286bb1d7633bc312838f187230f42b18eb71b8a26446878f3f1ea241e463a8d2518c6385c4d481310d7618941c78c391e822b0c5df8c1b1a8a29e47c18bf7192e2d0c5374ebb986227145678c91184a3152537cb5d0c720c145374dc197ee306a79fceb70c4a0e3c61c8d251e7e18941c78c391d6e41e463a8cef1a4a30f42b18c91184a3df44d68c31177e306c6e08dc51d763d4279fcac320f63cfa6c0ca0913ba36025bcc53116e2375275dc5631922309449781311a8a2fdc75d856b144200246768bfa9d7733746ae8fa69b8318941c78c39187a158c6e289910d76343c5678c91184a3df483a8c549f83276c0988fac961f04c46024eb79a3a385c63a8f5c9a4b349483e8d1d1c2e26745f78e9d20e336346a64ff196423fc2759c9dd20b93ad66948eb51d66263c59390709a4b18941c78c391e82349475b8e171a3a18941c78c39187a158c6e28f51161e3f0468e8ac30da62fec5e5847318e53f0675b8e171a3a2b0c5678625071e30e461e85631922309462a8d211c323b046848aa919662c3c6e28f511a4a41e46778fc11b822c3c75b8e171a3a18941c78c39187a158c6e28f511a4a1b4c5fd81a9179e2b7a6e0ccdd172e37047f182cb1d7620c468e8ac31a423864760862516f232843b181290da634741c78bfb0d1e003c5e88af31c86325c28680a32052360c5cc8abea1131b4c3c78b2a9c872a0453e8e429c7b2dac76b507f90d63a4465785711b2d349675b8e171a3a18941c78c39187a158c6e28f51161e3494312838f18723d02692cacf1922309462a8f7d0c4a0e3c61c8cef1c2e34745618ec914fa29ec6928625071e30e461e85630c4a385c68e8ac3177e306c53f8a7d01b2275c83f4d259f822bec4eb8b27190e339c5cc8d24965737245958bfa9a4b2fec5958b949d9315ac6188ccb89a22bec4d489d7164e398c6654e879e523a4c34f4f518c4a0e3c61c8f411586295c52c906b9b1a2b625bcc9d91412163c5bc82a91b2d41fe57d87631c2e34741c78c39164e41fc8358c3117ee15ac1828c871bf23f0c6d68b7d1d8e3d443bc8e86990f2c9c4568e89180d3d465cc89611d8e21247a84e879d0e1b8283fc8eb20fd322659189df1df53c0e7cf8c9c9b830c2c27d8c669a4f28242c78d9697f71d8c6f84eb798ea3d726e6c2cb1d72301a665c12f180d3abe0a1878f157d38ee71d8d2f9cc604ba587cb0f1c2e347483e8d2f0c4a0e3c61c8f409a5f2c3c312838f187230f42b18acf1922309462a8d2f1c2e34745618a7b132218941c78c39187a158c6e28d0f19de26a483c89db1d5e264470b8d1d0c4a0e3c61c8c3d0ac6) (ReplayFast.packedGroup 6 0x418466d8aa720613d26779874d1c0d32ee5b888371a8536064ee858f2056349c6c08ba3192e02444ca4d9f925e35747658be69b43368420a8d9e9c1b04c44eb8e0c93cb17e46f84f2f8bf205846f981a9179e2b8259bcc75166d340e6818c250eca3e847fe8f391fce04c44eb8e0c9d6f3e843128eb71e5e279465d8ae70ac632446128f491e5e270468f89b51ea93ade7d08eb714aa2b0c68e8e1718ea3ce47c38be5183532ee4e08d1f1eaa3ce465d8a2b026226ec4dc8f8b16aa1ad265dc9c11a3e3d64573856314d6299c5b08f2b18363d845fb87ab0b0a359465d832b195127961c78c391e8140de4f08fac936b276c0988e0c9d6f340c61287651d6e3e845168a2715b23ce45738a3119de3ff47bd86bb1a62269c4da9037166e31d470b89e51a3a2b0c8018a7b134e27a466f49e599ba27947c285211bc927a65b08d55114208d47ad89e91f5140de7d08d03184a1d945168a2715b228c47bd8d311e723f9c7fe86bb19de269c7d08ae70ac63ce46488c250eca40dc7658be6936b3ce44da8ecb17cd26d64d989b50d693e2e4f28b211f15340e7d08ae70ac6324281bc4f1206d3ff67d08d551eb231e47fe8ac31a3a385c63a8b369d6f3e846aa8f5915ce158c5168a2715b23ce45188cef1d6e340c70b8d1d20f22b0c52a8aa9155631e46598c910d7630943b28f7b1fce34c45d58e171a3a2b9c2b18ac3192230943b28625071e35547ac900318f22aa45558cb31ede1aec53d8a551e7227147658be6975733745f38bab1d9527164ed8b61135233c44e28f5b1f2a324a5f1cbe31c01340e63a8b369d6f3e846aa8f5915ce158c5168a2715b23ce45188eb71c2e34745618a5515522aac63c8cb319221aec61287651ef6340c6984eb798ea2f9460d8dda9a0741d47bf4fa199de3e846818aab1d6e2b0c312838f18723c8c61e8563192230945378dc513762c7468789eb164227647a1843720f231d470b8d21154e2d2c6b98d351642276421b89b715f63b246438ccb028e30c46bd8457070a3ec402d8b891be21a3c0078e8118c2417a69acf4908fe1b4c69a8c3109a23a3c6318f2900b60f446f88d6d1a7a1a3a69acb430da611fc21b885b1a6a1ef40ad82f5112e33b45e38e451bea33cc57a8a8d1dd6236c5bb8dd69beb291c6fa49eb9d6e3e84312838f18722aac5618f23187a158c6e289bb163a343c83c8cdd14de1f046488c251e8631d470b8cef135227ac4f7902d1d6e3e84312838f18722aac5618f23187a158c6e289bb163a343c83c8cdd14de1f046488c251e8610dc63a8cef1d9237c40d48bcf15c140b67a4847f0da62d84654898315e634d4691902d17322d0c8458c30963b29bc7d08aab1d6e2b0c4dd8625071e30e47918c3d0ac637146488c251e8641e463a8cef1a422c7471d8625071e33bc7d08eb71a4241e45558ac318723c8c61e8c750ac632444dd8dc5184a3d0c5378e17135227c44f589ef13da29e44ed8e17135227c44db89ed187240a45938ccb20de35ec6188c97181237ea53ccf49198e40b4308891118623b1c64b820914f138ee66e89db136e30e471d8b211e923aec23f8e17169635cc02d83cb13b626a461c81431ea2216c4cf8abf1b1e225c69e903e963b318c677501b963a406a537ceb70c4a0e3c61c8fa115562b0c61e8563136e29ba643cb2313b22bec64390631bf23f0c78288771d12301a6fdc84f0fda08cc24d8ef1182a37ea5f5cbeb1ca53ade68e8e1718ea3d72646c61b19193d961fa8f649f433e8475b8e1720fa347275bceb714a2294c7d08d4d1b1a31d48214c1f957e307c6e44c099716040453c8c969adb35b47a68131180d3e864eb8cef18c63adc312838f187230f42b18fa11c2e34746e289911812343c52a8ac3192230945298a511b1a2b6483c8d21175a334c4b98f9d19de18941c78c391f423864312838f187233bc7d08eb714a6294461e85631c2e34746e28d8d15b2295456189911812343c7cb90789c33332c6184f9d9f3a11fc3698e190da627ac4f78e17205a33745a58d7310b634d43de8ced17f5386661884d11c322c045888aff1ae6415466e8e8f1e520f445fd903f001e07945798d349c3313445098a111c2e34746908e19135230e47e38e931e4a1a7c7608d331e52342465081c518ce2fec64b8d37158d41560b08ca916c241527cbc38f18723b2457d8c631c2e347469089bf164e321c7cb8fb11b9a2e247c0898f161e0e145fd868f130e003c73b8bc718c2370c3bc8a4f185220445664f97990e2c9c1c78c390ac63cac7648afb0796306c70b8d1d1a4226fc66e81611f2e05846438b2715f6318c1e58e1714a636b404e8ddf16fa3a1c2868bfb192e1a3c0808e7517a2268c40f8ee71bfd3a1e57d89a918723a1c5938e171a3a34844d48b8906823e047a78131180d3d3e5098a111c323c947a78c211d8234245bb8c6715423eb40978e5d1b2628248438ca09b5b2c9c5c68afb18c6284c50889f113d634746908e19135226fc75a907b1b5a25047928f4f173203840428ec11ae62a5c684903916c62dc46338b8906822f4c6108687154219c476b4f979af62fec34781a91f2e2f3c7638a211f862fdc31f8f3f1a89263e5938afb131e051c4cd8fc31bf23bdc782809b191221da79fceb90221421e77887d71dae1a1a604c9db1d6e3e84312838f187230f42b18bad19a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4478c89d11c5932b67a98cad18463e8463c8fef1a0224bc6418575183a2aac5548c1916ee2f2475f8a7f1b2e315c54d8f011ea63e84611857518323fbc63c8cad17923afc53f8d971ef2315a780cf01191e12cc7968faf190a158c66e8c911fc23fe46128f7d16ca2ffa642cc3d1ab610f455c4f019ea631e4680833715562aa45d48f011ab630441b785e91fba2ebc5d982b711562b02780cc231906307452a856319ba3c046488c25172d3ebe7d7809103c22f447214d979a96365c2c784a11abd29fe53f8a7b00e62a8c6428b949e5b3d4c6118fa11fde31e4656857517923afc6cb8c5718322ddc680840b190630745558aa914fe29ec52c8a571e5a3f847bc8cdd15ae356c6088c2518a2265c5f68d4d135a13444d48f7d14722d0c5d78dd5176603f44558eb11852323a796cf5318463e847f78c79195a15d45e48ebf1b2e315c60c8b771a0204c46418aab15523cb46008dc916b233f45a99073191e3eec2598c4e9e5b3d4c6118fa11fde31e4656857517923afc6cb8c5718322ddc680813119062aac5548a7f14f6296452b8f2d1e663e84611857517923afc60c8b771a0224bc52c8a5714aa2d0c8248b5312a9412656c8d8d18a23f9c6128dc720913cb66ea884101fa2cec75889551e5a26ac6148cfd191d3de66008d010262275c5938c06989f00146d84dc99a0204c45558aa916c633f46474c019ea631e4680813115562aa46008b631e3d30067998a591f42308c2ba8c1916ee30047f3899714ae2fb46a68b5316b13c7e67e8c8e960f3bcc3a68e0496b329c45bb8b4714fe29ec52b8dd508920db464f8b591de62c1c1178f1e980329fc53d8b61168634fc6008dd4985312cc5b28db093573ccc680892f1846320c52a8f7d184a2b5c4d58fe31e6d26ae7998a5513553cb6680892f183a3fe466e8d5b135a30427fcc1471ff126ae1418f3696a73d4c63c8d0102622aac5548cfd191e12cc5808b53169e2a6c5a38db10d2a135c5fe8e050cd6392c4d58f2d1869365e5558aa92056365a5e4ca7d14f62f247d08c230aea30646148b8916ee320c52c8a5719da2cec4aa87631a0229fc53e8a7b1b9237cc35b89ab178e38b45808dd4979315146e44d9793ba253468087fb1a96273c6cb89351412357a780cd01125e2aac5548f009f3f1b4c5fd4c2994fe29f453d8c29178e1adc6e44f0193b23c025caca8114f6291c3c44cad9f42308c2ba8a7f14fa29ec65689f31832236c6148bc70d6e2e52656cf331f42308c2ba8ebf195a34040fd8c8315562aa453f8a7b14b2295c52a8f9f0ad63e8461185751d7e2f2446d89f318313e7e7238ad91676386c29584d71b1a21046148b8911b630645468f9f189e31446128c911ef2158c6478c3d16e22de461c8b4f16022d0c6ec8fe7087e371c5938fc3188141d661a88409ef33d4c7f78d011eea315c1fe8e0698a3308c6418f889a033d4c5558aa9196631e27baca0516663dd2627cf531fde2aac5548ba10b321c0c6478c571666281478c4bc99ea60cdc3fd8b8d1846320c6a58e1715562aa453f8a7b18522f24420810105561de46278ead1a0231445d086711fde31e46478c57104e3b9464b8c410cda02bc5604ee58bf619444e74bc994fe29ec5e48c2893332d8c69f4f45953a382280cc9dd0cde3dca687cd4f1a1d2f065e08d1518363b3a6aacc6d189615d25d6ca471d86313663a8f5c9ea734847a98fa1189a32b27bdcf331ef5334e4b98f338eca30947998bad19a534866908d1d1c2e35547a29018a04340847d04997932e264c4aa89991dc93dde6258c83946a320c7d04df9933a2fbc83850799dae135a4fdced901593f4e61c8fd313f637e483c49fb987230f42b189fa9fa73f4c61c8f77187230f42b18c91184a3e227e9cc3d0ac63f4c5694f779a9e343c7bb8acf187a158c7bc4f77964e3ddc71890749eef04142788d4f13ae3ddc839817f030e3d744358e8918ea361435988ad18623f6c2588d169a5b2d1c5518eaa93f732446128ed115a5272e4eb89cb13f227ec78781c71a5938c63598e8913ae301a798cf311e4d34565f28c3d19b937e661c8c3d0ac632446128f889ef331546488c24a0f330e46ed8c1b20f2385c5938d4f1a1e3de46fc8d4f1a1e3de468a90369bf325547bb907302fe3d7461e886b1d1233742b18e6b137a22b429084f1030e37e468b8e3116122bf45cc8b8b1ae609e46da8bf917ee2d6c83b8e9518c22cfc6e14db58ec236d268ac86b1d121acc83a89bca0f326745f78c7520f234547a0904315aa343c6c68d4d206a1acc74490369e8334548218ad509e2343a83ccbe518353e86312838f1f4241e47a08e0d1e723cd47ac8a2b1382347c7aa813118093d6657385631382347c7ac8f2b18362d8463b89831ac232ac7b08bf69c1b270468f8e0d1ea933965e58ce49e8330e47a04d0388ae37427fec35d15c541e67d08ae720f23ff46818cdd02622c844ef8c069a073e8483c8c751c2e3ff43fd81311a063adc6778d1d1586400c6aa8625071e275c59b89d716c22efc60d8f5918f23fbc5558aa9150229f453d8ae70ac62a2c1708bdd14da2ab44eb8b611eb231e45738563006a34ac5fb905914423d6c0048d711b012ab662b8aad1a562fdc5fc8a21001233b46f8828b1f1d2cde59c8fa8a0f341e468e8e17166d3dfe1418f7e9fef28347fb5031894a) (q (ReplayFast.packedGroup 6 0x3d4c6118c790aea2aac5548a572056401c75f8ad714e233945f98998991725344e750199a020cdc5558aa920322ebc5d985931eeb0adc56050198ff6281c80c4b959ea627ec7d08c230aea27cc60c8aa31fde407c62b8c910ac630f461c8d97173231e4680833719062aac5548a5914ae173c5ca8247015a3a147ba8c8f19163afc2478bc918813dd62338b6f1db127ee7a98fa1184615d44f98c1915463fbc80f8c571922158c63c8aab15522e8431b8935191e356c5b785cf13f52f260578ac10cde2f22645cf53148e3fbc80f8c571922158c6808a8114f625546458f750d160d045e68d5a99173d4c5548aab18463e8463c902b187a34043fd8575150229f453d8c19191618dc55185291dca39b430a8ab91ab62f446b5501f9ea632442b18d9718463e8463c8c830aea2aac5548a5914ae407c74d80ad1c862a7c5ca8f2d1d7e30343528fc9191d30367d08c230aea390c5238a571906296480f8e9b015a2a7c5ca8c0d05aa391c29589871b2e409c4fa8b6902aa2b6a813cc1915222b8a796cf5314ae308c6418a59203e3a6c0568e43153e2e545c48a47150229ec2948e470a5632442b18c3d1b2e2e6463c8d01066e09b45558aa91e5a2a7c6488563187a30e41c78ff915c53cb66478f2d1f92314c59a9027162227fa7e4cb891b2e308c7d08fef0aea01cc09a8c191f92356a721cf531e66295c52c901f15b236346118c831c8e1bcc6488563187a30e46cb8b991f4231e468088d10aea2aac5548a551822390c55c8f711846295c52c901f1906391c35b8a7d14f638027b8cebf1ee214346d78c8f0a62186c3258c531fce31042308dc7101e36aa7b8cf531e66308c64885631ab630f452c8a571906407c72386f31c862ae46088ad91b1a14ac3438c0d18720e3c6cb8c791a022aac5548a551ee20f4461c8b991a0223445558aa91e5a3f745d78bb30e7e3b546698f3307a23404468872b14aa048439f90451b8e366276aced51b513dc66478ff91ee204747f38d9f15ae2d8c7a44daf9e6614345cc8d0111a22aac5548a551e5a3f745d78bb30e7e36bc6d48dc708c23f9c42d8c52964b1d347794ed588c2314a721c0911c8536665f38ecd1d9605440518d9918813dc67d08c39071e3fe416a8c230aea314c5b58f7118322a6c5b78ed4a03f32442b18a8114f6407c6488563187a30e41c789c1164a31cc7d94b259ea63e846118575164a3afc6488563187a30e41c78c7913822aac5548d391f42308c2ba8b251d7e32442b18c3d18720e3c4e08faf15363eca7d7cfa1184630f461c838f1ff21d8c4aa8d970aea3ebc5718ab90572215c2868bcb1e3230645b78ed91712366c2b58df09b372e6468080c71ab615746cd4d39991e3ecc7a98aab18f22aa46808fdd175e2ecc61e826d12aa32146298f2d1b2e2e6419b8a9b16ee0adc5608ba106de356c46d856b1db234e280fcc11148e2a7c2948247179628da639cfa1184632442b18c3d18720e3c2ba8b251d7e31cc7fc8a9f12aa34045b789fb00e63dbc62949fb93f62e52639cf53153e255461c838f1b2e2e6463c8d01066e09b45558aa9191e32147968fdd18a62ebc5d98c7316ee01cc5ca82b7015a2b045d08ed898e727047d94f19935234042058a0b06820edc2308c530a62047478c4ff993823fe2592cf5312aa32442b18c3d1b2e31e46808b25148e28dc676854518e52c966088b250d4a3dbc6294b2592aa26a45818a7d14f62c9456b8ce51c0229b42a2847317fa327c80f4b2595562aa46478b25165a05c45d99060965b27645968d01125e2aac5548c471df22ecc07d8d6f175d3fe62598fb299cb29f453d8ce5146d365e6118c83150229ec52c8a571b2e3fe47208c910ac630445238a9f0a52091c5e58a371d09390652c8c2518a2265c52b8bed15b2308c68081311906275c72086d31f5a3df2720cfa1184615d47208ebf14b231444cb8a5717da2cac56c4e419ea63fe46cb8c231f4231e42ba8c1d13e6306454d8e411822158c7f88d0102622aac55484b31e3d3fc67f88b6f1fc233745b18bfe9fe33d4c63c8d0102622aac5548cfd191d3f866488c251a0224bc6118c8315562aa452a8fe1172e3fc2720cd971f42308c2ba89f318322a6c7fc8c83150229ec52c8a57148e14a41238bcb146e3a127b8c18f141634043038f709c7b390471e4b2b94fa29ec5954ff99f42308c2ba89f31832365c54d8c8314b2295c7fc84b31baa3e84611857513e630647fc8cad1a963de46294d4b9b2e352c7808c23187a158c6488c2512aa2dbc6cb84b31536340464189ad1efa2d945ff4f01986215ac7804dd59c8e14ac5714ff99ea62aac5548c79191e34040988cfc990b2bfc00590269e5b34045558aa911563f747ef4f7992aa3dbc6805027966a20848134f01953612cc57182b917962fea7fbcf5315522aac63c902b13ba34043fd8c3d1822314c2c78ff71c7e3f7a6cbcf531fde315c01a8d96a00f2aac55490069b2f3d4c7f78c5713ba340409884bd1e1d29fe2c983891b15322e68087fb15562aa42c78fdd19163f7a5e4cbaf0b262eca5e6c56b0ec62f3463d4a379be628dc56d49d193c63bf27e4cf53148e34045408a7b16663dd43bd8c571f922a7c2944cad93e632b278ccd011846320c6a58f191ab6357c2b189a9068232447168c2515f63df278cc68b0262275c3038efd1626) (ReplayFast.packedGroup 6 0x2aac5178bcf207a37c42168ef0945f28cc51781a91be217e470f503d946628bc6768ef102c238725ffccb717fe2edc5078bb3207a0964703503d90ae2ff461d8545207a33aa5ffcb6d153a2ffa555caab05c22bc41c78c3915a228d44e08c9b194e04c48218d551862074c6198c051b8e3372619cca702623cce4eb84bd1e1d371e56f800917fa33b45d080351b8e2af274ecd1d15e20e3c5cc82bf03ca0bbc55d8d731d8e2ca459a8e9c9aab326c653813113ae2ce25c0cb811e1d270655582e115d2270463c8fff184a3fb2611cc231aa93dfe7998f7e9a4330cc6904fcd98463f3261fcc230c4a30fc7de8ebe9aaf308c6ab4f5398ae3d4a7a6cf4d1ea5395e6698e569c3b308c70e4e7f984639fa765cf331d95389e6118e269c53308c7144e8398463a0a728cc231ca1387e6118e1e977b334c5de4d539846354a724cc231c9131b66118c6c9d9b334c7664c7998f23d4a561cc2315852bc66118af09383275c0988b389fcf2b4451a8f269b8f381c5718a6d051637ca7e3c9a91f8d29f659089df1df927467a98c791ffe04c47f58b21006a274252acad1146a3c9a727cad1146a35640a38ad71c9d2aae7f68c251b4f3d4c6698c791ffe369c5684c239a423ccc6118aab1ab229545688a8514fa30cc6e38f7f1fce3fac4e089d71a0204c425e8f0e938329545558fcb1846326c53a8a7313822e8428d8fa905c229741fd8c9f15bd29f65558a7d1642277c6808131180d29f67f58aab1fda34040988a7d14f638042398c9f1a192aa62e78ed695573d4c63c8aab1552323c693901f1e66349c71c8d010262296452b8d4d1ef636345008f3314ae29646a68d8d18a2309464885631846320c4aa8e470d6e38e47bd89e11f42340435d857514fa29ec52a8cd114ae29646a68d8d18a230944aa8b651c36344c68081311a8933466ad8cd11ba63afa500d0371fcd323e64789d714013fbe1178ef29ff3275c695501fa03e38e468789e11f4234040988ff91ea626946118fef1a0215d45d0803518ae310458c8b111c5a2e244fc9079183131064f08d010262301a7fcc4bd1e1d41e65b78a9b20f236c280fcc51184a32442b1901f1e663d4c6288c251922158c61e8c39071e3fbc68081311ff2275c6204ff99fce275c7fc8c57006a30448158b651382386c0a18ca51f6540ae6898b1f1df930467a98c910ac62d9461189d71f423fbc7fc8c57006a31e468081310aea29f453d8c111a5628248158d131d7e386c31c8143183d407e80f8d5a9ff332442b18c3d18720e3c7fc8b6513823ecc546cb6f15362ffa620cb271a0204c46034e1b94b2295c6118c831c8e135c70d8c41151a2dbc6924c418eda16646754d279ea63ccc63c8aab1552296452b8d27191e31045938d970a361f145f68e391f42340435d8c23190615d452a8fc31e6638e47d08d010d76308c2ba8a551ab6118c30d8ebf1fce343c4d28cf11e6d3f0e2b18c91184a31447be8d0f057e269475f8fc3159d2fb66a68d8d18a23f9c5f68c249b2f3ccc5938d97184a32442b18ce71fce186c80f8d5a99cf38e468081311a1e278425e8f0e9b2f38e4680813118a2343c4f084bd1e1d3f0e6788c54a03f340409889d7167131066208d010262275c77e4c419ea62aac5548c231f4231e46938c8f0aea310475f84631c72146c6ad856319223094628901f1a1d31067a98f3315562aa463c8d27191e38e468081fb14aa407c6878c51184a32442b18c3d18723dec28d8d5b0a62186c3258c531fce310457f8dc71f853dee7bd8a5914ae25546988d4c97db324430d8d5b0ac5407e680813115d5349e680813119f928065948d010262301a71ccf5318f234040988aab155238e467e8c8e9c733d4c6118fa113e638e4500857518323fbc6938c5714b2407c6128c51132e295c5f68ad91b2e34040988c830a36339c6ad8d7f1ea6158c5b784b31536308c63c85751fc230726bfcf7d13ae35fa71ccf531f42308c2ba89f318322dbc7f78d2718ae12cc54d8a59203e3094628899714ae2fb456c8d9718f2307471c8ce71ab6158c7f0901f184a308c680813119063df425e8f109fc30afc08e86d316ca3afc7f08cdd1a7e00243438ced1ac638f2673ca5918a2265c52b8bed1a9a2e6468081fb1846320c52a861b1efa2bec5938ce71f4d38e6680813113ae2ce2693c9e31a0204c482e502b95522aac81589dd160634043fd89a90b1e349c71f82a9176638e45978baea03f3d4c6cb8c231f4231e47f7857515562aa46488563203e315c4fd8c1114122a0449a8d5b1916323c23185311fed2a067a98c231f423fbc80f8c571922158c4fd8c111412277461e8c791a021fec2ba8aab15522a0453e8a7b203240ac75f8ba31ea63e8461185751fde407c62b8aa9155631e48158ebf13f632442b18c11187a320c53e8a7b14b2295c37a88351c02356c55c8545012233b459d856b1be12e8e6098ba30d562ae40488e0118de26527fbcff71d7d322e7a98fef0c6e315a80ccf531fde315c6088a0913ba34043fd894d1b1527ee7a98c231f423fbc80f8c571b2e2e6463c8d010ff615d45558aa9148e27cc60c8aa313f640646478c8b1ea6308c6488563172a356c7d0857513e630645518a471fde407c62b8c3d19062a0453e8a7b14b2295c37a876b0a522ae4123861501222f2c7428bd11af228ec6fe4c8b9916))) (q (ReplayFast.packedGroup 6 0x3c4c6a28b5f17ee306c7da4cd59906329c0988cfc9e2729a4533857714c2320c653813115ce158c7bb8f13175235146ed8c1b19aa2fda789cf771576320c653813119f93d8e6418f6317753a0e15f84570a8a374273dce7b1d062db47894acb98da2b2c2ba4c179932350a7d0caab1f41380e4c18c3b1b6134ae1b38dba9937051c7664f4b90223d2c6e54bb18a4a0bbc6e84fcb9ca22a946f14aab95563f2c5d88c9b1a5630947018bb1193631e460b8d2b184a2b0c51a8ae9202a186c6958da71849405680a8bb119362aac8108ab713c240f477d8b19155640545d88c9b20422adc4f0903d1f1a3fac5198ba1146a31c45744ac39e7a32445619010a07b34ac612817f207928ce6958c25207a2ec480a8c9b1556408455b89e10cfa3c3a81ed0151762326c5559021156e278463c903d1f9628cc5148d911ffe341c7b78fcd180e2ec464d8aab1f9628d45748ad116322c7c5938b211a263b347f587ab0b0a216c5a18eef1982373a60bcc17202b31e40988fff184a34aa60bcbb1193607345948aab20422adc4f08efc97632aac7e58bb1182e40546128d2a982f305c51a8af1071e30e46ac8d1d1c2e074c2b18c91184a34aa6accc3103a6158c6488c251a5534765d88d1d158635647f38bb11a3a2b0c5d08c4b1556269c5d08ca70262312c5558fcb16c238a461281cd1576186c69f898315e630ec6d88b571a8a373c3d58d12934f2bbc0e6803515762af45b2861b134e2ffc7e84fe7992230947f34d599742312c5558d5914662f7c51481cd1576402c7e58a7514e6118c6de8fcf0f26151433386951ba233ac29284571d06359c5b68b5f1b61402e7e8900b110e29f24d3cd5914662f7c514848914f931c653a8a7318e234fa53ecbbd1a6128d65688a3514fa30947c44a7d94fa2aac8108ab713c240f411a89a7171a3f2c8338e031b2231e45888fff0a363f1c35d81311e1e07c44d08d7c94fb29f4648900f1936329c0988aab15a22f1c28d8ad71936329c5e3851b02623f9472b4ad7956e278477e8b271d9929f65688a35184a3e22695cad1146a3e225e3cbc71fa2326c65383370262312c5558fcb13ae146c6958a7d1a262b5c17d8b5d19ee260c6b08af31d3a2e025e3cc9b194e031c0988c4b207a2aac7e58af1071e0f4428d8a7d15ae05845b08cf70d0e2f1c5de8ab713c236748208ff4a07b2aac578838f18722b4451a903d1382146c61881d30ac632446128f8893832aac4e08c9b194e04c47994c179936329c0988f32938340f45688a3515d2270463c89d71ffe04c459c49c1984a3e2281ecfcb15a228d481e89c1193631e48108ab7182e270464d9021156e31e481e89d71f9635645448e290912221c6128ad7201632547ff816118ee2d84098800913060cac5fe8d6115e63a646b48d2b1a261eac5c0861b0f0e251c82a8b491aca37a427a8e811e25305e60b8a55174200d467f8d5915a228d453a8a7714e615bc7668f890f1e30946de8c95058602ec3c98f5317aa30bc6718c7b083e3a0a67fcfeb02c233fc64d8c951ad2330c7784cff984a3e2252acad1146a29545688a3519fe04c47ff8c251f1133fe4eb8d2b19fe05845688d131aee2d6c5108ecd13061e3c6814cff984a33fa52acfeb1f1230947ff813114f93a065598e809ad32e8401a8d691ea5270681e8fcb1762312c4e0856303a6385c68e8ac314aa3f445428ba1039a00d455d8abd153e30dc571861b0572402c8288e4e950b2ec44e0856303a6385c68e8ac31f9640f452a8fd11896329c0988a8518962b447d58abb0c36279c5938ecc93cf329c09889d71df92a165428fcb13ae34ac7148c251a260bec6ac8b5f177a2adc244888715de279c8054a859f562aea4f3cef11306340e6b08af3170138a65688a351f112e063d58b80a0173b345684fab994e04c467e4a55994e04c46258a5508c633f455d4a559762158c0e98e171a3a2b0c52a8ca70262312c7d589d7186e2aec5948efc9f572af47d58aef2016414420f84731a0638a252acc4b039a00d455d8abd08c630da4e0cad1146a32446128f8897032e046e7503d95a228d4578838f18723b0c0e98563192230947c44b8196922e046b24aab95a22aac81e89c114aa279c81e89c113be2c845558ad1146a2a145f38fed13be2c8453a8a7318f23ffc098900d1ac6003c6308a5d17423bf2806d00d0bf237c4347800f17a231844e68bd719ae3d5c5cc885b128e3d1c7e64fed984a3fb25f3d067184a3e22542c9e7207a27044ef8b21155635645688a8517ce29b47f68f7f184a408c8338d2117ae0fec05d8bcb185e2f847044be7a07a27044ef8b2115562f9c56d800f18c229d45398a5d1742277c5908fed184a31e47ff81311e192f9e8338c251fd9295652a8c2517ce3cd463c8fff02622c844ef90671ab229d453988171d9635dc5d08a5d07f62f2c4f24be797ce2b42833cae918f2146c8338ffe9e8f3564542902318f234847ff869908c214344688f471b52203c6a949e79382279c4e88fec93cf3d4c64a8c251fd9274681e8b8713a230924e0d03d1936270455e8fab9936312c65b8fab13ce329c3fd8131164200d468d906d199a281c5018d8a938340f45558c9b189627045078bb7153a329c0988a2f185e2b8c5d08a7c9383326c6258cb7194e04c45d989c1174229f24e0ca2f04b230bc703503d9fd6) (q (ReplayFast.packedGroup 6 0x378407a8cb31426292c7994f1b9e3639327dfc67114252c0e63e87d7142534b66968f2693972fbc4aa89a513ae1acc4a990471d12398c58689ca9a472aac63e8f77157e0e3c61c8d231a2a306c60549db97de050c4ed8955160631e425289f51546173c25e8fbf1e1e21ac0978d891cb2398c7848c8d19b62cd45948e66949b236c76b4dc19b82394a622caa50b9e3112696caab157e0e3c61c8c1b17ca146c6188c749e4f3f645908efc9d5f11fc7574fbf9f4231f401a8f53153e312c63c84a513e6073460c8cdb0b9e3232691cfd918092fbe5558abf071e30e45f78d231a2a306c6ed4d2398fa31e46918cb309363efc5388abf071e30e44ce8ec31e4e291c778800919da37cc1848d2d1425348e7d08d231f7e41ac55f838f187226747618c7d18963f7c55289d7164e3c9c5238d8d1a523ae4040886d149a3e8463e8fbf20d6348c6c68eb910da3f7c6258c79094a2d8c66d8ac116a22d3455f838f187226747618fbf1e4e291c5528a71083e3c546768eab061237ca560cebf010a22ac5604a4d949a3dd475f841f1c2234fc00486871d4a298c78e8a9111222fc2526cfa118fa2afc1c78c391f7e41ac6918d8d1a52020443589d7133a3b0c5528fdf189631e47a684a5149a306469f868718ee3d4c1c48a051b1632bc2c98ebf1bc6336a7bacc7d18f212947ba8ad919b62bdc7a98389140a388a7bacfa118fa312c63c84a5183214dc7ba8abf071e30e463e8c7915ee19c47ea8f529eeb336c4558f749c4712bc6c54ad9810a22ac5998ddc9eeb02147ba4d8d964e275c77e4a4d95562afc1c78c39133a3b0c7df8c7d1eee30f42b18c911e4e291c5528a71184a2d1c5b98f8917e629346c68ad91486388c1178cce9fab30c42508fd4949b2d1c5388c391d8629245268e251a5a12a467b4bf3968e2fca793caab17de2afc1c78c39133a3b0c63e8f77187a158c6488c251e9a3f4c4df8f269c4734b47118ed91b7201cc7708e249a472afc1c78c39133a3b0c63c8d23196631f45098abf071e30e44ce8a4b1d85348e5d08c7d18f2129401a8f53153e330c5b181cd19b5292e55f838f187231f401a851b1ea633ec6184c7798ee0022554caa316de2aa263bca9f17fa2b8a661c2591f72330c7024bf38d0e2fcc5248a4d1c993efe56f8aab18fa3ddc7df8b61157e0e3c61c800913060cac7508af318ee28fc5d68e7f1492292c6918dcf0f0e34625f8c20116d1298e74f869a98ef3e844ce8abf071e30e463b8a4913062bcc5b08a4b1a46373c3c380091d4231f47618c4b1a32298c0048ced14e234b41848df294c7306463e89f5142531de555800918fa3ddc5388abf071e30e44ce8ec31676290c6968a129f7f2aac7df868718ed41ae5558c7d1eee2afc1c78c39187a158c6488c251ef92fbe7ec8c049fc70a0c7f14ac1856e2b024cecaab18fa3ddc4ce8bef17b241aa82ac47f20a92afe63e8f4d1845355e3e08ef097bb2aac61c8bdd1a2a306c6ed4bdd8f1e0b845ee8adf1aae28fc34389831c922bcc5258abe94c33b4456949b393663c9a6abcd571ba229845318bf11be1355e2a286b719da2fea7b6ca6d1ed92fee5558fbf0ad62fea7b3caab154e2d9c5b6859908ce19c45098cb71766287c25787d3197a3d9c6ab8b631a7e2ee4004868713062f3c4088ead10d228b45328a3114d637447248e4d14c22dec5a24d579556284c5da838f1872345460d8dda9ecf3d9c7d04cbd955619c45098bb5071e30e463e87fb174232f461e8bc0997b19c45098aa7196e2ecc63e87fb14122e8468886710b32119c2c78cbc976b2ed44f98d56997b3e845558b6713e632f45dc8aaf083e26640048ead18db2d045348a651d552ee66e58473193e26625e0caab1412337456489e31826059c6878bc11a63289c5188d3117712af67a98abd176a31b2613cc271f11410e5558c75208637e2509ca131f41286650c8cb318f13c9e7938acf18aa294c528906aa0e33c9c8388fa69f8b3e845438abd1f892bde7d08c7d189612cc4f98c189b83370476749bd955604c463e8f4d18460e3c61c8c3d0ac632446128d4f10d626f44d7cc7d1eee26ba798cb0315f6399a7ecc1311fb2353e5558c7d1e9a308c1c78c391eee3cc46a74fd99f4204c463e8c4b1fb22bdc75f4fd9955604c463e8f4d18460e3c61c8c3d0ac632446128b2113be31e47bb8eb91fb20a0c79389971c692bde7d08aab026231f47bb8f4d18460e3c61c8c3d0ac632446128ed113e6312c60c8b2113be31e469487971d7221ac57b89971c6a35744188ad31df2361c8188f5316ca0afc546507194a629448384af7955604c463e8f771e9a308c1c78c39187a158c6488c251e4d3b9e15f8c28935f3c9c4cb4a1398963f127efcaa7190231e2678ccf11a1d28465088a131fbd413654e8ae29e7b2aec79e8c22974b35145fb4f6594223d92688c9dd174a344265dcb63111a32ea80dc9d9203535266a4904c9b1326bc6c44f1b949a3c6a6dcca4d1b7129165228ee6971f29145c749b193de26c255ecabd0ae9312e62585749d8f3b1c57b4b7b85c22dea7a5c4731e952a362598a8c98532dbc6144eb595f63ad282dcb5d20b538fe4ee8e3e9ee727747b94cf193b633c259cc9d7167141764ee905c99572d746555009897a402251acb27180d3dae5af8f6a95873ddc6418cd51576329c0988ae70ac6) (ReplayFast.packedGroup 6 0x27cc60c8b6f19d232044d88fa11fb2380c63e8c791902312c4d88fa11fb23d347348ce913e63064252866f19b637cc55f838f1352286c0058f9314722d8c7c44a3996de36c40028c9f1f723e22701ca391c0541fe6318df294732d8c7c44e03957e0e3c61c8c7d1eee410c7c48c311bba118c7014a1b9436397472d8df31412353c51c86d9106a31727c9c4630d4a3e4a674c9dd1be6253467480811a5212f478749b19e9a26c425783571cd126c66f9858f13ba28247a689b10c2e39a41c4907f1d653c3e49a89dd1e1d26c67a68df30b1e28244d88e6913ba0e2483f8eb2936327746f98a0917ea2c4c7a6858f129a41fc01a8d1b897a346a7b2c00b15fe3d924d7cabf071e30e461e8563192230944d74e0b9cbe398465184ab1362382a58dcabf071e31e46f984a516362dc45b68d73175e0fd45fa4fd993b23f645908c069bbb2d8c7dc49b393660adc6ee895493670dbc29b82b71a9e31f47bb8abf071e30e461e8563192230944d98ed11c263bf46a48d2b10d633f277eca1906de37cc4d484d1162a3bf253fc9dd14fd377663e8c4b1bba17a47d08a1913e63064550801b085e0ee45cc8df309a226a41b78abf071e30e461e8b2913ae3c9c80484bd14c221ac0978cdd171a39ac7318b5d1612351c5dd4b15957e0e3c1b78c39187a376c60d8be513ae2ca47938a6119b937766f984d113520dbc77e4d2b8f4e34aa77ec9d716523bf40978eb91cc621b458a8ddc9f132afc1c78c391a2a3e226eecddd143a368a5aecabf16ba385c7938c0e96bb2d741c78d7317d22dd45a1803902b6373a5c6cb8d18fa2afc1c78c39187a3ddc7298beb1d9e34b466e4a6198fa2fbc7a98c4b0bd23e8400d842f07722e6454e8a611be631f455f838f1eee34fc343898315e62dd46b98ec71c2e31d4821899d17d626a426889371b9e3bf45808d2e96eb2dd44088f1c94c331f455f838f187230f42b18c91184a3ddc5b08a609b832afc1c78c39187a158c63e8f7716c22d6c6e04b3396660d045824c4d98fa3ddc6054fbf98fa3efa555caab189934565558d1497b32aac5ec4fa19d7e3e827b4cf691f4130f65558c3c9d5b2aac7564c1998323e8259dcaab1675356e5558d5a98eb2aac63a4c0f9556303a6ebcfa11be631f46258b890682375c83a8c1897df3e8455584a518fa31e47ef8bef19b60e246f98a09157e0e3c61c8c4b175a317c1c48df314123d342c7907f1df9317e75f8c5f010234a477e4c5f9826362c0b386f518be2f745118a251cfe26640048687130633b47248af31f3e40cc7578c3097bb2aac63e8c7918be0afc6f98abf071e30e461e8f77133a30c47b38bdd1fa62f025d6cfa1155631f46258df314123f7c1c48bad1826163c75f8c791b16317c37a84a517de336c55f838f187226f47d08c7d189637cc5048fdf07122eb4609858f1d7e362c63c86f502ce12945f78cdb157e0e3c4aa89a91dfa04bc73e89e315f6398c60184630d4a3542601cfa1155631f462589551be60d0460c8aa1171231e462f8b6d157e0e3c61c8c3d18063e8463e8c4b1be60d0460c8aa117122db455f838f1772266440880091aa23d9c61a4c03981e2f04618856b1ece300a4f1caab1be631f47bb8abf071e30e461e8563192230947688beb1caa31d46878e17186235cc23188111b96151435b8ced155628246268e1713c635cc6098b75106a3c747b68c96937b267461884631ece3f4c68a8f889cff2aac6f98abf071e30e461e8c7d1eee303c5e08bdd18613e2660d8dda9fa72db45b18db1000a327c69f4bad810234a477e4bef871237cc50485931b1602046948efc9a472a9478e4df3955637cc6918c7d170e2fbc5128a23157e0e3c7bb8f4d175a3f4c7c48d2302c23bc40048bfd1cfe36344df89bc9fa73f4c56f8e490d0d3e265558f8918fa3ddc55f838f187230f42b18c91184a3b445694f899f42348c63e8c4b1f123afc0b08ef113062bcc0048ea71d4a3a7c64f8687175a2fbc63c8cc71d5e115c0868cb3171e107c5528c7b1e963c7454a8b68975b2aac55f838f18723b0c6264e7f98fa00d47a98ba118f2381c8268259196537ce5558abf071e30e46f98ec3189937ce6918bef0ec628945118a471be61a3c0d48bcf1de2058473f4f8995562afc1c78c391f122eb45f78a371a8a2fbc5128a231cfe1a3a6a2caab157e0e3c61c8d231f12351463a8bdb1d85351663e8f7717ca306c6054f8995563e244df8ddb137a306c6a28b9c9f132aac63e8abf071e30e461e8563192230947bb8f8920a6275c5f789551326353c7a68d0f134a38dc6ed8c1b19e23e8455f838f18723b0c5f78955134a275c63e8c4b1f2238c46188b0d16222c7c4ed4cf199e23e645558d2316c22fbc5128a23157e0e3c61c8c3d0ac62c7c5fc8ef31c921a1a7ccce65137a3e6477d82f92001276e4ed89cb183138de5558c4ca0a72aac4eb8d23170e2fbc4aa8abf071e30e463e8f771e9a414c5558c7d1eee2afc1c78c39187a158c6488c251da22b4c55589bf17de25544c98c7d157e0e3c61c8c3d0ac632446128f771a9e3d347c48e371a1e221c75a50539fa63b0c63a8bd920a62f946878b27183626948238cf115a935165558d2302c22fbc55f838f187230f42b18c79094a35145fb83731bc233f466d4de197de0c146918b5b157e0e3c61c8ec318fa31e477989831ac2)))) (q (q (ReplayFast.packedGroup 6 0x1d842668ac49d133d942528c7919b637cc4ce895519fa21ac7358e89097a2ca44d489af1a9e3d3474884d11b8238bc1f68b0918b236dc4e48e64937f2a6c5818a4d15313d964d78d4f1e9a3d944df8e649ecb26745128a231fb22afc1c78c391c92376c3438c1b1a7e345272fce5f1cc23d927aecdf3133a255463e907f1ea6129463c8cdb1fbe2ebc50681cd166632cc7ae8c7d1896306454d8b6119893d767ec8abf071e30e461e8cdd1eb940be506902e933b129463e8c7919b6284c0e68b2918fa41fc7a98fd91f1229c44ce8abf071e30e454d8cfd1d7221b46a08b03151e30c4748906b16c22fcc66c4d4198fa41fc7a98a9b1fb23e244ce8e17094a31e47ef8baf166232cc55f838f187230f42b18f7704b2330c7028b5116c22d6c295906b1a823b5c60d8bf707da368c14683b91ae6236c6184e9199fa3a441c581cd135e31f47bb8abf071e30e461e8563192230947688e131be6353c66583b91a921e9c6d04fdf839a3f647c48c7d20fe3d4c7ef89b3157e0e3c61c8cfb160630c463a8c4c99f731f483f8f53153a33ec5714a0b90222daa67dcc7d20fe3d4c6258df319f6282c60c8b731fbe26cc54e8abf071e30e42958ed717123c7472d8c3115553c7663e8c4b1be633ec5058c1916e641fc7a98a9d0a563c745cd82b9193e2afc1c78aab1c2e35cc59a8c7d157e0e3c61c8c3d0ac632446128f7715be3df467e8afd1c1604ba67dcc7d1fbe26cc55f838f18723ddc67d90431c2e30c453f8d731cb6284a53fca7f18fa312c6f98b35160a31f483f8f531fbe26cc55f838f18723ddc67d904318622fbc53f8b73166a2c0c54e8c7d1eee2afc1c78c39187a158c6488c251da2413415c852b193e3c7476b8b9b1712382c57e8adf15a52c1660c8985160933ee63e907f1ea629fc7ef89b3153a2afc1c78c39189637cc5998c1916e633ec63e8c4b1be629fc5998c191cc23f7c4d98abf071e30e472e8fa1190a313463a8e171ae6396c6184cfb933a385c6188b0319f6396c6b98f81166a2bfc7058b9b209a2ff478a4e5b96e631f483f8f53153a2c0c46d8ed70a562b8a626cbe518363132583cc351dae00242958b069cbb31f46258df314fe2ccc60c8b731fbe0adc4d4907f1ea62fbc72e8e5b13662a747ec8abf071e30e46a78d111be631f45f78c4b14fe2ccc60c8fdf056e26cc7a28d8d15f62dcc6f989a918fa41fc7a98a9d1cc62e2473e904c9a23344463e907f1ea62dcc54e8fdf1eee2afc1c78c39169e2c647cf8b611b8221ac5f5802d1cd631d46a38e1718622c245818dd69a2334fc6888687142e2dd478e8b031aa22e6c20f8c310db20edc62e80f317b139f676c88569b1b2d6c6f98c7d20fe3d4c5b98a9d1fbe2afc1c78c391eee2c0c6348c3118ea36345f28bbb10d6306c45b829b1cd62b1473e8b7d099a26046b98ad517d220441e581610a4a379c78b4f459be631f483f8f531fbe26cc54e8abf071e344450b8b0318d239f46b98b751e8a1a1c5924a1798fa41fc7a98a9d15c5344615c8c9f1a7d2fbe7ec8f889baf37cc4d48abf071e39f47318d7310220e146eb4a7f825e33f27cfcff91b81363663e8c751fb2303c7bb8b611b1a2faa83fcc791be61294504907f11ce3e7c7ef8a7f18fa3e7c7ef838920fe239c4ee8df314123f6455f838f1872312c5f780351a22362c2c786f51f42285c7b38c30942f37cc7cf8fdf141241fc47380351a22059c5f7812f1fb236345ec4a7f99b618dc53f4f9fa0fe239c4ee8df318fa312c63c84a5175e3e7c3378637142d3e7e66d8f9f15562afc1c78e1720fe239c4ee8df31412325c55f838f18722f0c6188fbf08c631f483f812f13ba00d468d8c791966213c2318eb110d2374268dca1316de36c458c8d1a992f325c41a86ab006a304a7cfcfa10b1e253467c4bc39be641fc47389dd14121bd449a894d18252f6663e8f7718ea26746078bd917d6343c69f8bc31f3d285e83f88e713ba37cc504894d1b1541fe01a907f13ba37cc5048f4d142e39a41c48d8b010234a47994a17a0fe27746f98a09142e2c4c4a68d8b010234a468d4a1798fa31e450b8cb3094a3dcc66d8c4b13623e8450f907f1be6282455f838f1eee2fd45cd83f514322c141a0818f20863e4c70b8ddd16362c7a50cca19010234a478784a518fa31e47b98cdb189630645b78df3141241fc5fa83f51736285c6598a1f16c626c47d08abf071e3e4c58f8fb89e1f12f47874b1f96c6260c5e78c3b10d2350c5598dd2943341fc4ee8df3141225346c54f73a0fe37cc5048a191ee53ace5b98bf2943302046948cfc943f3f647c44bef93ba2c6401a8beea0ff00d483f8a1f13ba37cc5048a190dea304c0408d291d65286683f8a1913ba2fbc2528c7d18f2164c66d8c4b13623e847ec8b19157e0e3c61c8c7d1eee2c7c5938f67186231d4821899d181e2eec5f58639057e373c17a8bcf1441373e6f989a916222c6455f838f1b9e2d0c6a88e629ecf2db46f98f6708c636c47c48005193e34fa83fc03520fe3f6463e8c4b13623e8463c8c811e9a39a467489f3183212f4252866f19b62dbc4a68df3157e0e3c61c8f771c063efc6188c692086303c4d48b631bba286c0048983001635447538d7118763e4c82e8a451a8632ec4358ba715622acc5f48dbb17160b645c88c969c07129463e8c791e9a39a43378cdb1896) (q (ReplayFast.packedGroup 6 0x27f64fe8fc51ba62ff463e8ba115c6374c5fe8f77196e2a745db8a0f176609647034c7d9eee31f40988f3293fb27f47bb8c7d0ff62b941c78c39196e00d45048aa714123ddc63e803513ae1fec503894d18252a9e5db8aa717660e244e78f3b1a2a306c6ed4a09806a275c7bb8c7d0ff632dc5048bb3154e2edc5038d8b13fa2b941c78c391e76345460d8dda9b1725346c54a0994123ddc63e892f141e2edc66a8b21188d335666a8b6d16ce27f4572838f18722b9c6078cdd1d862b245528a651a6219941808f691862107c2318c4910d2372a623cf3b188d29966e98a6514d2291c7554a09806a275c4fe8ae5071e30e45048f3b1a2a306c6ed4a0994123ddc63e87fb129a362a4feccd516c627f469f8bcf15ca0e3c61c8a31145a387c6558c8318ea3b0c7778f6b1bb532ae66a8b631a7e260c6b08687195636546ed4c8397ca306c6418ca71e72385483d8e5493fb33545b18a31145a34fc3438e4913fa3a6471f8e9913fa33545b18d3f0d0e260c5388dd31d4629ac5328a6714d205842fc8c630aee355c5368f2e9aaf355c7748b6d16ea2d147264e3f9ed238fc7508fc49dd32f3c43486871c8a33547288ee9156a1a946e84d5799aa413c6ab8e509d4333546e98ea117fa33b451385f91e5e37c45368ffd16793a6666a8b6313fa34fc5e78869130630ec74c8d61193e1a1c5388dd31d4629ac5328a8b14ce29a44ee89fd19aa2d8c69f8a711ba629945348a471f963aac7b48a9f1c7e3f124eec1610bf232ac2bb89dd04b239445b68a9d1c9a3f5c15f8bb1182d27767e289dd19f2374c66a8b631d522a2c54382bf16f637ac6d88ceb16da2ac47284e3f93ba38fa4feccd516c634fc64f86871ba627f45388ea3150e318c6b2816118da2e1c6318dd31d462a1c4ea8e511bda09645614b87970e2a9c6f682591e252e1e7b486871ba633547bb8b63170e29c47548cb715162a1c5d98e5116da2a7457b8fc51bd60e2465e4d6599aa2d8c69f8687146228b47244f6b95ce158c52d4eef99aa2d8c5388a6b14ca2a2c53385851dde1a1c4c1832b1ac23dac6b28c431ca2147473d8e4d1a46178477149fd9bb633545b18d3f0d0e260c6b08cab1b2b2b9c2b18a5a995728c45168cab1c9133e67b48e3f8b1e28247bb8c7d0ff632dc71f8bb3154e2edc1ab8cf913fa36527e5cbcf10d21a1c66a82bf1ba2115c7e54dd399aa00246e98b651a7e387460d8dda9c3b38747b48ae70ac63ddc63e892f15ca0e3c61c8d1520362fdc70e8f691eee3b144ec823f19aa31f44978cb716423fa477c8bb3170a3daa6e9ce1d1ed208fc572838f18723ce46e98e271a2a326c77f4dd39e72306c70a8e551eee41ec63e4e27801233545b18d3e9c3b002466a8e1d16c634fa70eccd50d2a199c2a2823f151638747138aa716da374c5b28cab057e350c5d88c989ba733547138b6d154e2d9c70e86950cce151411f8a6b14ca2a2c6e98f77196e389c5538bb319aa2db45b38c7d125e2b9c2b18a6b14ca33747b18b23188e3ed479d8fc5153a3c544088ee11c4a2d7c52d4f6399aa389c5b68b6715ce158c79c8a6b14ca395470a8f630d4a3b847128b5f14b53d8e34a8cd51c4e2db45538ae71c3a3ce472a8e1516ce199c2a2856314d629945458f6310223b847128b5f1ff22e846758c990a4a37427b1c5451b95374e6e98f6319a9374e7128ee10d4a20446a18dd30a4a297c7d18c989c4f387466a823f0b363ce45738a271c4e115c7418cb30f723e2402d8ef51c4217e47ec8cdd1d9a2b9c2b18ddb177a306c698901317ed32ce70e8e2708ae15146e850138ade404a7eccbe518363ed270eca31145a387279dcf77196e06ec3e98f3a9dff33547bb8c7d125e32dc5738563202627647628bf71dfe2e140768f6b17653e2666a86591ed52f8e5ad8fee99ab3ddc66a8aba9aaf355c22b8be295ef260c61d868714d629947268db10d4a2d127b1cb5f1ec527567bb8cb7154e2ecc63e87fb13aa2a747e2858f1c7d3fa67bb8c7d125e3b145908c4694b7306c83f813114b52b2e54d8a1294172d7c07a8db2946b41fc09889d714692dae614861b023a2daa521ca43147e392a63cc69517fa2ed454d84b315c53cf679e8c789e2f2a840e58f171da6107c5054a1198f228446118acb1fd232da5dacbb5142537ce3388bb514253fe683f813118363fe45fb5013a0fe24bc809507f98fa31e483f8f531be62bdc7c48bfd1fb232cc54e8ae29fb331f483f8f5304b23e245fe8c7d20fe3d4c6f98af71c0a2a6c5094f899be600247c48b631a7d3e267ec8f889be737cc09784a518f233f466d4df39be6129463e8c7919b63f7c5d7899d12aa397c7ae907f1ea6312c4d48a0d1fb22afc1c78f77039a2ccc60c8a9b1eca2d446b98f6516a2129463e8c7919b637cc7ef8baf141a26744aa81cd166633f475c886d10d639ac25e8c4b18322ca47ae907f1ea640bc7d08b3119662afc1c78c391eee2cbc5ad89bf1d1231a46188c7517ca2fac5dd8c1b07da368c5cc81b917d2076c5628d7515a92cbe7b28b51094a31f463c8cdb1be63f7c5d78a0d133a25540e68b3319fa21ac83f8f531896306454d8b291eba2cc45978fd9157e0e3c61c8c3d1eee33746078beb19963cc46188d8916062e0c52680e9163220b26b9cd731c2e31d46078beb1d122bec6348e6316062e2476b8a98958b) (ReplayFast.packedGroup 5 0x376c82e8abd176a277c54f4ddb9bb6417455e4ddb9bb633f479e4ddb976a306c6ed8b6518462f9459c8a8316de2a6c5b58c9f18f230fc6148a9b18461a545fe8ae2985330a45bb8b990c3630c46ad8d5f1c7a314c2b18db319223fbc66e89b7132630948384c799bb631e47734ddb98362f9459c8ddb1ab62ed45d48c0519b9376e5da89d71bb630fc5468b19180d376e6ed8c23173e2c1c5da8a9b1c8a38145da825914222a6c6118a4d176a2a6c5b78b9f18463b6446d8bf30a562b8a526c85715c538167028a4d14b630145774e4598362c1c5f28b391ab6301466e4bf39c8a2fca526cb6f0a56215c5fe8e45149a30ec6648a0b1e2a2842583cbb517532d8c5388c2317522a0c5a38b6f15362c1c6618a111e362a0c7f78b5b179e2a8278dcdb31e362dfc43a8ee29543288c79e8aa116c629045da904f1e7a308c82e8abc93bf0ae464f89de9327002c4c9899108c226dc4ec8b1319ea2bfc80289ef01da28526d9c52b203a36ca569ced115a5413e5b181611de6260c61d8687209e39145b68db1186a01c454a8463188a3322511ca23144a387a60dcc1b1bb52bfe0058afe9c97392c3358e0497e733245bf4b5b953629c45ad8fef0d0e2fcc7598e51151e330a6d9c7cb09ae36c46d9875319312c1e54d8b0695ff2bfc1fa8cb4984712cc5da4a9f89662a7c57149b7936e308c7628fe296d700140e58b6f09662a6c5b58ed296ef04746148bb4949b2ddc5264a95952a2a445a38a7116c634fc3438983193e3a5c61d8db31b621d4c78b8b6315222a5469f8983187636c46d9875314e22a4c5f98a25065639e45a38687148600246b88a83057e047471e8e490796331c5598eed1ca241548278a3b002e1ecc6ff866b1c9541565b28d3f02c2415456f89831692019c6b0905b193200146d94f179e2e39445058f1b0aa63b8a6dfcdbf164127f64fe8bfa974b36fc5d2507193fa41c2799cdbf1e653f8e51f8fe2a06f36fc81b4b399b7e2ce27bec9fd1ef941766df905c9d873b0c63a4d5f9abe31d2756c9fd1d5933f66df8cfc986330c463a4ed193fa3b4283fcc751f0641fa603cdbf180d2bae6df8aea996b37bc65a4c059b7e301267acdef19e92a865508bb49d6700247e28eb2962737bc5898b111945302e3388aa89ea700d47a95005947e401263ac9fd18ea2f9460d8c0a951b118c5464c4b9576312a78bca93152a2a448278f1700e237da50aca151c65290600481611de5309e4fe8c269bdf09b483f4a3f925e41fa6dfc13120fd2b7e64f8ade93bf2d8c69f4b219642277c6034a4996c234fa59dcb3b149236fa59dc9fd19da2cec51f8a411bdd3f164fe8aa11d59))) (q (q (ReplayFast.packedGroup 3 0x2c645118bcf1872306c61e856315452c664aa8b191872318c0b08ba114e227cc4fb851b18622d1c59c8b631de600244c18ead18762dbc6d8853120fd2d1e6258abb18323d4c5a38acb17fa3bc2675cdb119d62db45b78e510a1e3ab25fec0090d0e2ff45a08e4a963330e460d8c3d0ac62c640b08ec29633288c5e78aa397c62e92761cc391d8630f42b18a3515462c645b08aeb1922343c6128ed11ca92a8e61c851b186227dc5d08ef300121a1c7568aa31816311455d8e5119863d4a61ccc3916730e3c59c8cfd1e792b860b08ae09673306c59c8dbf17ca277c66e8d5b1bb637cc5da8aa90a562a7c82e8abc93bf) (ReplayFast.packedGroup 2 0x2f8c0048687130630ec6754af38a3630c2524cb6314920b8430d800913062bcc59d4ba5974a306a61ccc391a2a306a61ecc39187930c661c8c3095a730e461e856315a632446124a239e6630e461e856314462c646768ae09447288c5e78a491922309451a8f7c99db30e40048ced0d0e146c4fe8c309633)) (q (ReplayFast.packedGroup 1 0x27dc7998f5316b62e92618cf3318622bcc5118a4915a62c9c4eb8c069863146c6184af39e662bcc61e856316c6309c6878f33174240dc569861b174a) (ReplayFast.packedGroup 0 0x33f46df8c3918622aec51189f51425288e5118c3d0ac630c455d8c4b1832))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040181011000000000040480000000040400820410000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040181011000000000040480000000040400820410000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b4 : plus l z d 4 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j1.mp) (eq.mp a))
  have b14 : plus l z d 14 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ _s 19 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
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
  exact peel_all [8,28,34,41,47,58,66,103,106,114,156,160,168,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b20,b23,b29,b33,b51,b53,b57,b78,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
