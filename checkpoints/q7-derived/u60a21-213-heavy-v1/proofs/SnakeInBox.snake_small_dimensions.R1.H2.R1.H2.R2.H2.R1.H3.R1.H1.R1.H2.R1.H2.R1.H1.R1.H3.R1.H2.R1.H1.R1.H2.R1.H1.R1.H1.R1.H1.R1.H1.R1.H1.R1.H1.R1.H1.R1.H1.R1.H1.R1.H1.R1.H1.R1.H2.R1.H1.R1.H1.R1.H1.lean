import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4473305)) (leaf 53778831)) (.fork (leaf 56548065) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 134705544192197)) (leaf 802244386511814691661852196868)) (.fork (leaf 95117218521101) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4243741)) (leaf 4588001)) (.fork (leaf 1247920940039705221736103870584) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 56515293)) (leaf 4522389)) (.fork (leaf 871577492225609516479488393248) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 911196409186092210183895384112)) (leaf 4309253)) (.fork (leaf 100617059377319) (leaf 4358465))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 57629541)) (leaf 1084509830362490931463398277174)) (.fork (leaf 583) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 140204578889967)) (leaf 70927023743073)) (.fork (leaf 4235779) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4538769) (leaf 841863304062557166928214392852)) (leaf 85221614641283)) (.fork (leaf 4309317) (leaf 4358503))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 26)) (leaf 128104447402121)) (.fork (leaf 42334217707533) (leaf 4235779))) (.fork (.fork (.fork (leaf 4506097) (leaf 443777786579)) (leaf 136901614280857)) (.fork (leaf 58399683) (leaf 53332555800609)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1178586625400023222798062420060)) (leaf 822024830477183337389646970892)) (.fork (leaf 57105189) (leaf 466194883345))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 980510172086854270676569718796)) (leaf 4506089)) (.fork (leaf 80823433846787) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 1257824460501553204927940493436)) (leaf 693292364427837485998026178568)) (.fork (leaf 136905641205941) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 57285435) (leaf 1158785629363652716749034913876)) (leaf 463241732871)) (.fork (leaf 4555201) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4563499)) (leaf 4571547)) (.fork (leaf 4432411) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4440533) (leaf 48185458718)) (.fork (leaf 139100905971885) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 881482221023039860632889884708)) (leaf 4587977)) (.fork (leaf 1252872095844639916863203786938) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4473303)) (leaf 911196409186092209084383756336)) (.fork (leaf 123709622509721) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4358445)) (leaf 47833655336967)) (.fork (leaf 61029808365639) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 70926889590881)) (leaf 822053845287149898848545570828)) (.fork (leaf 455456154355) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 56154801)) (leaf 443509318355)) (.fork (leaf 457201197817) (leaf 42414448713))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 29139004465157)) (leaf 470758843163)) (.fork (leaf 935920755438411884356153589818) (leaf 48933972287557)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4571575)) (leaf 53942691)) (.fork (leaf 53332690018337) (leaf 463107498759))) (.fork (.fork (leaf 70926889525313) (leaf 38655893521)) (.fork (leaf 434515632827) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 85222151577731)) (leaf 98416693764227)) (.fork (leaf 812149115309177476872504115208) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 66528037642313)) (leaf 473980461859)) (.fork (leaf 119307280507029) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 461630923525)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4325729) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 122) (leaf 56924943)) (leaf 96218744414255)) (.fork (leaf 4424161) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 140202833862863)) (leaf 53332555767885)) (.fork (leaf 4440475) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4456857) (leaf 1228113899115955198962762645616)) (leaf 58384669)) (.fork (leaf 4432411) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1049843277800703140339202981928)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4309329) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 52232238784587) (leaf 18144022437911)) (.fork (leaf 4325759) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 140203773255855)) (leaf 57645927)) (.fork (leaf 4489697) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 35736342732825)) (leaf 599)) (.fork (leaf 68727597867061) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4538849)) (leaf 1158785629363639204299945443412)) (.fork (leaf 140204578660475) (leaf 4407751))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 931005867666333557036501762104)) (leaf 1178595087991454503742496538716)) (.fork (leaf 473846227747) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 66526963769429)) (leaf 70926620958785)) (.fork (leaf 4276505) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 51809779796) (leaf 18144022454287)) (leaf 4260129)) (.fork (leaf 30238247673863) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 15971647750865510403)) (leaf 55958169)) (.fork (leaf 693292364427837485998026178580) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4374815) (leaf 136905641074869)) (.fork (leaf 4522421) (leaf 4211039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4358523)) (leaf 124808194449539)) (.fork (leaf 4358513) (leaf 53746059))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 58039191)) (leaf 54122937)) (.fork (leaf 85214097530891) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 21442020302851)) (leaf 4473241)) (.fork (leaf 35737416622125) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4243805)) (leaf 54335955)) (.fork (leaf 56531679) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 66528037642341)) (leaf 35737953542169)) (.fork (leaf 575) (leaf 4276553))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4358455)) (leaf 4522465)) (.fork (leaf 4276533) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 46734412161093)) (leaf 42336097181701)) (.fork (leaf 120406926319643) (leaf 55417431))) (.fork (.fork (leaf 17043571204103) (leaf 1247920940039705221737177612408)) (.fork (leaf 4407759) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 51133264076869)) (leaf 46732801122309)) (.fork (leaf 47834058006599) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1010224360840251973481320742936)) (leaf 70926889394241)) (.fork (leaf 1188499817268455153417153937504) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 454113813233)) (leaf 629)) (.fork (leaf 53332689936415) (leaf 4440565))) (.fork (.fork (.fork (leaf 4440523) (leaf 106115288703129)) (leaf 35737416605713)) (.fork (leaf 437603017411) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 62127843434573)) (leaf 4555181)) (.fork (leaf 53795217) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 54843921)) (leaf 4227357)) (.fork (leaf 130) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 139104664461493)) (leaf 861672762837928402911926845468)) (.fork (leaf 4588017) (leaf 4260217))) (.fork (.fork (leaf 44964896879) (leaf 132507191861423)) (.fork (leaf 66526426767385) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4374837)) (leaf 35736342749201)) (.fork (leaf 673482905652448238364382035976) (leaf 4588013))) (.fork (.fork (.fork (leaf 4358521) (leaf 66524279119897)) (leaf 4473301)) (.fork (leaf 112711552868493) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 53331750395921)) (leaf 58383297)) (.fork (leaf 1143928535577249675705230868558) (leaf 58384765))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4407779)) (leaf 15976151900248694787)) (.fork (leaf 52232775721031) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 67626072694811)) (leaf 4440557)) (.fork (leaf 127008828317795) (leaf 54483429))) (.fork (.fork (.fork (leaf 4587983) (leaf 51129505521691)) (leaf 1119161876109595754168954421316)) (.fork (leaf 48933703852101) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 48934106112023)) (leaf 95115071070253)) (.fork (leaf 70927023825015) (leaf 4334095))) (.fork (.fork (leaf 107211712913411) (leaf 14844413698051)) (.fork (leaf 457066963705) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4506059)) (leaf 66528440279095)) (.fork (leaf 7194383321030331514884) (leaf 4227441))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 5021876)) (leaf 4571537)) (.fork (leaf 110511187435657) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 127008827564131)) (leaf 4260177)) (.fork (leaf 58384725) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 1188490447982663666200514658400)) (leaf 24740957888517)) (.fork (leaf 35738356211759) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4243717)) (leaf 66526426865737)) (.fork (leaf 96214716899367) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 99509896421429)) (leaf 970605442699177659059233914888)) (.fork (leaf 4210975) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 70927023808609)) (leaf 48933703852103)) (.fork (leaf 96214716899371) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4473257)) (leaf 69826975162423)) (.fork (leaf 55401045) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 139105067032699)) (leaf 98)) (.fork (leaf 53205321) (leaf 55777923))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53331750412305)) (leaf 671)) (.fork (leaf 53332287348809) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53328528744465)) (leaf 851768033450251791294591041608)) (.fork (leaf 131403384741935) (leaf 4456897))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 30239724199943)) (leaf 673482905652448238364382052360)) (.fork (leaf 69826572574767) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4522453)) (leaf 53332690018385)) (.fork (leaf 4473267) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 62129454243913)) (leaf 46440415236)) (.fork (leaf 101716973494325) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 56875785)) (leaf 30238650343447)) (.fork (leaf 4456905) (leaf 4440549))) (.fork (.fork (leaf 4587973) (leaf 990414902064898750246649135120)) (.fork (leaf 5014110) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 990405230067978467210733617168)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4243837) (leaf 4342113))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 812149115899509319876720754696)) (leaf 53332287332425)) (.fork (leaf 69826572574823) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 43435608825863)) (leaf 454248047345)) (.fork (leaf 51132995575877) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4571523) (leaf 136904835899561)) (leaf 1064700371882249584611865968782)) (.fork (leaf 35737953558581) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 35738356146207)) (leaf 53331750412361)) (.fork (leaf 647) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 866625126424957557949212508190) (leaf 4374849)) (leaf 136903762026697)) (.fork (leaf 4424105) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4374841)) (leaf 134705544077493)) (.fork (leaf 439213826761) (leaf 734096635537178628))) (.fork (.fork (leaf 136901614280873) (leaf 4538755)) (.fork (leaf 4309361) (leaf 648721082183211673325238550535))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53332690001999)) (leaf 139103322218701)) (.fork (leaf 1010214688548219814063071363096) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4563499) (leaf 43433863536647)) (leaf 139105067180253)) (.fork (leaf 136901614297269) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 2163392811492445440261135065858036871672676356)) (leaf 62128917192777)) (.fork (leaf 69823216672815) (leaf 4522489))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4489665)) (leaf 4325657)) (.fork (leaf 58384647) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1138976170440675999679115264076)) (leaf 955748349207967563039883952259)) (.fork (leaf 99515801968661) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4276569)) (leaf 4407803)) (.fork (leaf 70926889525345) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 72018481422339)) (leaf 250)) (.fork (leaf 4588027) (leaf 53188935))) (.fork (.fork (leaf 67626206978075) (leaf 117110136316053)) (.fork (leaf 54494462076) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 47830836387863)) (leaf 99509627953173)) (.fork (leaf 4276601) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 53332287234073)) (leaf 123709890928845)) (.fork (leaf 4210951) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 72019286745091)) (leaf 121510330736837)) (.fork (leaf 70926889607261) (leaf 55990941))) (.fork (.fork (.fork (leaf 4407775) (leaf 105015105872015)) (leaf 35736342700049)) (.fork (leaf 66527500755017) (leaf 122610110881991))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 57730333745221)) (leaf 56171187)) (.fork (leaf 132506789404841) (leaf 4440517))) (.fork (.fork (.fork (leaf 4588005) (leaf 120406926254107)) (leaf 52232238784583)) (.fork (leaf 46734143692805) (leaf 65428391780451)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 136904835915945)) (leaf 653)) (.fork (leaf 1005271995260933923337441165334) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4522419)) (.fork (leaf 615) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 65427989127267)) (leaf 44535388905541)) (.fork (leaf 123709622509781) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4555261)) (leaf 53331750412365)) (.fork (leaf 16079734143533146123) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4292973)) (leaf 673482905652376172523805573128)) (.fork (leaf 68727060930605) (leaf 4424081))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 138003542139035)) (leaf 62128917192781)) (.fork (leaf 80814775779332) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 55630449)) (leaf 1138976170883411369896697167948)) (.fork (leaf 1134023806189555049689116655690) (leaf 56498907))) (.fork (.fork (.fork (leaf 4309357) (leaf 437468783299)) (leaf 4301323)) (.fork (leaf 4342047) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 55040553)) (leaf 55056939)) (.fork (leaf 29138736029701) (leaf 69825364353055))) (.fork (.fork (leaf 140202833862871) (leaf 172)) (.fork (leaf 99517413531813) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 13 4 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1049828770395719859609753681960)) (leaf 48934106603603)) (.fork (leaf 4473237) (leaf 475322802985))) (.fork (.fork (.fork (leaf 53598585) (leaf 4366867)) (leaf 132506789159081)) (.fork (leaf 62127843385361) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 625)) (leaf 436126442177)) (.fork (leaf 53330676293663) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4538779) (leaf 657)) (leaf 4243739)) (.fork (leaf 1228113899115955198964373258352) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 76424849481731)) (leaf 4587989)) (.fork (leaf 4587981) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 836910939368709853920291733522)) (leaf 69826438291503)) (.fork (leaf 140204713140347) (leaf 30239992635415)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 577)) (leaf 4596271)) (.fork (leaf 99509359501333) (leaf 4243757))) (.fork (.fork (leaf 44535523156041) (leaf 1109271653573446052925511303232)) (.fork (leaf 812149115899509316028228730888) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 52642485)) (leaf 51132458639373)) (.fork (leaf 70927023349823) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4489723) (leaf 4440525)) (leaf 455590388467)) (.fork (leaf 4211023) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 127005338443943)) (leaf 66526426882133)) (.fork (leaf 124805644050563) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 49796268086) (leaf 95115071037483)) (leaf 55827081)) (.fork (leaf 940910596906454227163330347068) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 119311307448473)) (leaf 46843117578)) (.fork (leaf 137997233119323) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 62129856897071)) (leaf 56630151028807)) (.fork (leaf 458812007165) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 65427854876743)) (leaf 4596271)) (.fork (leaf 52212482138) (leaf 57252663))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 5021748)) (.fork (leaf 1183547452611514839355532492894) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 708149458509379421723259224078)) (leaf 4506061)) (.fork (leaf 4374801) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 54139323) (leaf 4440501)) (leaf 4555235)) (.fork (leaf 631) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1218209169838954549289179250796)) (leaf 4391289)) (.fork (leaf 1049843277800734667185862017064) (leaf 478410187567))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4260113)) (leaf 55433817)) (.fork (leaf 665) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 57072417)) (leaf 105015105675311)) (.fork (leaf 58203051) (leaf 58384695))) (.fork (.fork (.fork (leaf 4325757) (leaf 53332555702301)) (leaf 31339772813337)) (.fork (leaf 101716972740661) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 96211495673871)) (leaf 85214231765019)) (.fork (leaf 4489725) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4555257)) (leaf 440690401997)) (.fork (leaf 4424165) (leaf 56629748359175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 841863304062557166928214507588)) (leaf 58384717)) (.fork (leaf 623) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 470893077275) (leaf 66528440164409)) (leaf 871577492225609516479488393296)) (.fork (leaf 96218744217647) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 53221707)) (leaf 39035280089091)) (.fork (leaf 4374789) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 48453926946) (leaf 53975463)) (leaf 56351433)) (.fork (leaf 1129071441495703231432567619656) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 61027123585067)) (leaf 1084509830362490931464203714614)) (.fork (leaf 57662313) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4407727) (leaf 70927023824991)) (leaf 125909315919971)) (.fork (leaf 4506001) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4522395)) (leaf 56892171)) (.fork (leaf 4374813) (leaf 51272843340))) (.fork (.fork (leaf 69827243728991) (leaf 127008828055651)) (.fork (leaf 124801482793059) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 55531042054213)) (leaf 132507192058031)) (.fork (leaf 134704738771141) (leaf 460288582399))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 68726792429613)) (leaf 96218475782191)) (.fork (leaf 18143888236565) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 121510330671253)) (leaf 131407277777123)) (.fork (leaf 50601672770) (leaf 44025258081))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 85218258296859)) (leaf 57269049)) (.fork (leaf 635) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 45099130993)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4522423) (leaf 4325687))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 47380054034)) (leaf 67626341195803)) (.fork (leaf 4497955) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 649)) (leaf 53332689952847)) (.fork (leaf 128106594902153) (leaf 4342033))) (.fork (.fork (leaf 136905372803241) (leaf 1168690358751333830316596461656)) (.fork (leaf 35736342732817) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 134702859460661)) (leaf 40669405231)) (.fork (leaf 4473321) (leaf 4440451))) (.fork (.fork (.fork (leaf 4227393) (leaf 119311441272983)) (leaf 4440493)) (.fork (leaf 458543538941) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 673482905652448238364382052364)) (leaf 931005867666333555936184696888)) (.fork (leaf 45636067449) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4571561) (leaf 47832447000599)) (leaf 70927023808625)) (.fork (leaf 54532587) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 438945358537)) (leaf 136904298930377)) (.fork (leaf 464852542219) (leaf 133))) (.fork (.fork (.fork (leaf 56367819) (leaf 4309255)) (leaf 72018749874179)) (.fork (leaf 1163737994057491022556762914902) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 58384737)) (leaf 58384743)) (.fork (leaf 58384693) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4424177) (leaf 125907840344261)) (.fork (leaf 4227353) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(endC h 47 true (by decide))⟩,(endC h 50 true (by decide))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 466060649233)) (leaf 68725718556749)) (.fork (leaf 54663675) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4506029) (leaf 4260209)) (leaf 4358453)) (.fork (leaf 1228113899115946189564484649072) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4325753)) (leaf 4358525)) (.fork (leaf 95115071037453) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 43756789853) (leaf 7129)) (leaf 435857973953)) (.fork (leaf 1059748007188411278803332268172) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 70926621089889)) (leaf 119307280490633)) (.fork (leaf 1124119076801860423673539772486) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 4506057)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4424129) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 48933166964805)) (leaf 101717107974313)) (.fork (leaf 53823291506) (leaf 62129856700463))) (.fork (.fork (leaf 112706183635021) (leaf 472369652513)) (.fork (leaf 69825364418591) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 124807791796355)) (leaf 57731273482279)) (.fork (leaf 822053845287203943693542834188) (leaf 4424141))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4268551)) (leaf 1143928535577245169356555534414)) (.fork (leaf 70926621089897) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 62126769446957)) (leaf 461765157637)) (.fork (leaf 4407767) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4424185) (leaf 585)) (leaf 4506063)) (.fork (leaf 4309265) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 53286355050)) (leaf 439079592649)) (.fork (leaf 4530727) (leaf 4571545))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 110512261243017)) (leaf 54680061)) (.fork (leaf 138003407855771) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 990414902064898750246649167888)) (leaf 990414901474535384244131266576)) (.fork (leaf 464449839883) (leaf 24740957921293))) (.fork (.fork (leaf 42682916941) (leaf 58384727)) (.fork (leaf 53331750395977) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4473337)) (leaf 54876693)) (.fork (leaf 4473317) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 42817151055) (leaf 106115557138605)) (leaf 85218258313243)) (.fork (leaf 931005867408065628105368862776) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 42334217674757)) (leaf 4210999)) (.fork (leaf 53008689) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 871577492225609516479219892256)) (leaf 4260225)) (.fork (leaf 68727329169461) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 140204444672215)) (leaf 4440573)) (.fork (leaf 55528894341157) (leaf 4243789))) (.fork (.fork (.fork (leaf 435992208065) (leaf 137997098901595)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4555177) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4571571)) (leaf 99513654485013)) (.fork (leaf 53332555767837) (leaf 58384657))) (.fork (.fork (leaf 35738356211743) (leaf 4489627)) (.fork (leaf 68726792233005) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 139103322218709)) (leaf 911196408632676376074215096368)) (.fork (leaf 106115691372719) (leaf 56711925))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 53762445)) (leaf 118211393167559)) (.fork (leaf 53959077) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1242968575382764907675556167798)) (leaf 105015105904687)) (.fork (leaf 44535523123217) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4571585) (leaf 4456849)) (leaf 136904835915977)) (.fork (leaf 134705007239381) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4374835)) (leaf 45631544647683)) (.fork (leaf 990414902064898750246514917392) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 1129071441495734758279226654792)) (leaf 4211047)) (.fork (leaf 136905372803273) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 125908377215173)) (leaf 47832446984199)) (.fork (leaf 4424133) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 69825498701855)) (.fork (leaf 645) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 51132727140421)) (leaf 827006209981051255601953816590)) (.fork (leaf 792339658304644129070137147440) (leaf 467805692693))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53025075)) (leaf 452368769771)) (.fork (leaf 437334549187) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 46574649350)) (leaf 58384685)) (.fork (leaf 44) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 54499815)) (leaf 41877512257)) (.fork (leaf 56628003266567) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 131403384938543)) (leaf 123710025179351)) (.fork (leaf 4391295) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4276583) (leaf 4465183)) (leaf 53582199)) (.fork (leaf 56908557) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4342041)) (leaf 136905372803301)) (.fork (leaf 4211071) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 58384767)) (leaf 827006209390692394298373619726)) (.fork (leaf 24740152582149) (leaf 100617327796375))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 119311441764563)) (leaf 70926889607285)) (.fork (leaf 53330676293661) (leaf 43085619283))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 124806046703747)) (leaf 4505997)) (.fork (leaf 70927023611969) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 822053844696854088489839919116)) (leaf 123709622509769)) (.fork (leaf 66526426865689) (leaf 4243813))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 473711993635)) (leaf 5218911)) (.fork (leaf 132507057627309) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 69827243663455)) (leaf 639)) (.fork (leaf 68725718556701) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 633)) (leaf 792339655980340863884071403552)) (.fork (leaf 4325725) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 1109271653573455062323789299776)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4506093) (leaf 4440469))) (.fork (.fork (leaf 55614063) (leaf 55024167)) (.fork (leaf 54303183) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 13 3 (by decide))⟩,⟨(monoC true 9 3 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 451026428647)) (leaf 464718308107)) (.fork (leaf 51407077454) (leaf 681))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1208304440598833875863278780520)) (leaf 4210991)) (.fork (leaf 4538777) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4555237)) (leaf 866625127531766708720460546126)) (.fork (leaf 1079557465668652625655670014100) (leaf 442032743119))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 458677773053)) (leaf 851768033450220264447797690392)) (.fork (leaf 123710025162959) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 1143928535577249675704961974350)) (leaf 58006419)) (.fork (leaf 4571529) (leaf 53401953))) (.fork (.fork (.fork (leaf 42145980485) (leaf 125909316690019)) (leaf 89620063739907)) (.fork (leaf 58384761) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 85221748859011)) (leaf 103915996995637)) (.fork (leaf 69827109511271) (leaf 4456929))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 52228882915351)) (.fork (leaf 822053845287203943693542785036) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 40266702889)) (leaf 52822711)) (.fork (leaf 461496689413) (leaf 4473289))) (.fork (.fork (.fork (leaf 54696447) (leaf 643)) (leaf 34637770743823)) (.fork (leaf 655) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4538831)) (leaf 4407799)) (.fork (leaf 443643552467) (leaf 4456873))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 55531042086981)) (leaf 1124119076506712518494186946630)) (.fork (leaf 72019286728707) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4489713)) (leaf 4325661)) (.fork (leaf 48051224604) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 54352341) (leaf 99517815234611)) (leaf 4268551)) (.fork (leaf 85214231748619) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 68727732084829)) (leaf 841863303177095435342177665044)) (.fork (leaf 1158785629363652716749034520660) (leaf 53328528777233))) (.fork (.fork (leaf 123709622493337) (leaf 452771472107)) (.fork (leaf 4407703) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1109252612881106658073752371264)) (leaf 52229017165851)) (.fork (leaf 58384665) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4538837) (leaf 62125695688749)) (leaf 18144022437905)) (.fork (leaf 4506031) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4440571)) (leaf 51944013910)) (.fork (leaf 117111747322053) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1262776220732490710621275799678)) (leaf 4391281)) (.fork (leaf 52883652708) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 136904835670185)) (leaf 45501833335)) (.fork (leaf 4473239) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 55450203) (leaf 464584073995)) (leaf 4456945)) (.fork (leaf 55073325) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 457335431929)) (leaf 111610833232003)) (.fork (leaf 25840603750407) (leaf 139104127590573))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 68725718491165)) (.fork (leaf 767577834835439090877182820374) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 50064736314)) (leaf 134705812644067)) (.fork (leaf 4210971) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4243787) (leaf 693292363247137775041065943048)) (leaf 140204444672231)) (.fork (leaf 132506789388457) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 16084304263614980227)) (leaf 140200686117039)) (.fork (leaf 56187573) (leaf 451160662759))) (.fork (.fork (.fork (leaf 58384741) (leaf 112705378295877)) (leaf 476799378221)) (.fork (leaf 792339658304644129070137081888) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 66524279136309)) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4227345))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 66528305913909)) (leaf 831958574674898568059919368264)) (.fork (leaf 105015105871919) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 1247920940039705221737177874552)) (leaf 4456953)) (.fork (leaf 4325697) (leaf 41743278143))) (.fork (.fork (leaf 53565813) (leaf 742796666782183246296282071052)) (.fork (leaf 58186665) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 58384753)) (leaf 1247920940039705215139034103928)) (.fork (leaf 453979579121) (leaf 4522493))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 69823216607263)) (leaf 56138415)) (.fork (leaf 4473335) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 767577834835439091427274276902)) (leaf 53330676293649)) (.fork (leaf 911196409186092210184164016208) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 33538661785629)) (leaf 812149115899509319876720771140)) (.fork (leaf 123709622493385) (leaf 119310501748873))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4489645)) (leaf 69827243532351)) (.fork (leaf 69826975162455) (leaf 4276487))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 58384705)) (leaf 139104127393965)) (.fork (leaf 4243835) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 99509359386645)) (leaf 52231030431771)) (.fork (leaf 136904298930329) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 139105067245789) (leaf 57731139264581)) (.fork (leaf 1010224360840251973481320841240) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 35736342749209)) (leaf 57088803)) (.fork (leaf 44535388905489) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4374829) (leaf 69827109511223)) (leaf 25839664226311)) (.fork (leaf 861672762837928402911926845516) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 58219437)) (leaf 96214716899343)) (.fork (leaf 58022805) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 4506083) (leaf 140204577906811)) (leaf 43488321625)) (.fork (leaf 1119166712108040132263515553860) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 107212249784323)) (leaf 4260161)) (.fork (leaf 4243795) (leaf 4522487))) (.fork (.fork (.fork (leaf 476933612333) (leaf 132507057823917)) (leaf 4506085)) (.fork (leaf 101716973658265) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 4243781)) (leaf 61029942616163)) (.fork (leaf 56630687948871) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 130307497500845) (leaf 65424633258007)) (.fork (leaf 4505993) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20da5edc50903892f664d5869c97af0d043fe4bd591ba17425e9c2690e652f4626a8b10979f06445884bcd91b22c425e5c5c916212f261308b10978f1cac5884bc58ce615e25e1c6730dbd2f0633983be977f2c441f085ec95772aec5884bbd8a422c425ddc1d516212ee61bf8b10976f00ac5884bb593322c425d9c68f16212ec619a8b10975f1fd45884bad89962c425d5c18916212ea614b8b10974f2c443ac8b12974b2c444198b1297472c440e18b1297432c441b28b12973f2c4434d8b12973b2c4426b8b1297372c4438a85ec97332c441f685ec972f19cc03f4b958bea2c425c9c67313412e463398544971f19cc23a8358971b1afc5894b8b87362c4a5c4c05116252e1e4b78b12970b19645894b8386122c4a5c0cb1300620a1a51aca3516252dfe5898695050d2df649c8b1296f71e745894b7988d22c4a5bbc86f16252dd62a18b1296e70e545894b7196221a7c5894b6f96220d0c5894b6d8ffe2c4a5b5cb1309b62c425b4cb1303262c425b3cb1311be2c425b2cb130e6a2c425b1cb11081a2c4a5b0cb1301862c425afcb13128a2c425aecb130c5e2c425adcb1305ba2c425accb1312ee2c425abcb1304b60a1a5aacb130e4e0a1a5a9cb1304ea2c425a8c41916252d3e0668b12969b25445894b4b8c7a2c4a5a4c2ed16252d1e3d68b12968b19cc0e64b19963204725a1c79705252d0658887cf06fe20543088011167f0d4c2544b09961214c41654b3d8ede2c4c51a8a3116292ce65928b1f09a21fe405c8b0e967721ac31d84e3166e15442048b3b16122b3c59782fd082e0b2c1a3853104c6048c0b08b3896770afc1c482ca9673181c5984b37959e164c5994b358b262b44599c765166328fc1c74b2f960a262c5338a65048605fc3418b0a965b24ec595c54712d92ca611289ce939723742e8827a939f241c4e789c91396221c23e8085086d273e581883d01da1d7c0428887139e11f2593cb1f09a202e459389ef04ed2c9e31487f90bc12c963148b1f83de2c8e3e88225120e2c8459189cb139e2c7a591cb2305361bd43e88307044a254c0428a8708f92c8e0768437107a2c0c4e48886964327344e88b1f9606221c58ec75f10792c6e15f838908112c66200833b02061c344c3856b01a623b4073882e962f0f4423e4b15844e017a588c90516212c4e2fe8b118e160f92587c5e113de09da586c3f514c61c62585c3f515e21c62584c929160f22fc582c98b06412c0e339856496031fa427a4aff830613d257ec8c109e92bee29a84f495f3077c27a4af7842213d257ac4f5051206c2579c4f5104a06c2578c4f506ba06c2577c55f0bd92bb60ff85ec95d71b3c2f64ae9874e17b2573c0590bd92b964bf85ec95c71f143a24ae189261d1256fc9010e892b763a9874495b710bc3a24ad981c61d1256bc6ab0e892b563a285e308492b4e3a2827908492b463a280d108492b3e3a2895708492b363a287b108492b2e27a81c701b12b2627a836b01b12b1e27a801501b12b1627a89ad01b12b0e3a2874b06b12b063a2842906b12afe3a280df06b12af63a2882b06b12aee48d85ec95730e2c2f64ab78bda00e41434ab58bda19141434ab38bda1ee41434ab186b202743a24aaf86b2249c3a24aad86b2186c3a24aab86b20af43a24aa9882a0362553c0d9129a2082552c0d905d22082551c0d90eaa0d62550c0d908620d6254fc0d901ca0d6254ec0d910620d6254dc3390bd92a661ac84cf01b12a5e1ac818f01b12a561ac88d701b12a4e1ac85c101b12a461ac812b00012a3e1ac887f00012a361ac855700012a2e1ac81f900012a261ac86c500012a1e1ac83a100012a1622f81b09507219c0d84a8183c606c253fc03d036129f64b181b094f719240d84a7985f206c253bc073036129d647b81b094e70a340d84a718e9206c2537c427036129b60d889bf09e929ae0d886b309e929a61a881b094cf06c413e84f494cb06c44ad84f494c706c43da84f494c30f6c1434a5f811a0a1a52ec913050d296e307828694b30ab41434a578ee60a1a52ac0770849294e47e842494a30a442124a4f8e9a1092526c42b0849292e4168424949313fc2124a4783421092522c5df0849290e21288850e89290621285630e8928fe21283e30e8928f60d88125104128ee0d88879104128e60d88553104128de0d881f5104128d64cf82869467059c1434a3191560a1a517c599050d28b648782869457182c1434a2985520a1a513c28700de17b2512c5ef050d288e143828b0bd9288614384f90bd9287e14381b70bd9287614389bd0bd9286e14386b10bd9286626f8820942f065c4104a158bae2082509c40f104128460638820941f25244104a0d8c6a2082505c6c7104128264bc8820940f19944104a0586262082501c8210e020362500c60d104127fe410877101b127f641080fb01b127ee410851b01b127e6410837701b127de410802301b127d6410899301b127ce410832901b127c641087ed01b127be41084c301b127b6410847b000127ae4108131000127a614383010bd9279e0a8828693cb226c14349e38b0a0a1a4f0c221050d277e375828693bb0f1c14349db800217e441049d9894600024ebc8a900012756000885d06b1274e00087b706b12746000888d06b1273e000857306b1273600083b706b1272e000806d06b1272600088f506b1) (q (ReplayFast.packedGroup 6 0x6d263bcc770b51351e19d872504ed35165cd85f300f9350e52c837501e1350655d8be3101d30465978c1105952cae0f38582965b312c0d14b0f954e2a9419d8b0f165a228c13b8b210e4a2cac4a94b0d80ca2d943f04b0595ea2bcc1218b0518122c3269fcbd502321d843ee4c6f81ce31ba69ecc65105d34ee23783629a73277c30187dc9a6f2f545568aab0bca307c40e4d358f9e2c5a58aca3517c628a45bd8449162934ce20f8ba311dd34a65f18b7f1a5134c6388843a9a5f1e442f881109a5b3004574826f12e134ae6008ae904de25c2694c83f16f2159a693cb99103a307c4e54c219a3230844e54d2597b20442691cbf115862af463d89851947328c0f04d2197aa28ac29f81749a3f22643a74d1d8486187268dcabb0bb9346655e8abf03f9345e17089b915ad34560bb89209a272f8c55d89b510ee139c3b489709a232f8c55d880e99130d4c40d4b4385fa323c1008173055e00a42de886d16861c7459d8c889a1f2bc458dc3f516360b2a686c3ab1a171be41774c5d98ba206a61fcbe3157630fc2584d0997c62aec257826f09ce25c4683cc5b00152c962288b250bc1341601385f312f531ce435855118e61022681c71d022d34061b880ac98e72bd46394cff972a21f43084c7398e6298c38c82cb181233f61c48243057d33ee5c589c099f3115c1f785af0fce2c3267bc70901f933d6160800914d133ce42184e299e32af455f86c899b7176466d4cef99a610242a8886a96632b446348b3099db2fc44e04ceb89ba06ea674c4950e9d336e55e8abf1582334466d845299bb300466e4c979732176428e8c9700a5339e59b84e299bb193c66e4ce598061c4a671c5a30eea085a64dcc9b10d530fe61f85dc99c320bc3ab84ec99bf02941fa8b050c3933762d98a2099b730bc3154cd98a720d4c05d4cd7966a138a66ac4570e321f9c1f74cd38972090c15f83890595331621f8cc50b2532fe6068593087e0d1c31d841709c60bf44218cbf0df933462368ab7023d31962838c64967306a459c4c8d991a005a584cb090b95323e647827298d331a43034c9798820a0a65ecc0d0b2610fc5138243057e138c3508b33197a01044a082cb134e0e2422b872d0b5e1e541fa832f177e10d45e68c96961712e45854ccf9282269c1654cbd908632f437e4cc1998225ea666c293199714f43744cc988de000a641c68d08e6320a663cbfb0d2229f40eb4cc5859621ac1c48c9a99872ff46334cc18822318c4784cbf95e60fd4165886b0b5e1b0422b89a7128132f6360886a99771fcc1fc4c95992a1b9265cc0c9196f04d41ad4cb58866169c0f54cb386a618da658c45716170fbc2d787e7161531865cd8c60995f2fac3664cad86a624425c9ca931725303660682ca995730341654ca98e5a1e52653c2b70d2d31ce63982ca994b12ac2264ca38f121b5a650c68d1905327e135894a993b1b0437e4c9b88121542621cc4311d932665df8860992f2184185845b192b1e242a74b1797322c5a649c3710555324615b813700c616a2589cbdf16252c464a78980950b2a045428b13879e1bc458981271621323e4d88c8d854231a60b08c691612098a63fc0a90fe631fc4284c8b8d1a1c7263ccc790b51322634683a9190f168c2264c859666202c0204c8384a201e2583c389160e0292640c8e10f4531fe2d188b1089a05243468c7b04a20a3c03c4c7d89ba19aa63dc961174e191a63cc063105e04dc3ab84ed083531de20d813700c531d61b8816298e72bcc1fa8b1b90d62c1458d855098e303cc4724c6f91da31b638680d30ad6261a635c76509c531a6091886a98c301f44bd8c610dc9319e600843a98cb179c59cc959041619e41f38b3898c713740d94c618f120b9262fcc230d4931761a9887698b711bc0904c59973206b262bc23b18ab20bc0de8757102d314e53583bc94432104510829e98a32e6c5688acf06961a9417089470f4e14cc5c78a93152e2ae2627c9dd17aa0c74626c175141e08e2625cb2708a21c344c3856b01a623b4073882e9893305c4a94c478e1a20bc4c380e70ad623b40694c2d97c62aec4dd8363128e09ac299800b185931162a3872504ed310e073882e983f307c4e24c3786b630dc0d34c41986621da61fc361026a222261ecc010bb225c258bcbb910392c864e98b17164130ee5bf829d0ede0eba587c33b0cae151c49d87250d2e2c3a61cca8b139d30de47081c0986b2a6c57784350f4130ce1a989c498532a6c5608abd11d630a443a4c318f1224f2617c37107d130b640784bb157130ae4708360985324f43c489ba984f09744e58c2589ba1412611c78903c1308631b8c1f86a6004260ec9c518370d4c4da4b2d93de27c42f089530d2e2cb260cc93b0a8d305e4b68224967314a459c4c159512273a599c5931665304e1fa82cb160a304615f8388981f302438c4c0d84860afc1c484090aa221aa605c4570b5e0fd2604c98b0d052c16582817e960f2c1c04f4b258ff22c9258fc0b9163d2c8e4398b22980f19cc45a4c058c2e0aca601c777089d300607f885297ff14940ec4bfd870600ba5fdc99d0d252fe619b87f697ef13340c54bf591a616fa5f9c2550e452fc61fd80b097df24dc3134bed88ce046a5f5c39300912fa64b3865097cf0c0c3e54be58932055a5f1c89d0b0d2f8611186ee97bf0f340414bdd81d6) (ReplayFast.packedGroup 6 0x1e241388aa89d2f1e243198b8e9d2b1e243e64e938f120662748c7890c993a3e1238dbe9d1b0fc46df4e8b938e36fa744c7bf17013a1e0a18b809d0b1ae45c04e8381ba29a2740c4f31bfd39fe1798b6c9cfb121c5124e7b86da200a73cc47718a539de3d48c529ceb15646294e738ae2314a738c3b50fa939be3b38b449cdb01ac5a24e6b827a2bda734c2f515ed399e1e48ba89ccb217c55c4e63833a2aa2730c5db1551397e4718aa89cbb17545c74e5b8fe602a272cc1030675395e200811c960712745814bf191462c0e1e88b0298432fa46104c9797ba325a689cc011a25348e5fd8d229a0b2fa46824c2997aa30a2697cbd91a5d34e65ea8d38989b2f546264d439802350a66dcbfb130933fe5ec8cfe97db2fb466d4cfb97e233ea5f9cbf30f0d39565f880049ca730044b84e5198021972727cc01073939365fd80609c972fec18c4e4997da0ae2723cbed08a539165f6877c9c872fb442b4e4197b224ba71fcbd509d538f65ea88ea9c772f542f24e3997aa205271bca27110538d65b780b29c672fd42524e3197ea165a717cbf502c938b65ea87dc9c572fcc00f4bdf97be1502714cbd90f21389e60284b29c4b2fc42444e23980a1d02710cbf10f79387e5f881409c3b2fc417b4e1b97f619d270ccbfb0fbd385e5ec83de9c2b2f640484e1397f612c2708cbfb1309383e5f983729c1b2fcc07b4e0b97d20e8a704cbe912f5381e5f481fc9c0b2f643084e0397d2156a700cc05131137fe52186e09bfb2ac405f4dfb97be05626fccc050bd137de60280d49beb2fd42e94df397f6266a6f8cbd9022137be5ec82c89bdb2fec0eb4deb97f6148a6f4cbfb0701379e602831a9bcb2fa40474de397d20f726f0cbe91229377e5f482309bbb2dc43fd4ddb97da101a6eccc0101e1375e60085109bab2fec3484dd397f600b26e8cbd50471373e5f4859e9b9b2fa43824dcb98021d8a6e4ca411021371e5ea88b29b8b2f542564dc397aa16926e0cbd502e936fe536878e9b7b2e6c03e4dbb97d21b226dccc0100a536de5ea81a69b6b29b44c74da596fe36926d9cac517ee22826bbcabb1aed32565f18c9498a728d40fd4b2f97e22cba678cbe919e134665f48d189a372f8c68d4cdd862a3372542cbdf15092c5e5ee8b16967b2f8c59e4c7b97e231ea699cc051a6535965ec8d64972f2a745cb4b4596aa2d125c0cb8118a52c366028b0c9aa72f646a94db197e2208c5b584f6944330045104c4f9466313a6c0cd81075936be55d8bb51aed36b6600830a9b572fb449a889503ba171a6d4c14911622142569c76d15a5369e23785aa9b4b2f8c02f823d0acd35ce5ca8d729a8f2c842a38a911a8e0adc0d14ad395a633926d1cbdf0f35368654d89ca99232f7c2314b0f97aa0a942f24c17936a2aec6bb4d8398de1ba441781e70a7a160c6c18c170eae08942768b0f083632440d14b3595d221d260dcc1b10352cc659883470c76105c27182fd18e62cd26cfc9b51b3b0d4c38f4d9b86fa09426ccc855145234a26cbc48f10a21b443844d95971e0dc43d34d9397da04126a2c7f118022bb45208bcd1a89272614d89c89a2b1cfc3d983b31a2936460148d89855e2c160b98cc58402323e64780cb068e331415f8b05087e36242c94c6598ca20ba6c7c347082d31be4178c6f1651363633680931b17147c5a1c4c91a7b1894665cccb078a34f259bc14f1b0f361c59b8c0d1685362660682fc9b0f31cc59b4ccb808a1ba41c88cca9897312c374853d151e0a4a593cb271b0d312e6258d87951a068a665cb2d0525305e61c829293ab27546658c1693ab2a2c1494b1d963a2c9e2288b26982f312c58eca8903452c0e58e8b029a9f36146a785469b0b361460b89d5139d36164e98d8112a5360e5488292965b2a445964d819b02360c06c88af06b1360e6c188210fde03626c1c00111920d626c0cd811b0600042dc83589b07208419680d89b0303640b783589aff2f7c15a889e9afb30141404b21987208945478a8b0cae25b44518b2112a535ee5938a9108a2068a6bccbfd122d35de5f185dc9aa32b0455e8d509aeb2b0455f8bed0a5535ce5f88ac3157a04a45e587bc9ae317dc1a74c0d94ce29946064d6f97be227a58fcb1f04ed302654a8a970b2932ae5ec8234992b2dfc0808a29040d35166a28c950615356e60284b3149619ea594c103154e2c3c5944d4d874a10ea685ca2916fe1fac1d28763040e342c1ea4b3395220a4c599811714ca299c38e8d4d166a356c38c8c09195535366a6868c9adb2ab455581d3177613c259cc0e7167135ae6028b6b16c626226b4cc810381359e5628acb0f4134c64b28d309acb1c1c5d089189ac728f451b8a5b09d212826b0c96d0b15357e0bd8a5b0455357649586dd1449301e02e83ad180d356e6878b349ab31eac4c04d578e122142583cb07059535565f68abf15820ae26a9c46116c6188a69acbdd1a69354657487a09a9f27cc6a381030e1a261c2b580d311da039c4174b378b2610fc1a380cb040205cc15780290b7a21b43cb871d05261a3459b8d4d889a138c2d1863b075127260768437107a221c4e48b02981b30346a5cd0f181d2cce5488ad116620a4c1a381170e3a1a3422685a3075218ec20b84e305fa31cc5994d498df20eaa585c53d043d2cbe22b8a37147629945338b2f1616187414280a5170e))) (q (q (ReplayFast.packedGroup 6 0x39647e9cc4318d93eb66c28fad139a27447a74fd195a2164c634ca3f18d13f3e6878c9b00422c1a7e6cad118e13f2e72d8d4698e332746384fc992be12e477a8c0b1a3a00845c18e889f8f28fc6354c71947e31c27cfcf9f199d3f167978fc392fa34c27d5c9fd13f63eac7d68b249a8f079c666858318f2351a7dbcfb718253f064fa8b1f1f6a27f44fd8f33188a2c847d68c8b194e3efe2c18c789f6331dc6458fb09f7b2a7454f8caa9f77299c5328fb99a3a337c7dbcaf1181d3eb65468fac950f361c6708c7713ea3eac6368c431a3e2ccc7d04d619ac22a1c31f865702b52a1e54389ce9f6b35c43bd8d1518ee3ece5998fb18b0633827d7cf331d493eb66248c149f5727d472c8c449f532ecc7ab4fa792663df27d2c15f1446229a7d1cbb3048208ec7ab8c1d1a81351e4fa8d469f433cec6224f9f94ce299425c8cb09f3b3e744fd8ca69f3b27d458f4cc197d22e646604c6194822fa46304b4197b22d027cdc58d17aa28bc6948d0d0fb934de5ee8d369a4f2f746934c3f97f630fa5f8c05d08fa221c4a9839917e12c0e02e847d110e18fc0268b029f332dfc5f183850acd34c66008a5b1a6134266008d08987b2b9c61e4c9994d604d44968c989c6f11bc1738e369f2f2d64067887b0cc13e5627e88db1bf93e4e5ac862100aa19826e4cb570aee1a9c6e44f9194d61e2422d8c989bbb1e2434c8ddc9f1f1e2423c8e369f1b1e243978dfc9f172d5c0d78dc89f1329ac1618c989f0f29ac0508c989f0b29ac30f8c989f0718e471b4f818b9a37f26b1c71113ca358a61bcbdd17762a6c5cc8bd50caa213c61b82829eff2a7c5eb82cc9efb2a7c5eb81149ef7300c0be4f7997ce2afc1254c3b94622f8c61d4f7797f22b1c05a4f7597ca03827b9cbe50a0132be51e8cae9ee328dc5fb84d89edf28dc5fb833e9edb2fe451c84969ed72fdc56285889ed32dfc5f1805e9ecf2dfc5f183ae9ecb2dfc5f182069ec72dfc5f185669ec3300c45d4f5f957e2f9c2db4f5d97c62aec2734f5b97c62aec4734f5997f22b1c1fe4f5797322f7440e4c5997ba31627aacbdd17320a0a7a9cbdd173213c27a8cac517ee1bca5f5cac117d62b2c39c49ed95822fac565826c97df2fbc4f6895c972727a4237852717252e5e5a98353043a2e5a7a7c05d08fa221c32b8bf09e9b2d4c3c486e7172d3d2e5a98581172d35b65ee8d6c97872f9455e8bc2978b2f9455e8bc497832f9455e8bc09e93289c37c816d0e053d1e51388ad0e0536f65208135112e36f27a2ca4108de15fc6de4f4394820d4c10d8dbc9e8329043c486e51b793cfe52083c31b793cf6520814d1b792cde41781bd166e17dc3574b39905e2ce40de4d71905e2cdc6b84ca78346329c2f04b25964a068a68acd1503453cee0d182b706753ce60d1845109a13cde13b873d0b8611aa591c2770e7a1c945914c6584ee170c08e4cfd99fa0b2a634c38f00821d944054d8f871e0bf46348d8e9a070e3c0208c690d4131ae635838e98e331c41c74c8d85fa01046468416994b0bf421f8d8e96232c4417e4d8d9b1a0bac17e4b438292085c5a188b101f9362e6c58237029133160a48cc519492c165828613042d33de10b8cf71685362614986e31b120df46814d91852601e46c888cf022d2c2e149874f16163192645c2931916045a79ac5e102061a5a799c0350bc1347668e80a4991f323c2b0848e9e631b442474d9b8dc601e46c48d9a99971b8c03c8ccb132e0fe2797c6e3132e02a269ecd3d06661b8a65dc0791976332a584c86b0f2a2c242a84c9d993a21aa674c041087e1a826c3cd8719d13cb637c89730fa92d1637c844116893cae37c82f09e531be41e04f278df20f526ffc56d028e37fa5b6c56d06d22db2792c56d0cbe1f52791c56d04193c862b689749e3f15b43344f1d8ada01ea78dc56d04912bde09a87bb15ed2b5e09a850315ad2ae609a845915713c6609a89c29e2f11bc0df8ad69e2b11bc0858ab8971f11bc39b8b8e9e2711bc2d04f1188de2012787c46f007d3c36237830e9e1711bc1ff4f0988de100a5d4c35301022ea2783c353018a2e3a782c353063d3c0e1a982329e030d4c4004eff86a6009277ec353049d3bee1a980b69c6b033c46a8e349df3033c41c8b6c944b033c09f8a249403033c3ec8a0098a7033c1718c529def033c1518b449deb033c4aa4ef3819e080a534c91d105229a2778c91d0f8237fa777c91d0a162db2776c91d112228925c0c91d09162e02775c91d04513ba648e89689dcf247409c4ee5923a1902771c4fd0f0a2ae2554c4fd09c22aa2770c4fd032a2e3a76fc4fd04ad3b7627e88d09b6b0dc400e8db49db70dc42ba8af69db30dc439d8aa89daf0dc425b4ed586e20632769c3710d113b461b883f69b7f18841638dbe9d9f18842bd8dfe9d9b18841a288029d9718841178a009d93188418687d49d8f18843e44ec58c420cf2761c62109353b0631085169d7f15dc1af8a689d7b15dc0098b6c9d7715dc2ce8a009d7315dc10a8b809d6f15dc4408c529d6b15dc4228b449d6715dc4d44eb18aee1d1a757c57704fd3ab62bb865a9d5715dc0974ea98aee23fa753c73d04b20b52752c73d080211aa751c73d12762c8a4e4c9530c7e0e640ad4d6192a618fc6b089c89d431e244478af69d3f1e240078ad69d3b1e244818ba89d371e242998ab89d33) (ReplayFast.packedGroup 6 0x2a447fe50cd99c2160c0f38e5b1aae2c445798af5206d432e670858303ce396c6ab8b1115e62bd486050c9818229647424fe989820dd46a5507396f241ca67bccf719c63fa2863c9f5217f33842c181e71cb6355c5888af3217d43162e78d0ea1872e0c71350c189820dd481b4cf19766195467850bf95ea40e2843d04f210d3f2e79d8ea499ef18ec1d48b2d19ee338c7e550bd82663b9430a8df31baa17ec3168cf49b8b2afc56080971b8942ee5148b791ed12cd654d8ac1157a2cd285cc09719c542de8098b0897db277c4f989f117a614fc5f6820517ee2d3473950b5a10622da848c9f913ee1b6c10790911c5942ce5628ac71b06393483e9058a1632ba480a50af969e1cc473950ad8a7e34e2855c47119d9391631d83a9157e2b046ab8ce316222b1c72286771c91412e6c3904aa15330348428ce0a14f41bc4d18c64a14b338c22a8ca0a1472d1c81f50a184de393a84fcceb1eb942767ae8c1d1eb133c628e8cb9997233c284dc241166d42665a4909793ca38aa84ac19f1aa5424e0e98f58a123354c4ee819f0409423e68b8c76a0c703046879063181d42367288c411eb1422e5bd8da51ed2303c0108d0ea11331dc826508796223384842cd57210a160a83dc63b0752321c72d8d571622303463488b9124a19f483d8ce2a10b396c0f34d8b97ee14347398b4f1b1540ae5488e5719c240aa841cc811ca5420665081e6a0a3257c51789df20a23da283fcbf70a1a39cc5a78da8a0fb30c436b4cd999b231ea83dcb2718e22afc5608ac5158e413c82c8ca90c5617646178e48a0f31fac0e8903695732ae4394506b8db628bc4f081191c5941665608abd20b129a677289f5168e2de475b8f691b4a29cc534507799362c9c6388ccf18ee41a44af9077167a2c245dc896b20d541de5b78b7b160e41d6427896b1c1541ce8098f68a0e32e9c6fb4c0d981a31cc588506f952235c468a506d9622355a835c51d1c1537162ec8e46943f13041ba884b1f71382e55f8abd1972382a6e1cdc3143e3712834cb2718e2334c7cf8c9b19c2339c2c181e71cb6355c588906795e62bd467c506593be3742831ca2920c304047b3505f8b9e415282ec1d32041416e6958f2ea0b33344797505788162e2c7425055968e279c739505394c23a12828cb631ce5413e57a8af319fa4114609504d964230645489048a0972c8460c8a9119c231dc824cca713de3ff2823ccdf1a3a41165318c0ea087268c79b8ea5208327bc799503f93ce250c739503d818239cc5118e84a07728a442a8f66a07314641939037981e302a50cc76f187628646e95035957e2af432a884f1c1540ce08c8dc2997332e47aa5031897214641938cb0a05f304c5838bc703a63e442778df6a05b339c64d8519064e352c67e502b98ee3cea814c9f913ee2a3c6278bf103d2370a581ca8f187227264e489cd13a2274c58150279e76338463b4c1b976e216c6be8c1b1da53f665678fd8a04b2cec1d48b2d1b1636a47e5cfcb1621408e51581191b8d31a62c98b27159e31a2593cb2d1ab236346ab8fca963b2b0c55e8bcf1c4938ae2748e6c98e32b3c6384f8f947e31aa706c83f16f23da47208f7d9e361eba7acc2411ea5381e57680751e893ed67da89fb13ea3ccc5914df59a1e164a7c1cc0d0b253d7e02e8d811dc13e9e5dd8f529acb26946fd4ed3895e3d72649c8bd1ea52d062c98c9b19a6207c5728b091f8728b47e14afb93ea27ec6538b1e9daf2dbc5da8baf1a2e2cdc5148f01870a3d9268bcd8719c12c065808e4a9e072adc5dc87cf1396004459f8fbd17721f3c55b89cb002230cc7aa8c2509023c0c4dd8e951a4e090469d86ad108e22f42898aad1a2e2a2c7808ed715b22bec5738e1305be1e946bc4ed79dae2f547a88b9500762d0276bce4b158e3b62780ca8b1e022bd476c4f01958230bc55f8ac315162af45dc8c331eaa2b647808cb3167e3b5c76a8c931da63b446b28fa719563d7c7c181d31ec22b0c56081d30a3a37d26b2cc2f1c8e3b5c76a8c931da63b446b28e0715b23d647be8e0d1ec2074c7af8f8e9a2f2ee46198f5515b2345a6fecb5906a609946fe4f5f95e6397a706cd931ebe38326facb95066237d4715878d1c8e3d62715cd931ebe38aa6bdcd7b163a2c9c74b50219bee31746d6501f9cb2407c7d68ea51212311280fcf391d46242458f501d8c7628fc6c78c6b18e6164a80dc357103e3f943278a59161a343c16b8c0ea03317646dc5017a0262c2480ac5d91ca5404e3f581d11a95404665d8d570c762c441d48d83190e3282807cca7163d400e4e58c1f1ea9353e4ea8ccd1a9e400c7f68c4b1892273a806cccf19393f5e5c58fd6a0171e940fb90099b5232ea803c5fb1bd140165bc8df0a00730646218c6d200627bc79a5003988631b472c8c44a00314fc5f84fff97fa38027fecf3b18893fee71688c31ecd3fe621c83d31fe93fde6438e5b1e5e00346d44ff59e6631127f8cf3b1fe13fce5928f3913de2c7a7f8cb231fd63a8a7f7ce5713463ccc4f78c649fdb27344e88f4e9fd727bc6534d8d9ab236346ab8fe99cb6360a7f3c8691f153f964be864f1b953f8e4af8a610c5a127c7428b651ed12e062e78b809fc32e347c54fdf93ca2d447364b318c762cc46068cd69fbb025c71e4cf9897233e27edcad11fb328fc6814fd79caa33ec20e8bee9fab)) (q (ReplayFast.packedGroup 6 0x442c83a910305b230f455b8e531b5a1da413782a517fa3d6c734800b1a7638ec333910d1b522d0c65d81dd1bc23794274910e9aab3f6487c8ce71936334c86d90af18e62cec1d48b21152235547ec90db13ce339c64d8cd312be33f45148b672116343c6098b07181e2b9c5e38da516c639cc5fb902e9aab355483a910309020b6455b8e131ca642dc5fb826f20aa39a4752883b2201443e44a8204a21b00ec5e78f86a2172fd486d8fd919ce31cc59d83a91936334c1078b2d16422a4468b8d1f18ee079c79d8e5b1b521b0c0fb8b071d4a2df45a38df09f7f079c7df8f3aa2033cec6d48c77220b396c595cb2b19c1355668b8c772099328e7098ca318f540be7098c99111143e66738c7316760ea464390f91e5e079c2c18ce118ee413287cd0db13de339c64d8cd30db641bc87c90db1fb2339c8178d55205e2fd46738c9b19a6436c8578fd918e62cec1d4820f20de268c815858303ce396c6d486c303ee2c1c7538b4716fa37c26aacb031456355483a8c3ca1f32c2480b8f331cad405e581817b2211355664d8cd3215e1b6c6398b3b07522c0c8328107047e338c5a1839f197530f616c817919ce31cc2ec8c3d1aaa21c4734502fa05e339c64d8cd321b63f648378b21202e41d424090b71c262fdc82a9042a02f345c63b904ca16f339c6398a8f151636bc74c86a4a05f339c64d8cd321b642bc4f38fd912be31cc59d83a919fa28a48178b67216e422c6878c1316062c1c607810702f62f1c0808da516123d9c5b18ae71ce62fdc7c886d70a9e384c80b86c3168542be4f390aea2132c0c5159064a05f436c6738c7316760ea46438c9b19a61b6c51490652056160c0f38f2f216f339c64d8cd312be33f4514908b160e436c7ec906f1346279c5b38d0f181e04046d28f6716de2d8c5bc8e731d4e2fdc16f90b718262b9c8174b6793ce28a451a895f0b9e29847398b6716c639f40868f62a0cb419458150db9fb2436c6738b2115223ff463b8ce10b06079c6398b3b0752321c88490f91536339c8828b0916422a447fe8c7718e62a3c5458ac1157a440468b907504ba30d473484af1eb63a6435251099e5e2a6c88391031612345c880cb2115223ff463b8ce71936334c4af8cfd20de268c809907314623da479b8b6f16e62cdc3e78faf8482349a87ccce7220a2c245908a911ffa31dc670858303ce396c6398b3b0752321c64d8cfd19a6437c6509075082243e4239839f160e36a487f8faf0b66352a87cc6551a31441e6738c73151e2a2c5608abd1cbe2aa47848c5b186a34ac734510599ce2c845488ffd18ee33842c181e71cb631cc59d83a9190e326c66980d7220a339c64d8cd312be2c845488ffd188a41bc4d1910719ce31dc639906f151e2a2c3e78e5f1e6634ec62d910121f1441e79b8d991e65441668b907502f20b646e28ce322062adc7298dad0ed22ff47ad800b1a762c3c882866717ea32840ee857d1bc9441683a82d922062adc7298ce718e609bc734848116422a447fe8c7719c2160c0f38e5b1936334c1078b3b075241bc4d18e13220a339c6398a8f15162edc6bb8e990d494416583910519ce31cc5478a8b1b5e3a6435251059e6e2df441d8da9054e2d2c6f8510399ce31cc5478a8b1cbe398c69d8c2b1c7a110c7ad5101961e2adc72950ff94b6339c64d8cd3103e28b47f250fd8e2243927d7cb8714b6102c3438e849daf339c64d8cd312be33f48378b2120e63b5c7d74cfb91d233ea87dc8e91bc143e66738c9b19a6257c67e8a2910aa422c7b18b0716de2dcc59b81d31eb2318c61982d900223944814c2a51c7943ce57f8e18a1bf339c5848a2d18e62cec1d48c871936334c40f8fc49daf404c81d50eb8f4a0c1461050f79b8a025c0bc8c251c79436e7ec906f1346436c87b906f13462c846228c6521d62c0a87bcc65160641bc4d18c65164231146738c7316760ea46438ce10b06079c7978c9b19a6257c67e8a8f15162b0455e90f71456339c6398b3b0752321c670858303ce2a3c5458ed719ce31cc59d83a9190e33842c181e71e5e437c5748ce718e62b0455e8bb51b5e342400586a51e1243cc75050df9a2e339c6398b3b0752321c670858303ce3cbc5748a2b1936334c4af86db19fa2b0455e908b160e0b7c86f8ce718e62cec1d48c871e5e1ca46188c810dae416c57b50df90ea27a486f8e2c9daf2c2476b8ce71456326c66986db20de40a47994ed799421e9476b8d17176a35dc74c86a4a1ef3cdc87b8ce718e62cec1d48c8719c2160c0f38f2f15822af483a825d05b2334482d90f4a1ef2c248398d1720ea097466884351cd212bc7ad8e990d4943d621a8e68a0eb339c6398a8f15162aa276bcce71936334c4af8cfd2026422c76b9075160d43ce21a8cd095ef384c21a8af6a1e342ec68b50ef974235da814c31d205143b65be8df0a1d727846738c9b19a61b6c83790d51e6543a67b188c31c5941ce5189072a1cf16cc3438d4aa1cb339c64d8cd3103e37645248dd6a0e341c470250e39462422a870c4bf1bb1437e5158ce719c2160c0f38e5b1936334c4af8c7316760ea455f8ac117a6230c3c5879919c617647238179116e33ac6408daf1ca6345c5138b7f21bb3d8c5b08e7ca1b72c845488c771ff9436683e8e12a1af2ecc6bb50d59456434e08c8e2ca1a333ac6bb4e0b8a3a1e9470550cf9642) (ReplayFast.packedGroup 6 0x79c797907504ba41bc4d18c65160628ac5748c9b19a61b6c5608abd1ba227a443a4cc799ce326c66986db16422a448158ce1221231dc7fe510f97ee374a885cca319ce326c6698cfd21c62c24885910f198e40fc8578b6b16a62d8c5a3907f07d614b461a8ce718e62cec1d48abf157a35cc62f8bb719c62d0c60b8cbb19660dec58e4c35960e436c6878c13181e23145738ce71936334c1ab8c7316760ea45618abd20ea05e422e82d91b8a36b45a18bfd179e389c5fa8e20a0ff331c6518ce71936334c81f8b6316d6250c8718b0906ae23cc67e907f198e328c6738c9b19a640fc5a38b53215e443c8858c73151e2a2c6b98bb71aee3a64352507f960e436c6878c13181e2b9c4628dd3150238045fe907505b236b258ec5551c0543be5738c7d978e3e426b9cce718e62cec1d48b2d16422a4468f8d1703ce31dc72d8f3b1b523a946b98bbd0252117463e87cf1c09331e8878ce71946438c584910b18e62cec1d48c8716422a447fe8c7719c2345c2c181e7198e0fac6788ca0998f339c5908a911ffa31dc670858303ce396c8878d171946438c5848c7316760ea464d8cfd19a6331c6738ca321c62c24885910f16422a447fe8c771a2e2edc6bb800b18b6440c55b81d31b59331e58390db1a1e304c6078ae7198e2fdc2388da9179e32647c3810f19d643bc58e4c5f976e35dc0058da71b89331e65188c519ce2c846228c9b19a623cc8378dd30bf63cca887cca319ce326c67e8cd3145240b486290ed02022d946078d0f0c5a414a885cce7194631cc59d83a91936334c83789a3221640fc4a190af16a62d8c5a390ed221e40ac75385831b0e2ed40f38e5b1b52317c663510f9946339c64d8cd30db6443c884510b99ce328c64d8cd30db641bc4d18c651606278451588b91ba1317e62f8d76998f328c6738c7316760ea46438c9b19a623cc67e8ac3157a35cc58390db1a1e304c6078bcf1c422fd443e8cc707d63282887c8b9160543b66518ce71936334c4af8a29205a3da2871cce71936334c40f8cfd0b5a3fa45168a5b12fa376261ec7991b8d43166518ce71936334c4af902d1ecd41ce7998e56a1b718b453089911aa943e614c8dda9aab2e0c7424ca39946339c6aa8b0921f23f6464d8cd312be33f45968b211522436c54d910320e6436c87c8a9b2206339c6aa8b09145a326c669895f19fa413463b8d172026431461e50739cb6079c2c18d1f19c241cc8718c77160e3cec16f8ea4a1b7328c5fa8ce71aaa2c2486d8fd91936334c10786db152243b46738fd921f2443c64d8ac1157a442c6738fd921b643e46aa8b09221e355c6518bf513e627c46398b3b0752326c669820f20de268c5608abd14b241d412e8cd117ee143483f8da913be278c5c58b03040a3a143438b070fae0b7c7988ea70d46354a885cc13086a334483a825ca1db396c0f3858320563384581910918ee0c7479d8cbb08e61e948768b06a18b339c6aa8b0914b2328c86d8fd91936334c4af8c7316760ea467e90e320262c1c7b486c316ca36a41338e84a21f328c6738d55161243e486d8fd918e62cec1d48c9b19fa334c5908a9115822af4857910f218a442c87f8b07176e1b0c16f8d771b52002c72d8f0903ce30d42c18c1319c2417c7e5cc771f9543fe6738c9b19fa439c87f4ca3a1f2328c54d8ce71aaa2c246398a8f1516440c8268e5f18ee34ec68b89cb0f9e3b5a80bcc25090143164f38a2d12be404c7b48f6716c6040473990c5181d328e651901719ce43e486d89ef1fb231cc59d83a91936334c83790d920fe277c5818f331cad328e72d81e70b06338463b904ca1b32b0455e90d919a1405e6738d55161243e486d8fd91936334c36d90172056160c0f38ca31cb5355687c8fd919ce31cc5608abd1aaa41d412e82d919a234b487a4d559aaa43e47ec9107221d41f654d8d5120fa392a887cce71936334c86d90af21f23f6436d8c7316760ea45908a91221e2fd486d8fd919ce31cc59d83a9190e326c669820f0db641bc4d18a910d8607dc1cf8b0721da3cec63b8ce10b06079c6508af71d4e2d1c5be8df0a21f36a472d81e70b0640ac670910915ee31dc0e5900b1e7641547524af7960608fc88450ed96423a945a390eca11728a48454d55a1f23f6486d8ce71aaa328c72d81e70b06338463b904c9aab43e47ec90db19ce35546738c730e5230c464086d71a562bda6aacd551cb6079c2c18ce118ee41326aacae918e62cec1d48c9b19a62b0455e8cd110ea27a483f4ca39936334c85789e718e62cec1d48ac3157a41fc6518da8a1f3339c6398b3b0752321c87c8f2f03ce160c6708c77209943e687c90db1fb2339c64d8cd318e62cec1d48cfd215e3554584910f205e442c83a9103156e42dc6738c9b0d8644345838c130d0e43fa85bcda91cb6079c2c18ce118ee4132817cce71936334c86d8d551612296c85789e71fb231cc59d83a920ea11742408e1317ee39cc5b58b53205e2fdc6738c9b19a62b0c55e883b1c42304c5e58e850d0e2c1a817cda91cb6079c2c18ce118ee4132887ca2d12be2d9c8098c3d9a1e3d9c0808c0e9aab339c64d8cd321b642bc87c89f313e23f6406b8c7316760ea46aa8bf5187a339c64d8cd321b642bc7ec895f18e62cec1d48cfd16422a445148b672116343c5838c0f0d860b7c6d28da916f2396c7df8ea4987b)))) (q (q (q (ReplayFast.packedGroup 6 0x31a44af909b1606277c8288ca320d62cb48258e0b164e31c4667904d18ee41a483789ef1e66395c84d8ac1157a27d458189df1b16334461886d70e5232043158ed5210e41dc86c8e4b1952111c5748d2b202a3dda828cf691ece41445b08101021a39f453b90cca1372c9c6388ccf18ee41a44af8ca320d62cb48258a2916422a6c84d8ca3210e382c4fa8b2718e2333c8358b2d209641dc59a8ca8a13742ec7b48ea516de2dcc3e7909b1a4d382e5938c71199e328c5908a911ffa31dc8549069210e257c70590bf18d1382e5908a911ffa31dc834895f0db641bc4d18c65188a328c8358b2d164e31c45478a8b15822af47998e0b19522ba459a8b0321aa27a443a825d18622aa436b903f958a2b1c7254b2d8c760ea46438f2f1b062cb2835cb2718e2333c835906918ee4132849cc6d16de2dec5b98d1d212631526b4c9e714523da47b38b6516c604046298e7519ea3a265308e8896cf1b4c4c18ee516ce3ada835c95f20d62c9c6388ccf1946412c5148d69207e2d8c7b490c718ee41326b4c95f20d62c9c63890bf199d36866d08d691b5943de87b85d91b8a2adc85a50bf96422a447fe8c77188a328c825863b0752321c8378fc11e6642fc81d506b964e31c4667906b20d231dc826506b994641ac8258a3114b6257c5938c71199e413463b8b0f13ea41dc7b48f67170204048664b0f98ee257c5908e0b18892d9e5b18f689c17328c825863b0752321c8378fc11e6641dc81d506b964e31c46678ca3209a31dc854908718d232a48358e0b196a328c63b89f5209628a44af906f16422d9c8668da516de2de478190429c172c9c6388ccf194641ac4f7904b14521b6c8378f331cae2bdc8418ca313ea31dc4af904b20de2c845b390cd1b4a2dbc5bc8e0b208541ae83789a316423114632906b1606412c514895f20de2c8479988551b323d8c8218b6f196a3c0e3e78f03161e41b47ab506ba0de2c84622904b20d63cca5c0c5cf13ce2d945b18b811ced418e6588a3116fe3b9477590c51ece37645b088631dd9331e5bc8f62a0ef07443f590cc9d4f1cc45a78eb6a10f30448434b43983e3d5a6a5c7cf1a4d362e5628b111b1541b642385131ca635a471d4b0f98c630cc16c8011161e394a658c4b903a21fac6584b2d8c760ea46438b2d1e5e34f46a3906c9a470e7c69150c5897228c47b48da503a232c2610c655184140b63d78f1b1bdd43765bf86db12be371c461878b21b9420e31d83a9190e2cb46508d47202130a65308fc89c1725ac705508b99fa0c9c28c8fb6a1db08ec6a0507f8eb637ca885cc651605328e6518ce718e62cec1d4910b20fe43b48458b3518522c2430c8ce31cb6079c841508b99ce442c6398b3b0752321c79781e7210530a654d8ce718e62afc5608097185238f457786ad184a39a461788091c8d40a66d68e51156e40a2876d07f1946339c83789a321da442c8458ce7194641fc64d902d160e41d412e8ac1157a43146688bf705b233f46a58cd311e631cc59d83a916422a445748bed1a5a394c4f48e690bb218045a18ce31b52134c4248de89687396c0f3858319c240ac63b8b031ffa24947398b4f168543b6584867d1606395c63289ef1e6543166398b3b0752321c79781e70b06338463b904c97db2b0455e8ae910ea3fa612e872919d632047ad87691ca540b68458ce718e62a3c5458bb71aee3a6435250a5990e429472d508b99ce326c669895f19fa422c83f8ca319ce31cc59d83a9190e326c669895f19fa41bc4d18a91205a079c7f48ce718e62cec1d48c87221640b40f38f2f193633f45748bed18ee345c51490c521da0e140808b6f166e303c120826f03a63d4c6208e5297db339c6398b3b0752321c8858f2f1cb641fc6518c9b19a61b6c5908a911e763ff472b8b0313be28ac4928ce317da38b27f4cb091fd219f425a8b031942395c632902b1e76361c85d8ea70c6241da845cb072116345c63b904ca05b328c6738c9b19a6257c67e8b2d16422a442c18d1f19c240b463b8cc720c63ff2663cce71936334c5968b211522160c68f8ce1205631dc58190511ff941fe8858ca319ce326c6698cfd20fe2c247f48a2d198e35cc80d8d7320ea339c83f8b09145a328c64d8cfd1fd2334c4798bb718be2fd46ea8bf7182e343c52c90e498bf28b46738c9b19fa3fa462f8d0f14b2439280dcb072036339c6398b3b07523efc54d91029f7f321c5908a911e5e3efc61a4c17945a339c64d8cd3103e33f46398c0f1cd20e945e38dd9144e3e1a6b9cce720fe2c246b98d1718ee41326aacce3197530d60458c351d4a0c5c63fcc2b1b5d331e8858ce720fe2c245168ca3193633f47f48c7316760ea46438cd3198e160c0f38f2f20ea117463f8cc719ce41fc5848d731b0e31cc5478a8b176e35dc74c86a498ff2c1c80d8e5b19a62b0c5fa8609109236a463f8bf70c02304c52c8d5498bf001c6738c9b19a6207c67e8c73181e39a41d28bc714422ff46fb4d73945a328c6738c9b19a6207c67e90c5020206146078d431a1d41fe8858ce718e62cec1d48c8720fe2cd479781e7210530d669e8c87011618244248ea5199636a45da830519fd352e4c888c51a95420e2c18ce118ee413259acae9166a30a439482a5210541fe6738c9b19a61b6c837907f13de44247998e56a0ff339c6398b3b0752321c8858cc70b06) (ReplayFast.packedGroup 6 0x395c6668fd49f1b2d647c64fe995d23fa27e9cfd319e141de6238cf09c8b3064859cfd31e712b0e6238b24a19b0d347364dc592d63ea283dcb9503ee38126b3c34d1d69346e5748daca0df1e64837509b8a7e38b2800c18719a93d264ef89f114561b6c7a490011c59423e5b98f989e932d345aa89df146a28ac36d8e731cda38b46e88a73069a1aa43c587e3063a3dbc73e8f4906cd433e669828519da2e1c5834fcf993633f45838fcf030e303a678cb1f1cb23ce46228faca2171aec7b24fed9fda31226b0cfed1ac131fe6238faa9a7b18ec1d48c871a7a3cbc6ab8d8316223eac6368ccd188541be15d8dc097db2fb4863906f164231fc863906f134627bc287910a98ff3ccc72b8c450c062c0a87dc76b21f52fb6863906f164230645488bed20822c0c63f904119e22c0a63fcc7f218e1d846348c0d1aae396c0f3858319c231dc8264c7f9e66329c63b90a918d21bdc6224fdf801a3f7a678d0c720de2c845478a8b19e2431c8378b21151e2a2c21c904b208636bc3528ceb090240fc74c4cf19e663a9462283d3209636bc3528ceb090240fc74c4bed97da431c8378b2118322a446788ce718e641bc5908a8f1516410c63f8e6299e333c486389ef0872423c8674cf19e66329c63b8d1707a631125f6d06f13462c0c72b8f3313de3192738c743112a39c41228ddaa1b312fc6e04ca394be3e2a593c7cf1ea9431e8638b2718e2333c65190d9209a31dc8349087103e2fb46548cf12136420a5f6cca3165a2a6c5f6509b99462cb454d909b176619544e58d3b1a3533c684d896519e22ecc68dc00b1a36426a678ca2d19462cb454d8ac1157a34ec7848da71c7a21d48538097144e33dc6c5c78118cd43668638b2718e2426c65190d9209a31dc85490871b1631a42d683eb195233c48414d19860a1e9468c8411184a025c71d50d9964e31c466790d920d231dc8264d23923e3b3282ad0f31af943665938c71199e328c31d83a9190e43647e0904d18ee421c82a8ca92197432c52d881f145a25f46ec5055a18e2a3c5458abd20aa2a6c5748d2300161a947848d671d31348e84d8bb31aed4156590906f21b2431c82a8ca3218e426c6918ca3218e436431d83a9190e3f04826907b0016369c6e28cf70d4a2b0c8664d2399e2420a82acf33188a250c82a904321362ed4781507b9daa426a866cca318ee23cc3a18b2718e2333c14c8ded0c5a43342be907a9587308c31d83a915862af45fa85151a462b146c18c7b2165348e5478a8b1d3142ce6d48e5aa1db2eac87650d99946413463b90a91b1631a2853cabf15822ffc3658cf7012e391a6c5d09b151e2a2c76a86a519d6120481f8e989dab2ecc6bb507b81561bb40968ddaa2131f3c69a85131c71431e8639109194641045818bfb0c760ea46438fc1209a41ec63b81e70b063382848ceb919e944265938c71199e41bc5909041160628ac826910918ee277c8348c450db640cc7994cf78c760ea467b4fe98a3a36b2884d041160641bc590904d18ee41a436d910920463fd2705c4c1074a376281ec609118a37ca863cca3218e31a48548c772099431e5938c71199e431c81e8ca320822c0c7058b2718e23fa48488fe9194641045818e0b164e31c40bd8ed51952421c63b4ed58db62c8460c8a911daa329a848d04d18ee421c654831d2106328c31d83a9190e3f0484d820f20de2c845608abd2122362c8488b2120de1b6c62290d51e65431e8348c77209942468268ca30c760ea46438fc1164241bc51589df188a42447994fe9a07a3fa4705503d994641045818b2118322a4459689e1207a31a464d90a918ee329c86390d49c17382c5938c71199e429c8348c772099382e5938c71199e382c8348c772099362e6c58cd121b209745fa87a519d6410c6bb8b4716de37c2848c11918ee328c31d83a9190e42448598b111aae396c0f3858319c142464f7906f13462c845fa87a521223cda76ad0411606278486a4fe999464104581909b0c760ea4643906f164230645488fe90db6328c8208b03209a31dc8548c691daa27ec65190411606041c6918ac5158e360c7258e5b0ad2369c7224d2398ee328c4fd8b111aae396c0f3858319c13b565f68a2b023227a47164fe99e66329c63b90a918d23f0462289df1b163fa40e5823f20aa420c7528bb515ef1e9461f4fe995d2426c5608abd1fd233425f6cbed213541963438c12a1a32ecc86850a7964e31c466790a719464104581906f16421b6c8268c77210e32a45199065188a40cc79950a7a09a31dc83486db20822c0c84d906f164244246228f33204627a44f08beca07b2c9c6388ccf207a1b6c6518b2d0c760ea48378b2118322a4485389ef215e3ccc6538e5715ee420c76a8ac5158e360c6918e5a9dab31dc4fa8ca31622355c72d81e70b063382853d0a71606328c59689e120de2c8462290d51e6540f68348c772099431e36d8cd2a08341bc72b9041214d348e6918da89c171b6c6518b2d20de2c8488490a7160627848118f33188941ce5b08b5f1cf9442683789ef20e6442284dd09b18ee4132830d06119e9426e84d8e0b13ea2c9c6388ccf1946412c5149069218e257c7b48f6716ca2d8c080903d219941ae5c58eb8a0a32d84080810d1aba29dc67a509b9c1627bc4fa8b2718e2333c651904b14522dfc837904d1e6631dc72b90a920d2)) (q (ReplayFast.packedGroup 6 0x2ae472d8d571666160c5888ce118ee1dec31d83a91b1a3f346068ccf15e62bd467c8fdf1b521b6c56289e51f5a2ab4643900b1e6631145a68e2b1b8a328255ccd1f223a311455c8f32a23b28bc4f28b4d07a64472805ca2b176a279469f90171fa2402c61f4d73999a42d483b511da23a39b26e2cbb51b8a25ac66487db19fd3dde88a8d8d1f9a2ccc2c18a89139e3eb45468d3d1eee396c6ab8b1115e62bd46678cf919c21b6c63b877b1fde35cc4e44f77a22a2a244e78a8d1eee44546668d3d13ca3eb460c8f9b17b22ecc778800b1aed3e6e5858f9b188e3cd26b9d12b163a3fd27bbcf77139138fe54d850d1ae638fa885cb732215451e8a38ea29faf102c7eb5149979a3d028a3cc471e7143865a48e6ca22b44546ab8e5b13aa312c4e790e11fd945165308a7307ad450e10c8ddaa11f28a48474b0fa08e2dec7b48da5161d45064ca88cd1d3d44fe63b8ca6a27b3154636513b8aaa2f2c70e4c3d9456041c61e51399fda273a817cacb158e40ba89bcbc51e8144d67f689ce9d073a0c3168e88992f2d244f28c96a26725f46e5513194b616b46ec512f9766343c61990e6a25b1e94708505d93ca00345a88eb4957310e48694f4994562154893c4391ec543866668e44992f13a45a25129986639aa6cfcccd1c89447636d89e7223944ae36d8b4d13ce180c5158e6d223b39cc4038dd0a02f278411f8c4c961f008481b50238872408a69ecd3d161e405c88e8a89151a2ccc4e7858319c231dc3bd8fef2256396c6cf8bb914562ccc2c18d5719c231dc3bd8fef15e635647e68c0d199e2bd467c895f0db6413c5018acb158e2b147d68a8d15562abc87a863b075244a45dc8a2b1aae35647e68ccf19f21b6c7d68aad12d6439435b8c631862120464b87a51c21325e7e88c97145633e440f86db0cfa430488f90e11ba227a42a54c9799522ba464b854b19c627a43cc89251b8144a6808912915e63f346678af519f2207c36d8b33063a25948908fd121b2449c83c8d1ea25332a457491291fa2449c68f8f49188a3ccc42a843921aa3d8c4f48b7b1572411c5d282df20b944ae4e48a9b155a2ee46a551298fc6447c6e8903313be3fd2893cbb9224b44946bb50d99456375c5108a2321b1447e3b086f71fe9448667c881f0cfa43044be8a209b3f396c6ab863b16220ea46438fc0a21b153c6d6511da23a2a9c552863b0752321c6458583221a3fb44e74ed7844e0a748074c5f88720f4c8074f998ec21bdc75d502f8bb2364a837ca2b20dd44765878e5b1aae18ec1d48c8722222c4280bcb0f1a7a405c5878e5b222a355a55ccab90a952ca662a8c5720373b44680901aa02f396c6ab8d591f9a333c59985831f5a43d480b8af315ea2ca467c8c6d19c2257c63b877b208644745998583202e33845948e5b1aae43d47d68d591f9a30346678c770ef6410c5798af519f2257c1078c6d158e2b145588aad205e3e647d68b330b06338463b877b20862bcc6ab8d59181a2bd45948c6d14062b1c5628c5f20223b5c8918fd1224a35da76bcfad1666160c6708c770ef6410c7e68ccf19f2083c5588aad1dfa3b5c62a8d9f1aa613948904d9f9aa637c45eb8b7518aa315c6cf4f999a3e2de45148d991e6631145a38909200a39047cc8cc721762fd45eb8c5517c240e46d18fd11a020ec4726502f9fde3eb4821895f1512273c5998a8d139240bc778800b1aed40be68f8b791b321634799911f205d44765d68bb318aa347c1c28a29223944966758481207d448e07780871fe944867998b471889447e4ef8c44a1c328ac5138ae9195219f48708dc2a23b3664663911b9e66242462250179cb6355c31d8b110752321c7e04c5f95362ab462f4ed797ea243476b8fd10886405a6cfd0ed1b3e368a778caad1992343c77851199be223e4720510b870a442c7cc511786f239b288ac63b0752321c8888b11154a2a9c4e78fed221a322c2c151139916160a7f6cfed13a63122888cf9d18ee33846458582a21b306488689ef19c231dc653510195da01d435e50179536336c80b8e3ca21b338463b8fa0a16f16d438b8d491acd40be51490e98db6257c87451079452231c2da8ee51a9243a287acc7f1622311c5944ed797ea24347e88d1119d6120470950e7936a350258eca2b13ba04642878e2ca1a728ac4ee90d2986b2efc5778f1496872a6c32a8b431b6d440e5ba83491c813efe36d820f1cda29166e883791be13bc65568cc91e1638ce5c88fa89a1f2ecc6874b6d821a3572773cb5510323c847598ea91dce3dbc53a8a7314ee2db46ae85ff0eba0b14719884d11963bc2719cf751c6629147004d6596ea0d246b24d0f9a1e3ea2872cf571a1f0b4c7a94c1798823d4a62fcbb30caa349a77ecab1155a08ec5d590ed136a3bf46ce901b9922368c0538f7e9ae7405c7084e2581f23d9270fce1f104e3892836cb7509ca39027cdc11910aa3e6a587cb0f199a42d2587cccd20ed42d64f78ac318863eb46368f3518313fee54d89ca9e3b2a6c4e58d3b176a002c6a04fd59816008468e4dbd95da17cc6de50b3999a42cc7d68fd51d4942ce8598ea29e8f291c53b82db0cfa3dd478e8f469e930f4c4af86db13be27cc5158f491ff5359e4ef8a2b1c5a37443c587e3169a2d5451a8eb31d6e359c6ae90bf94ee3dba561c9ef199a2b0a59ac7e3206540565a88d669eef) (ReplayFast.packedGroup 6 0x31c48278af515e62ff42dd871b208e32a45c28a571f1527365db8d7698ff28b43438fe49a8f2f243618e071b1b1ad46fb4d619b0a3582815cc19222631b479c4b03a0562c0a6abcca51936164a603c9f913ee1de48368b5b169235946034fd395363cbc561cac3199a3f4a64ed0a918ee4132638cd5918e22ae464e8cf29ae33ecc7f74d1593463ece3bd8c771f6635c468a4d599ab2355c72d8d8d1a8e31fa820d041157127464e889cd13a63d3a796cc9b19af2a4466b8ab89dd3321c6c28d611dd23cb469c8f2d1dd2321c5928c6d2226321c6c28d61216e321c6458583164a38cc6364d399e9e34e45928c8b18da160c8898b251c6631b289cc9d5189644e285bcb751916160c5928c6d13ba2d245aa8a2b188633846668c771942329c58f8a350c0642dc6f8890d0ed6291475a8e6f168a260c1b38e791c5a3dbc3c58a771dd929165a48b750c0642dc6f8890d2232390451a89dd14562914369898300b63b9c75b4a4593ba2d245224f2d9dd236146b08a2b190e27bc28781191e5a27bc7748c8719163b246c28d611692143c58e805b1e3641b46438c8b0b0627bc6788c6d18aa315c5d9824121ce3bec6198b911f513b2668f8fd29e5b3d3c0cf8fd319e2322c68f8ccd18da160c6508e330ef2269479683f30b6a3b0c7638ec91d9a352444a8491150a2cd47b64f2da0da354c5ad8d650ca6352479684c5206538ce5d98c5518ae09048738efb186638ca774cd851ac2321c77491031dd2321c5928c6d2226321c64585831b0a35844ee8b4916aa2fa45158ab9225e2dd487a8a351586180c72d8d57181a2ecc2088cb318c635ca606cc0d0c0628d45ba89dd16922d545f48a2b20ce1b6c1078e731c5a37446f880af0f16206473e8a77148e3dda833cbe51aae180c51a8b7513ba2d245aa8a2b19e612e4677859320ce28d45ba8b4917d21b4c4c1805b1d523adc78d8e41223237c477380db147e3dd2833ce2d0f321e2c6718a3f18d62bb40138c9d199e419c6528f31118e1c5c7768eb714ee2fdc6058bcd150530367368eb51cde2d1425c8cef13061c5c2428e790b2638b46e88df1015e1e643c5856f19c63bb452b8a5918d632fc2f980271e6143d669e8b1ea2073d3c5928c8b18da160c69c912f222534e629f8a2b1a7a2c7c3018b471a72440c78d805a9eef3dbc794cf751e520d9a541cf431f113cc688c8df11e62380e5fa853b1c0535ce873836f1a1d44be592912f18d939ee7a084ee9dd336146b08a2b190e27bc28781191dd227bc6438c8b1cf636146b08b490a1e2c7402d8f1b20da321c645858313de33c48978c6c9cf7347c7e94ee99e9e067c7e98cf11916347c6368583225e2dd43bc89a51dd20fcc7618ec914a62c4a774cd5320da2d6c6fd86531dd239ec37c80f49cf7352479680471cf635cc81983b91436153423281cf15063db2897cc5518ae09048974fcd9e8602ea88acb9b15da3c527d8c9f31f623e82889cc431916347a69ed1131a7934265748d089a7b329c6708c769bf71de46fd4ab98c760ea455c8d3c9c4b2e5474e4fab94523eac6368bad177631547dd83851c492ae66438fc09c57279c5a68e2a9a7b34f455c8c770ef644546c68fcd1eee2ccc31d83a9190e43d46668e5b1aae3034588904f216a257c83b8d1f2002445469e8f77155a34d43e78c3300223fea800cbdd177240045568d3518c6120435b8c231d221f3c5148fcd199e2bd45798ac9158a3eb47e88bb9155a2b44318884f19822f045ca913a9fa32c3c7fa912d1fa140068088f031f3544b65638ac5225941de88a8d3d1eee2ab469a8c33136a36ba87ad0f51aae396c83b4ff5853a089c7fa505794c2415a7eac4b91faa34745789000a01734745c38c0b1faa102c7444af79eba1da472850c594b628c438890c519620bbc7938dd69a7b2ae463b877b222a3eb48218f77157231dc3bd91151b1a3f347d68b331a7a42d457b8ccd1cb6355c6068b1115e62bd4667900b1f9a333c57a8af318ee1dec7d68b33187e34dc68f500ba02230fc68f8bb32016448c8928fd0a01742648058f3518da3eb4321820f1666160c77e8c5522062d6c5a38d65188a1de47994f9b903e32a45168fc49a6f2ab46878c33136a2ecc32a8d11088634da61fcb7912be28a46cc8f33188a242482f8da5206d446e41f911a95ef445479a8c4318d93a2e49f82b51d153fe641f9094a11b2eb48464f359f5a3cd460c5077999a41da6e2d01b03e53c065b98f009e6b3cd44f78cf09eef18ec6e28f769abf27846af4dc58752321c7e0509b96f636947b4802119e93dde55c8c770ef63ddc88a8a89139e3eb45998a8d1a7a42d47f786db13922784805909b1b8a333472d8ff91aae2c446068ac513c22bdc6904ff99a3e28bc7fc853f1c59371687a8d571cb641da57bcbb51b1a22e411f8fd115ee404284dd1151eee2ae463b877b1512273c5468fef13923eb48218a2b216a1b6c69e89e1222a2ccc2c18fad19c231dc3bd8d731e6631144f889f32135402e7d6900b1e6631144f889f30da9402e4fb89f90da9348e2fd8d2295734454599858319c135ce28790d4a137180c84d86d4a16b44546c68fcd199e419c5888d571cb6333483bd0b520ed3dde88a8d8d1f9a2ccc2c18a89139e3eb45468d3d1eee35cc72d8d5721ea2c445798af5199e33e467086db18ee1dec7f790431392))) (q (q (ReplayFast.packedGroup 6 0x25f45104fe79a720d5c57a8af319b2302c6078d958b660b5c5864cd9903e296463f4c7b957231cc2c98a3f18d62bb466b8aa7154a17cc63d8ee104b93f366388ab918e6164c51f8c6b15da413c7f68ca919c2160c6678af515e62ff43278965208e36445e485f31f992e365c68a5710263e2e0898f8a9fdb31c4670858318de31cc55c8ccf19ae164c57a8af3154e2a9478380bb1fda2ba463d8cd919d236543618fe7208d365655c8c730b263fb454d8aa519ae2a9c78380bb15d231ec6ca82fb1d2e153c4dd8c6f159229045e1816b13952b266358add1b5933666388aa518e6335c5538f0701763fb45748c7b17ca2a6c5658ac50a963a5c2a78ce10b06322c6378bf5199e34e41ab828515ea2bcc66c8ae919c2160c6458c8707522b246d64cd9a08e33647f38cc5170e42ac5b18d5a9fcf2f946378c731572413c2c98075028a31ac7f38d909fdb31c47d98aa5154e273c7f68c7319ae3a5c3878ce10b06322c6438c6f17ea2ae46678d3911e6164c57a8af31b1240bc5828fe118e62a945538cd71d2e1b5c5638ac51c953f866748fe10a5a33cc82385550c62198c6629043191e11c489188351bd93f866388fb318e633842c18d9119162a9c5528cd71d2e1c3c8178b051b12273c7f6854f0d4a365464383a918de333c69c8af515e63f841f58c8717ea34e44798af515e6336486d8c0b181e1d6c79f8d151f660fac5fa8d3911e61d0c096875b1bd640f44a1912322853cfe79f8dea9fc3411c5648fe10252410c61f8d17176e2bda679cfb30a5a2fd469c88f315ea2bcc66c90db1816303c3ad8df31bd6448c238904310fa331279fc471198940be04b902ea287311479b8f3302d202ac8a18c8e9fc32ae464383a915920bec6398593198a2f147f08c6b15ca2f2479f4fcd9f9a31ea564ca03098e4072637cc6f154e2a945648d890b06338463b90b713a231244e74ac995922ae46398593147e31ac5728c6f19ae2b2c5628aa7154a2a6c2a58ee104b93f866388fb3034a297c6398ccf1a720a1466b8af515e62a9c5528b8d08e214547f08ced0f262d2c82389cf1d2e3fb435b9043177a2c9a89bce91226d31be6378c731572164c51f8c6b15922b945638ac51c9a15a462d832f1b5931be55c8c730b2628fc6358ac915ca335c5538aa518de131c74b854f1b5931be6388ab918e6164c6748a3f18d631bc6678d3915ea2bcc82390db1816303c16b8cf29cf32ee47aa4cf399e634e41ab8c7319ae2a9c5528e97139e1adc7f690b718ee33842c18c8b198a21245c38d5b161a2dbc5fe838d161e3642637cc7115922b946398ab9199e335c2c98af515e62b1c5628aa7154a3a5c36b854f1c9a36b467484c7208e336669c8af515e6231486d90369c3b426465050ab970e21248554ac998e233cc6398ab9209e164c6548ac9153628fc6358e1d198a33646388aed18e62ae46678d39103e335c57a8af315962b145538aa51d2e273c78386d71fda02ec63790b70f42415c63b85f3181633846078583062a36444b28711144133666398ab9159228fc2c98c6b15da2a6c66b8acb158a2a9c552854b1dc2097270ecaa7154a322c2c18ce118ee42dc4e88c49139d3bb65188dd6961f19547aa4c6f98e231cc667859315ea2bcc5638ac5218231ba806cc7115e62bd466790c1145a34e440f8c8b1b1233142d690571c1640da564cc7118e62ae48278ca9145a333c69c881f0b262bd4579897d159233a486091311b12160c6708aa718ee42dc4e88aa51892273a564cc7319ae2b1c5628aa7154a38445c78568a0f32bd4579907893a716cc1d28dca98df39346744ca38b66303a571cd7d15c637da7f3cc71153634e45658ac5170a3f9c3c98ca919462ba42a54cf3947e31c46798c731572333c8278d3912be335c2c98c6f15ea2bcc6358bd113a633a4564900d19522b945878c71157231cc2c98c6b209e333c67989d319d22b248068eed19512c3e5879047098e387466c8e790b06347c67090391c6631dc7f88bbd204139e66458d9108aa2c12587cc71199e34e41ab8af515e630145878d911b120e3430490db1816303c16b88c516192c3e6398cd718de160c68f8b0f19c231dc76b4cd9a032025c0f98c2f205d40366c1900d0b5a12d46cd4ac995922b1403a8aed19b231ea70ecc7118e62ae48278ccf19e6164c4e98ce9201a32a457a8af3154e2a9470e90391dda345c63b90b713a231244e74e1d98e231cc55c904f199e33cc2c989d319d240346548c6b1c3a2ecc73c4e1d98e62ae42c98c6b17a2335c5648ac5154e2a9470e8fb3157231cc2c989d319d234e44af8aa7154a2e544e78fed216e410c63b912321e1387670e8b8f10c93bb655c8c730b2631ac5d98e7995ca0cbc55d8c7319ae2a9c5528e9718a21adc737cf5d06de3d4a522cf5d0ed2393a5d0c4c722772ef46fb4e3382ba42ea806caf515e6430480649d3958e2b144e98c7319ae2a9c5528b8e93a715a4708500d945a25f469c881f1b0628846ec896514b6366a587cd3912be2bd45798a29161d31ee5658ac515361e82679cab918e6164c6798d3919ae2bd45798ac9158a2a9c5528e97171e397435b854f10ca31ec5f288fb18d62b5c80689d31c66411c89d8ba1192538ce638904f1a723f9c65484131ca142de60c8c7319ae412269ccc7115ea2bcc67c8cce9fcf295c5c28fe693a7) (ReplayFast.packedGroup 6 0x319c84086cb1ea12b4e6648b99159e3d4c7ac85b11d3638dc5788bc71bf22b4c6fb50819fba2fb287eca2d21fa420463b904ca1fb42a463b904c958b2a3c5458e5f158a32d45168c9b19fa43fc58390fd181e0e9464f90130901327e64d8cfd21fa303c5318c13178e327c55b8c011726437c81a8bc7006641d47c350359c2640d478c8b40a06b2eec52d8cef103e2cec1d48c87006640d46fb8bfd18ce1c4465081e70b06338484450df9c3211cc86f81e70b06338463b904c958b42a463b904c96072cec1d48c8702f61c445628b02a0ab25ac73c4f51945a2cec1d48ce31fb232ea86fcb3b0752321c86f50fd97762bc4809804b0902001c87e8f510d862f2c82a50fd97762c845478a8b1c260b7c8268ed9208631dc1a5911b1da6345a86fd0df1941420659d83a9190e338468b858321fa4202809ca8f15162aa2724cabf158239227ecccef12ca296c40f897d18cd39264388e48a1c7438c7ec4b11964227e44f98f33188942167dd8ce11622421287ecce7193633f480990fc9ab32e146354c7396422a4479d8c731d4931c67998c449b432ba46d04b41951e2a2c73150f390ee316c644856921e634ca891cbc715ce40826abcc6f1aad3ece7d99122a25331bc8944fef9f663fba652cc6f194a2d0480e502598de4092821cfb320853236637863b191a3e0c6744d8f98de363a654cca918e13e7e7cf8c70955331bc5544e5f98de397a76ccc6f1db13cce7d98f329cc331bc7304e6b98de39aa734cc6f1cd13b6e6378eda98cb31bc7504e6398de398a68acd1518c93a666378e98a0b331bc6524f379a2a3cda667cccf18e12c466378b10967731bc59d4c27944e21d2562d0810b0543f652d90fc9b071e04671504f98e2333c825906918ee31ce8638b21152224247d0503fa096446e7d990c722362c82637cfb318de2fb48638b21207e448c82187cf18de2fb46398ce7209e2cb454d863b0752321c6c18ac5184e416281fcc6f18e6339c827863b0752321c6c18ac518d2416461886d7207d413e638904f1ab23ecc6378b211f36410c5f690a718e6339c5018c010e2216b469c901118d22a6c8754d5999522a9c6ac4f9b9f6631bc63990c71642448c6348f9b158e412a7cdcfb318de431c88d8b209a7331c46378bed214e31cc673863b0752321c8278d391b06280c6548f9b0b5a21648088c691a3233da563cac7158a392c2408ceb1da9429e6388c7318de333c8278d39103e429c6ac8ca914b641e46388c7318de413c8538d591952413463b8ccf19ce34e450190caa0f331a483c8c851856222481f4c85976635da83cd04b20f228c46ec8a491bad35666ac8fb318de2fb463990c716422b3c6428c6f158e2b148688c711f6631bc5f68d51199e2c8469c8af515e630fc8218bb91e054346868904a990b32148918ff52086412c69a8cc9001636ba6a8cfb318de431c6398bed16422b1c5628a9b1aa209746318d352086448c83e8c68a14f2a9c6388c6f17da31cc673863b0752321c8278abf157a34e440f8d83140632a452d90a7216e31bc5d9904b1f6631c46378bed18e62c848638ff518d22a6c667904f19ce34e440f8a03158e2b1483e903f195215a4518907914b634ec6eb89cb12ca195480850b798e231bc63990b718d2400c6378bed153610844e58d3b0ad240fa801cbed1536413c6548a5b199e339c69c881f1406400c32a901112ca40fc2b484811a7633ac71e898d1a82412c83c8eeca00731bc8018beca14f3e6c2898a2d2022195471d86ad002230bc65990a7198636ea553cd591f6631bc8638c7316422b3c1b78aa7108e144c6378bed1a76316c71e8e3b156e10846dc4aa7801615a481f8c8522463fd4821904b17723502868d0d11c9542de6388c7318de413c654904d18ee333c6738d391406432a637cc6f0b06338463b90b7154e27445528c49139d35c62f98f4098df31bc63d8d709c0f2f447034d8d9992363287cc0ab21f131ee6388fb318e62ae4667859315ea2bcc5538aa518f633a45158fe7218219f48908ee11a72207c5118a491bb13b86770911f13a231244e74ee19a721b6c6e84fe798e2413c6548c711a72257c55c8c730b2631ec6748fe718ee3b8468b849f14562bcc6678af520722b2443b8f671f8e04046078c0b1fc6346c6c44ee1959226d486b4c7b98e6335c5538aa51e0e31ea565c9dd063a374263dc209207d40365748dac959331cc66b8aa7154a3c1a868d0d109013f9e5538aa5216e274462489ce9f9b08ec7ae4e7b9cf637da7f6cbc915ca4082890cc71199e2bd457991209ae335c45538aa51392273a712cbd11c493f1e2c9832f1f8d31be6378c77154e42dc4e88aa51892273a637cc7118de31cc55c8ccf209e164c57a8af319c2160c7f68ca91f9a362452d8fe712ca3644564904708e615548064fe79fda33842c18fcd1fce31c455c8c730b26413c7f68ca915e62bd466790c119d2335c5638ac5154e2a947258b8f0ad140368068ce8959331c4827864f19513f9e638904f1952362452d8a2d1a72207c4be8dca9f9b31c46398ab9209e3fb46548c6f17ea333c69c881f0b262bd45798a3f18d62bb47e68fe7208e2b246388c7319c2160c63d8d911572164c51f8c6b15da2a6c8278fed1952335c5658ac5154e2a94388854b1dc20972564cac918e2333c55290791a2e2aec62889cc9593)) (q (ReplayFast.packedGroup 6 0x356c2418f591dea3c0462a504f8f163d1c73e4fcb99a63e7c6ab4feb9e763a8c7f58b229ce327c44fb8b1e99472bc45a08cfd19462c1a6c7cc11147e363a4e4cd6120923fbc60aca8d13923052722cca91612304482c4c7998f2412289cca8f199a391489c4b4196822ae2536ca6d19f2333a506ca8f0d6e0d5474d8d01152e43f474b4b1f994e2c7a7c7cab915a22c247c74d8da0923fc46b082df1b1a2c9a7fecffd1ac233c4863cc6d18aa2c9c0848cc90d6a34ca7fecce118ee3ff288dcc771e762c8a639cae518e544fe55c8cd31936131c51f8c6aa27b2a3c5e48cd31f3e355c1d48c871916160c79690691bf23a8c084913d1e712c465b28a6f1ec9410e3e78da095832ba46d64c73898e2e8462e8e4e9523334c7968a9096572a3c6698f9f1aae0ea46438f2d1f623612834c2df17412a467d089d09683326c7c7502995e233546674b2194ca436c6698d56a06f2994533903697db2b9c6d64ff3960e3eec6ab4c6f8e622d3c67649ed95722b346358d8f1822326a638c9f513f631c27c9c41318ca2b9c72750bd93f642f27dfc9dd1f7d3c0e5dc8f029a172f8c6008d0a9faf29947eb4f478fc6201c7a34d4d945a30046a6510b9452442a593cbb9164d2fc66c08bf09f2b3eb457d4b5996b23e527c0cb591f0127ae4f58f929f1b2a847c64dfd954237f254cca9913d92fae54c8bea97df28ec5f74b099612164a64dcc9b0b2543a651490e89fdb131c7f650dd945e437250cc29d143138965cd8e2497432f245d04ea198de3a827e7ca9b1395382e5168e0a9fcb28b47f24d3f945634fa6cac64f1b292b2e5198aca987b278461e4b8194c22e02864c37521913c065148f00a1c327748704cd79f9e335a753c9e71d4d3cd679a8ff29e9f36147a7504d98ba34ca60cc631194141268248c18a1fb2a7c5508da29637416458d8592962f2a545dc8513162e0d5466487db21fa2a5454f8ed8a1fb32ac54e8ed898ff296463f4ab995722a3e54790fd18ee4132547ca8f17d92cee28e9054a20b26d46448df69d9f0e1c76750f78b623d4a673cb7b030e3252547ca8f1772339c7814a8f951e43dc8828b3b164230948148c8116813d665d68f5896430b646d68e5115ce09bc7344b3b96760ea46438b21152214748348ca11656079c63b8c731a3e3912882cb3b07522c845488ce3220a396c63b8e4503ce31cc68f510596760ea46719104a0d3333c8348ac116423064548904321322c4489f911b1a2d410e8218b2096232b040ee8b11218e27dc5078a0d142639c4102506996422a44834904f1f952a3e86b86a5151e2a2c74c4ac199ce2cec1d48c871e5e079c2c18ce118ee4132673cbed19ce2ba465a8ac096572cec1d48c8719422caa67dc40b19f5339e87e8c77209943f687e8b091952339c84350fda1fa32d459650fd965a43f46738cf70d9641045f64cf799ee391c5f65041945a41045968ac1144e2c0c63b904c960743f45818c69165a2a6c6738ccf20d2207c6338dd912ca0cac841908508e63082560ca9b151e2a2c5608abd10ea2aa412e5041965a43f45818c6919ce41046678abf151e2af461c90eb165a391c5f650eb99ee02643c089c921062a6c32a90eb1842272c5fa839f08e600440e09025196630ac6dd8bfd21ae412c6398ac518ed391e5908abf1582025c54d8fdd0d5a00440e08c2f186630ac72388471a6a410c86b903e965b43f46739041151e2a2c61c8b2d197205ec38888591392420c67b80970caa38ec76c86ac997325f465c8bd517d932e651690fd19ce2cb452d8a8f208230e44e48cb918ce333c40f906918ee413265cd0fd19ce25948418655197231dc8264cb9a1fa339c5968a5b145a333c834881f18ce34c45fe864f210632e45dd908496072fb45818fb3193a333c83490fd19ce3c7484184b519ce420c87f87cf1536207c5168ac1157a272c4dd8c3112fa319c6988c26960731dc8264e79856237aa78ed0fd193a43fc3e78bb91536333c834835719ce32e46108d27109e2fd443e8a1f210a40945c38e2716f6412c1b78f1ca1ff1f3c5dc8ce717fa259465c9082993b333c834881f145a43f467390c716422cb452d85ad193a43f46738b2d0b5a296c6679069103e28b47d987cf1cf243fa64ed04b044e05743b78f371bae2ee43e78bfd12ca32e484150ff92fa319a73ccbfd1cf2332400590d6958b42148348b7b170e03e41ab8e269f67431c5908fb3208543f687e8beca15325ac65050fda1fa2c8459d83a9190e2a3c545904d1cc2398c74c8c77186630ac4dd8ce10b06079c7978a9b2212410c88d90d71a2d362e3658d8aa1c72dec7b250fda1fa438c8548c77209943f65f690fd158a326c6108473160e43fc64e50fd958a32d464d8c0121fa2aec5d990d700161a944da8f0519122c0c8418da717fa24c45698b069b4f2c0c8418711193643f486b800b1b4e2aec5628a5b196a28b467e8cef103e30045cc8acf18ce35345ff86cb181e3d4457888711c6e35d41918f149607326c87e90d7136a3224782800b1a761a945d98abb158a296c65a8a2d19de207c60090ff160e2b4c5fe8b03180232d456290fd15762ecc64d90d700161a944da8f05191243fc5838ad317fa369c69d8a5b145a33f4677881f16760ea47ec8b3b075221643888fdd1aa93f667ec8c671a9a32ec5ff86cb181e39246714b039606) (ReplayFast.packedGroup 6 0x32c46188ca905b2318c8494ec7951e334c7968fcb0752321c645858319c231dc7388cf7143228a48208e5b199e277c1e98f3518da3b1c8478c55213640544c1906f1c5a2b2c67188c3195217647b38fd5227e423284dca8f1572334c7e583a9190e322c2c18f3518da33dc50c83d31e5a338463b8e7114523b1c8478c5513be3cec72b8c9b199e2cac7cf84b917e214fc716866f0da6260c84d8d67121229a26b3cd1d1fd62ec45b39031196233a465482df1fda2d0280acb4d07a6277c6678eb3202a359c75b8b6714e640c47b74b67930619bc5148b7f1f3e3da47b3905116cd3b1e54782ef1a9211fc4ef8cd31e5a3f2c1d48c871916160c6708c771e76395c5958d671c5a14fc5f84c3199a6333c7ea8cb119522ba489f8dac94332a3c7e583a9190e322c2c18ce118ee272267bcab919a6326c66784b917aa33dc6548cb112ca28646748c3119a633dc6548965199e32c451482ef1e4e3b1c52c897d1b953b1e5478ab919a63cb47e583a9190e322c2c18ce118ee3b1c58f88552082396c67b8ca91452333c658896505de3c9c659878119c6025c3d78f231dea04cc64d8a1919d23cbc54d8f9f0972302c67a83a51b96295c6358c7d151e334c6678cb12082396c7968fcb0752321c645858319c231dc79d8d9505ae2fd41ec84451d1e2c8c6d48bf90f9e38fa63ecc7d1a3930c66188ccf196241846948a2914b22db448591329863302c8148c9518622d02694ca8f1e023f2c1d48c8720823cbc54d8a2919a6322c2c18ce118ee3cb458f8cf110aa34a46368ff11eca31543e78b6f1f5d2db65148b7f1412281c75c8b6916da2c42763cab919a633dc6548a29199e32c44b282ef1e4e32cc3c087af1e4604cc7638ef5193628646748fcb0752321c8208f2f15363e7c25c89ef2122302c67a8101074a372c52b8c6b18fa34746ca82d700363a3c5fc8a3902a931f65e6843515de2efc5dd899518fa3e1435b90f7222930c65478bcd19a63f2c1d48c871916160c6708c77199e3cb425c8b6f16f22dec68e89951b1942461778f27199e32c45148a5912fa372a830ca8f19a6333c6588a2916fe3f2c1d48c871916160c6708c771e5a12e47b4903b1ece2d945b08b1f021a06140809029181629646e5890b1d72282c6ae4a19951e25946698ccf196228a47e583a9190e322c2c18ce118ee3cb47cf84b519661814485858f1e4e3bd41588a191d222c7c11380c120c128665478ef519a6333c6588a291f960ea46438c8b0b06338463b8f2d1f3e286458f8b3d044e2d945b18f6718a6040451190909d230a7481d4cf7951e3f2c1d48c8720823cbc54d8be91916160c6698ccf1e5a12e45748cf705b2153c62d8c63184a3a447498c311d2a35ec8498e471b72410467b82d9184a153c7498c311f960ea46438f2f15d22a6c8878fcb0752321c8208f2f1c9a14346698f2d19ee153c6bd8c6d05b2318c7488c2515362fa45e18add165a2eec7a985131c79443e43a8fdd17d536e66dc8beb10ea152c2468f6a9c9b2a3c55c8cd3199e41045f48cf718b60b646128f2d0a9e3a447498c31097235ec7e583a9190e322c2c18c632126391c67c826f181631b42b481f3185e21dc77f8f2f15d22a6c64d86bd0a962f945f5809710e239347218bf5221e44043618c6b1a3a3f545c28a5d0f264294713510f97ea410472d8fcb075236a45e18b8b159a2b747bc87d7151542966e486d89c8f2ae47e583a9190e3cbc5748a9b19a6326c8148e47151e3f2c1d48c871e5e2ba454d8e5b19a6322c2c18ce118ee333c79690311dae325477a80951b72338c8528beb0eb6443c2a54e4799d210d47c286bd179a2f3c5e14db995363f7267bca8f15723f2c1d48c8720823cbc5748a9b17d228a472d8cd31916160c6708c771936333c7968cf719d240c476b8db92052391c0808bf70c023d9c8588da91dea429428a80951ba9391e5478cd31e5a3f2c1d48c871916160c6708c771dae3cd46679031145212e481481011ece1ebc77a8f23012a391c5bd90931a3a43bc35b4e47951e334c8148fcb0752321c7978ae917d2396c645858319c231dc6678f2d0972391c55c8ae919a6326c66784b91d2630c487786bd0a9634745f5860920322ff456e8d591c4d391e2778e4717ea243430485151fe234746d4913f179644ea723ce5b1f960ea4723901919c6429483f4db9999e40c425c8cf904de36e489f8d1d16f63da48618f230f5d430e66784b919f2302c1378db917fa44fc68e86092185391e66784b917fa44fc68e82d7161941065478cd31e5a27546258d9f226933de6698ccf1f960ea46438f2f20b62a6c5748cf91b5a394c5df84350d0a2d0488a8adb1f0932ce4be8a20965b2ae45478cd31e5a3f2c1d48c871916160c67084b9199e34745bd8fd51886333463b8e71193628fc6358c631eb2315401b8385080a3c04099847f0f5e3bd47728ec31d663c8c5898d6f16ba2d6c5458e01071a29243278ca119522a3c7e583a9190e3cbc2f98bf515da396c6698c8b0b06338463b8f2d165a09bc6dc854f10ee3d046598bd1210e3412596ca8f19a63cb47e583a9190e322c2c18ce118ee41245fa8ccf16563e7c67c8cd514d62f347478c61142a19544b58ecb1ac23fc44ef83d31cee022c1538f6ea10f36a44b582a71fe12a2e54784b9199e34747e583a9190e322c2c18fd516f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32840058b7d17060f6462d8e271a5639926c1c089151e334c6678af919f212bc25c8c0b1db230c454590931f960ea464390411e5e396c645858319c231dc7968f9f17662a7c6788d111a3a32840058d3b18b634ac8248ca91dd229643438a9b1bae3f746c14d0999a6333c57c8cf91f960ea464390411e5e28b46548bb31a1139963438ca898a32e6c6284af9951e3f2c1d48c8720823cbc5778c3115162aec8498cd31916160c6708c771e5a3e7c5cc8bb315f22d045e68e6519a641046188a8b1db22d045d98b991f960ea46438f2f15de40a472d8ccf09720cbc54f8cf11952347465082d70b660f64586888b1e4e32cc18e87811432338c54d8097185a38f2732cf531eb216c47328a9b1955399688a8e651e8637f403a8f4b1ccd2be65478bb317323f2c1d48c8720823cbc5778c3115162aec8498cd31916160c6708c771e5a3e7c35b8cc9001641247748a9b1d3612ec7ae4ed99f960ea464390411e5e334c6678ed917fa41046698fcb0752321c66784b917662be465489650c9e328468e8ed30d4a35c45a04ed999f23b645e68b409db3334c5a08a8f1f960ea464390411e5e2ff46188a8b2126334c645858319c231dc6678f2d1f3e12e476c8ca912ca193c6508d1d1b7a35c40e086b720de32aa57ccae91a0d32ae8248ee89db32ecc5778ed9182e3d7276cced90015305e3b4836f182e393a6b8caed179235c254fccd3132a2d0276ccae918b636b2683c26f1da6341c7274c518d4a3144559ca9d15423a7255bcec316ee3e7c01b84051c022d745c18d7f19e930c66d78cd31e6a31b45da8abb20823f2c1d48c8700161a944da834b1992316c59f8c3115262adc5598ed9153a2a7c5508e9d1956385c5fa879f19422d045478b711f960ea46438c8b0b06334c66784b917922f3456d8d1d18163d647a9838d18aa211c2028b771bce222c7938c7f1c9e32a2618c00b0d4a2ed455d8fcb0752321c8208f2f18622a745508af919fe2e6c5768e9d15be43da67fccd3168133de52b8b851b96380479180889787084c5e150f79e121af257ccbb5136a2cfc6188a9d153e385c55086a51d2a002c6648abb1f960ea464390411e5e2e6474e8af907763dac16f8ddd222a2b6c87b4c31951e002c6698f2d15763f2c1d48c8720823cbc5c78a97222a2d02849ca8f15723f2c1d48c8720823cbc6698f2d1916160c670909318c60b646188cc90ad233dc6508a291cb631dc7388c9b19fe19544b58a191fe2359c7728b6716f242ec671847f0f5e3c6c8028bf522322a3c55c8bf5217604cc5148cd31e5a3f2c1d48c871916160c6708c771e76395c64d8b2b10aa434c08c903317e2067c7068ecd16962fe42328da919d214347085119963e2d1c4ef91191ba23adc6cb8bf7015e33a41cb8e10a00b2a3c6b38cd31e5a3f2c1d48c871916160c6708c771ce23cec72b8b2b200a354c5a48b4717e2067c58f4cff951e3f2c1d48c8720823cbc6698f2d1916160c670909318c60b64618841119921f6c67b8ca11452396c63b8ccf097233fc7e583a9190e41047979093186600447e74cff9432359c67f8d671f960ea464390411e5e424c63182d91862104467b8ca119e2396c66784b921761ebc78d8e091f960ea464390411e5e424c63182d91862359c85d8e5b19ee32843d78f1b1a0a33c47e583a9190e3cbc669828f210e2d02682cda9054e2d2c8024e099a3a38246698b4b200a2fd46828b409c1336a414785551c1133fe7f88bb919fe36a45608bf50c6234745bd8b871ed21ebc7918d5a9583334c6828b4096cf334c7e583a9190e424c63182d9208233dc6508cf11e5e2d9c04c8ac119512d9e3cc8ee51ace370a772ca8f1ace3f2c1d48c8720823cbc6698f2d1916160c670909318c60b646188c770da63b9481d8b1f13be2d9a69eca8f1ace28a46698fcb0752321c645858319c231dc7968ef31dea371c81d89df163d421e5768bd11e792a2e5478cd31e5a3f2c1d48c871916160c6708c771fe1424e5478f3518da424c8208fcb0752321c67b8ca119e23cbc72d8cd31916160c6708c77199e3cb425c8b4115da17cc79e8b7117462f245e88a8b1eaa421c68e50939f960ea464390411e5e33dc6508cf1184a41bc80a8d67151e3f2c1d48c8720823cbc67b8ca119a62d042f98cf1184a41bc80a8f2d1eb228a472d8c8b0b06424c4ef89ef164a34f46368c55165a2dcc8478bbb1792441c1778f551b7a35244b580c91c5a3a8c3cc8b47223237c46718e031b2d424e5478fcb0752321c8208f2f19ee32846788c2520de40546698f2d1eb2322c2c18ce118ee3cec58f8f3518da424c62a8b2d02661ebc5dd8ec31e363d54603896b1645359e5478cd31f960ea46438c8b0b06338463b8f2d08720f4c58f506f8caa2a6c6db851318b140565478fcb0752321c645858319c231dc4e44cf199a63b1e0138b4099ef2a3c5148fcb0752321c8208f2f19a63cb4645858319c231dc67b8a191d8e2c7c678843921260bbc6a49033063a32a484d8ab9151e2fa467b8cd3193628647968fcb0752321c645858319c231dc7638b1f087228a48208f2f19e2424c1778d4920661f8c674831d1952396c15d8ce321620b646318edf10ee322480a8cd3227e2eec7aa8b9120d22d0280acb2d18d9426e1978b40a1272a3c21c8fcb0752321c645858319a6333c25c8f492076) (ReplayFast.packedGroup 6 0x2dbc1e9890914523f2c1d48c871916160c6708c771e5a424c8148bc71d6a32a452d83a51b962ff46c64b2599f22c9470bccd31f960ea46438c8b0b06338463b8f2d18da315454f81091c2e1ad466489c9164e3fc270bccd31f960ea46438c8b0b06338463b8f2d1a660b7c7f54eb5978e334c7e583a9190e322c2c18ce118ee3cb489f8d8c970328a4667909309723da47b38b81020240a46054d69a1263e7c4a182271ad132ce66790930e2225946588cb29bff2eec649502b976e3b4a5d4ce5318b615a47095147865e36b24e9ca2d13a52e165368cd3170a451c5d48ca8a28f334c64d860919d229b41c68be92126296c516914716f62ddc8154ba999a6326c3048ce9088a3f2c1d4801b07b22fd46438c8b0b06338463b8f2d17523fc25c2ca6d19a6326c51f8c6b15d62f345df838d16b239945d98c5121ad3b3e3e18ece9de7297c779514799a6342c654914715ce40a45df90931e5a3f2c1d48c871916160c6708c771e76395c64d8b2b1ce22e147798c6b0aba0b5c5e68dff19a6326c8498d0b1952451c5c28ef318d62f348148ae7177e3ad42418ef519ce39945d98c511aed37fe5f887c3070e37fc3d78ce71cca2ecc62890d696b330146678ce71faa33d2732cfcb0752321c8898e649d6b424c27489e52052389c5b58eb4970b410472d8cd31f960ea4573902919361b647138b87170a36a463582d7065e2c344628ce9156e153c6d64e279c4e29e46f3514799a6342c6548cd319361824674801b088a0f645fa8ae71e5a3f2c1d48ba9228e333472d8da910762adc36b8cd3193618246748bf51c252ea65cc8ae717722ea472d904097532efc7e583a91b52365c5e7883b156e2e547c38f8902e22ea45508b590086385a55bcbcf10763e42685ccd32052424c64d8ccf0972296c1d28d0b195634742d98dcb01123c8c73c8ce9156e2b2c59c8cd3205212e46678cab1a3a2adc64d8e7919d2424c52d83a50b66372c0448f231a163f2c1d48c871916160c76589ef05ae33dc7008c6b170e2bac6d4883b16d2444c62a8e0116e23e4435290ec96d3334c7968c6d16493b2e81484b9199e32ac68e8e792126296c1d285b31b9618147e583a9190e322c2c18ce118ee2cac7cf8a911d96247c16b8b689673396c8204acb9b2a40ae8498a5b19a640a41d285b31b96163c3028fcb0752321c6458f2d1bc240ac8498a5b20520e942d98dcb12163f2c1d48c8715963284820502b9616444c68f902b194231b459c89d107b211145d68d61228e36a43e7907b1af605c2565d09319a63f2c1d48c9b088a36a45e7883b1de631ac5758f910d4a435a779cb85034a37224e8d0930e22274477989e11a423d3c2748aca9bc3334c7968e5b22712ade8498a5b074a16cc6e580891e462adc3024b6997d240a42d9909314b6372c0448f231e423c6c7938b0d1c0235ac7468b87079628545098e411c5d39e68498a5b20520e9425c8ccf195634742d98dcb0c0a3f2c1d48c871916160c6708c7716563e7c73c90930b5a40a425c8ccf195634742d98a5b074a372c0448f2316d23c9c158890b0c0a342c7e583a9190e28d44f389431bc231b46219113199a2ecc72d8a811d6e0b5c6ca82d10c1236fc6508be119e23af43528d409bc327bc6698f2d164939e65488ecb123e17ec16b8dbe950335ac5028a811ba52da65b482d71c0132ae66990292126296c6858bbb178e3cb47e583a9190e322c2c18ce118ee3cec72b8b2b195640a48498a5b1a16360c5e38cd320523cb45dd8fd31bee39e472d913899572a7c6558df71bf22fd43b68de1227239c472d8ca117e2365c38884911a9a30c46f24d0396563e7c0778d029bc32f1c54f8cab1bee2fd4814909314b63f2c1d48c872082328438884e91a9a022478f8de09957001c67584ef19a63f2c1d48c871e5a35ec63690d72225340e0438eca9fa72eec7e583a9190e334c79686b5000e13bc6648ceb1af631b48898d0f06de3d7273cd09314b63f2c1d48cd319362fd423985550cc633a46d48d97098216b4705847101d23c9c73c4d8399a6360a565cef3212627945958f9f202e2b2c7658a051ded36be5de8bc71bee001c6758dae9a1704046854a8f951e3f4a774ca8f1dd13ec65478fb095872a3c561502b951e40aa889ca8f2225450654791409b3f2a3c6cf5111951e4442859ca8f21653d7e5478f5e9573340c55c4f07951e3c1a6c4ca8f1b1133a66748ab89fb73f6c55c4c8b951e322a74fca8f1d3d3c5e5478f1695af2a3c56b4e5d951e3972635cc6b15712e3e5478b8e9b232a3c6c84e97951e3a5a616ca8f147a28dc7d28d889a9f2a3c6a74ccd951e3332585ca8f161532f665e8ab89ccb31b479a4ed99f1a3a726c1c68b1681412666987f1168134462a7901899eb1ebc79181331f3e2dec5868e2717060b5c67a4c319dd6015a57cc8fb1e81452657785f322913af655c8cd320523f2c1d48c9b1d7a2dc45c38b851b5231ac47d8aeb1e813af675e8e01127e27aa684c64f1a39424e5478fcb0752321c8498d09222631b479a4d09951e34246698ccf15f233e42578c3115162aec8498fcb0752321c8208f2f1916160c6708c771e5a3e7c5d98d11001633247a99049168216c47748a9b222934266848d8319a6333c57c8cf9095e12e46058ed918622a2c7e583a9190e41047978f2317662a7c6788d111a3a)) (q (ReplayFast.packedGroup 6 0x28a41e58a15142e284c0e78a4d16b238046b58b871c8238ba65ecebb197a12e46698ccf212629846058c9b14be31ac5e68a23169a3f2c1d49063086a20ec5a28ff7208132f689c8bf11cb60e1c65e81cf183e2f4c49a854f03e6338c7498c2f0bb234f277bca6f1dea12e46698ccf1a3a326c6748cb3195236348498ef71f9227bc3d78f1b16f6334c64d8ce9196632a46c68eb31e5a3f2c1d48c871916160c6708c771e76395c5958a6314da2e145738ec31ee2402c6c6905d2125402e89c8bf1194241246d682d918c64154591883f033e2d2c1538dee9d872e1442a81331d863bd41778cd3193633a46598ca91b1a3ab47558f2d1f960ea46438c8b0b06338463b8f3b1cae424c595900b0aba0b5c74786ed142a284c6578e55211a27947958d4904564354033508da2722fc479a8e5b070e0cbc6368ce31626423462a500b99a62d027e4d02919aa3f248058bf7164a0e347798cf518d62fd4572826f17512c965fb90411f960ea46438e5b194236a41cf8b249def29bc25c8cd3199e347464d8ce9196632a46c68eaf1d62424c5958f9f1d763bdc5368b851d0e32ac5b88bcd18d62dfc4db8c6f169e2fba655ce8719a632cc6548a6d2126279c77a9063086a334c6598ca914da04046c68c1f0a9e2d045368ae71d5a3aac8498b2b065e157416b8f411d1e2f941eb86fb03e232ba77bcccf21263e7c8148ebf0b9e3f2269eca991b252c968248d6718b615a47094d6784de3942846c5d92119395665a909299db3abc7588ced17df12f45f78e54983f2b9c8a38c1ea0c72b9c7c8854f228e307e6698b409d0f334c6598ca914da424c3988b8516ff2b9c7e583a9190e410472d8ca11b52412455b854f1b5929be25c8ccf1a3a2dec6c68a2921262cac7cf8a6f19ce3da442a8ebf1d7629845c18a091d7132ce6c68a291f960ea46438c8b0b06338463b8ccf21262cac7cf84b914b632cc2c78f271dea2dfc68e8a6f19ce215475f8b831d0e173c5488eba96ff32cc2c78ef52126296c6c68a2916fe307c5aa89e51aba418c0bd8d67164a34f2831d09313ca410472d8a9f1f960ea46439063194213a45c08a8b16923bda60fd0411cb62a7c5dd909314b636346698fcb0752321c645858319c231dc6678f2d0972307c8318ca112ca32ac8208fcb0752321c6c6909314b6396c54f8c1f20c632844b28cb30b1e3bd47808a2919a6322c2c18ce118ee333c7968a6b19f22c446698ccf14d633e48208e5b1e5a3f2c1d48c871916160c6708c771ce22a7c7808d8d1e76424c5958f9f0b9e102c75d8da91b321b0c7fe8b2296233ae45b28b11218a215480789091c2e3cd2655cc0b19562de480a8fea964b14dc7b34b81953e2eec80ace830d6a332459390149967334c6678cb32126296c5148fcb0752321c64d84b917022ff43278d1d147e25f46358dd9179205ec5928ca12081418e58b8b24983f2cac6698f2d1f960ea46438c8b0b06338463b8f3b1cae39c45f88a29199e424c4f0817b1ace14fc60f8a5b20c5307e3698dc6962f3f2c1d48ccf212612e45b88bcb178e36a4605840b1d712b0e7e583a9190e2c946509040964b2eec2398df70d6a332480a86551ea92e068498a5b145225f46e54d8d9452334c6679093121636346548a5b19622e045fe897d1b952e0623f8cd3199e36346548cb1121632cc5c08f2d1f960ea46438c8b0b06338463b8f3b164a366481d843916463f2c1d48c8719a63cb45618ca11f960ea46438c8b0b06338463b89c912d62c5c5938c1f1c752c966698fcb0752321c645858319c231dc5c08f2d201d3a0e16f8cd31bee2f245a04d8d99a63f2c1d48c871916160c6708c77170211fc7968d8d1b32403a500cdf708e633a26c6ccd3193636345008ce91f960ea46438c8b0b0633845c0847f14523cb4741885514de281488d4e8399a63f2c1d48c871916160c6708c771e5a2c7a500cfcb0752321c645858319c231dc5c08a9108fe28a4667909316563e7c8188e911ed23d9c5008b6502023a0a6c6cb8108fe334c7e583a9190e322c2c18ce118ee326c6678f2d1b1a2e046b38cd31f960ea46438c8b0b0633842a4847f14523cb45fd804f10aa29bc5dd911b164a2d026c6cce920623a4458f4a6f999e12e468e8fd521c52e0623f8cd31f960ea46438c8b0b06338463b8c9b199e3cb45c08fd5196240c46548ce9227e29bc847890907a62d045e48bbb1b1929be6698ccf17023f546588ca9193640c46748a2914de24241e98bbb1d6a33e45a08bbb227e431c89e4a6f99a6333c7ea8cb11952326c8188ce914de2de45a090c720d22a2a537ccd3199e3f546588ca9193640c46748c052126166c38b847f16fe369466a86ff0b9e29bc5dd8e75168e2a2c16f826f18e62d0273accd32126279c64d8e751cee27ac7778b5718d63fb46698fcb0752321c645858319c231dc7968bf505be34947f550c795ca44fc35a8c5b1b592c9616f8fec940b2ef416f8cd31fda2d025c0c90b08fe2dfc6698fcb0752321c645858319c231dc64d8ccf1e5a12e47808d6919d22e0448483d3141228145928c95205233546058f3513923fc486389f119a6326c8498b831d123e5c77c8b5718d61f3c63f8ca91e060cbc6d050c79a3a0b7c7e583a9190e322c2c18a9f218d2c961e9890913de334c6678f2d09722dec68e8b250972334c6678b7b1a3a) (ReplayFast.packedGroup 6 0x3bae84985ad14b63e7c7758ebf1c163c9c158858f0972333c6058ead1d563aa45168a91165628fc5078ebb13ce3a9c8498b2b15223e7c5078ebb13ce28d42d68a5b1dd63afc705858f0972333c6058a2d1faa021c7cc8a2516562a447cf8a0f1d76424c4f385ad14b63bac75f8e0b0c0a0e947568eab1d8a2864529875b021a36fa50cccaf196a08aa762cb2b15223e7c5078ebb010e424c2d68a5b1dd63afc7058f270c0a3b1451683a50b1e12e46678c0b1d563f5450c8caf0eb6376c29b8e8d05ae17145258d0b17ba38d250cd09314b616b47568b2b15223e7c5078ebb13ce32d41154a25944a2d8450c8d091cf13a9e7538c531ba62d8c5a6875b1cf232bc4b28f730941283e84985ad14b63e7c7758ebf1c163c9c15886051d8a3b041d28ead1d5628b4595891f0bf6374c7468a0f14aa294c6ed81cf195e32d450d822a9dd7424c2d68a2d14b625f46ec8f2705623bac6ea8bf5212616b452d8a2d1d7225f46ec8f27056212e46698ccf170634745b88a6b19f23f547968fcb1baa40c419291391cca396c60d8d96a063424c2d68a5b145a3ae45c4897d1bb23c9c15880891e4218145c58b831d562cac8188dd51d8a2a4487c829905fe374c6818e30a06332bc65a90309dd728b48498a5b1d723e7c2d6897d1bb23bac25c8ccf170634745b58fd515222cac75d89e71cee021c7cc8a1999a63f2c1d48c871916160c6708c771e5a3fac7328a19153e435c60e8b269bab37545098deaa0633ab4754822b1f4a27947b94fd599a6333c8498a291faa40c46b482ef185242f4537913f19a6333c7ea90311b1a2a447e583a9190e322c2c18ce118ee3cb48498b2b1f3e12e477a8eb71dea02543d78f1b217a29bc89f8cd3199e3f548188d8d1d5a3aac64d909316563e7c14e8e891faa0a7442a8095217a29bc89f8ccf206229b480385fb15ce2fd42ae8e8f180634cc35a8c5b1b593a2675f8e8916ca2dac5b88b8918d62b946f48299142a32bc5508a6f1faa334c7e583a9190e322c2c18ce118ee3cb484983eb08ca37bc74e913918323faa550cdd517ea2a845f28bbb1cf52a8665a8fa49bd342f46678fd5206237a45fa8e9c9d6f3aec4f382271d6e3a9c5b58b471d123fac89c8bbb1816396c5738bc71b5204a46fb86b518b636b2614cf27195225f48984d69999e3f548188d8d15222cac7cf8e911ad23aea74eca6f17763fb285eca6f227e333c7ea90311b1a2a448498b2b1f3e12e45fb862d0fa6250c6058ebf1d762b9c87781010bf63a4414e90bd0a9e13bc0998bf51a66300c6df8bff1c9d29be6678fd520623634548909316563e7c25c8d1d14de3bd474e8ebb10aa30a43168ebf0bf62a82614cfd5199e40c425c8d1d152229bc42a8ef51b1a30a42fd8aa18aba0b5c7474c29999e424c7cf902918523afa74eccd3199e3f548188a9114de3bd425c8d1d1b1a3f2c1d48c871916160c6708c771e5a424c7cf89e71286089c7538eb716d62d4c5a38e891fd644e46058ebf1cb62efc5738b851b5232845e7887d209225ac5cc8bb91eaa1adc6648e9d0fb62a847c08e151d321f1c0a98a9314193f565488cd31936333c6748fd5199e32c46594fd599523f546c68cd3193633a465e8a05177634327eacfd51ded28166698fcb0752321c645858319c231dc796909305be1b0c89c8feb1cb624247538da8997b334c64d8ce91b1a2a447e583a9190e322c2c18ce1199e3cb48498b2b1f3e3aec65e8fd5196232a45028eaf183e32ec88d8d99192e0bba60fccd3199e3f546588ca9227e12e460f8cd3199e3f546588ca9227e29ac67c90f304de394260fcc0b178e2eec6fb86b518b6307a65eca9119a6326c6748ef71f962cac5488d8d1f3e3aec65e8cd3196632a45028cbb1776334c6598d0d19513abe6698ccf1faa32c46548a0510aa36347578eb115223cb47e583a9190e322c2c18ce118ee3cec72b8c9b21262cac7cf913917e22eec7f58e5b059e366441f819f02663b3453e8cd51d7e2fe46c68eb11f96287465d4bf997f23fb45e58c6b1b5226dc5a58fd699770ea46438bf508e61b0c3eb8ca1197636a46cb90b3169620345bc8d99107e40b2686ccd31fda2d0265eccbd16562a446c68f9f1d76424c6868a8b21260bbc64b8b8095172cac5488d8d1f3e3aec6698cb319523f2c1d48c871916160c6708f2d1b32281488d4b8197022a2a65eccd3196632a489f8b2b152236347cf8ebb1e5a3f2c1d48c871916160c6708c771e76395c89c8bf1177632f45dd8cd31e5a44e472d8cb3195244fc6c68ccf212612e42398a6108e62eec89f912294c333e46058a61162e37dc35a8c5b1acd32f66508cbd22462fd416f8feb1b323df47fc4cbd9776334c79691391cb632cc6548d8d1d62333c84984b919f2302c5308b17143a2fe2686c8551452278411f8439204634347b34a1d99a63cb489c8e5b1f960ea46438c8b0b06338463b909317ea0b7c3618feb1b522d2c67d4bf9a27e37dc35a8c5b04de3942548cfcb0752321c645858319c231dc4f88a909def12e46678d1d1b1a424c7cf8a6f02660bbc3d78ef51d823c6c7908f231dee298475f81010aba0b5c7478bf90972334c667909314c2302c64d8d8d1f3e3afc2ae8101143a33a46598ca914523cb47e583a9190e322c2c18ce118ee3cec72b8b2b197a36347cf8ebf05ae15740808b8516f6))) (q (q (ReplayFast.packedGroup 6 0x320c8204ac392ca2ff46058bc719a640a41d28eeb121628b48498a5b19363764898817b158633a287dcfd5220a3992605ceeb121628b48498cd31936333c25c8c0b21f61a1c3278fa4a1f7347487d90411f960ea472d8ccf19f23bac4858a2d2126296c7ea8a6d1f960ea46438f1f1942360c2398cd320d6333c67c887108e63c644448e18a0d72d045e48bbb1bed29b667188590d96319c5dd8a6d000e3994675902aa1f733a42d6897d1a8529b66698a6d19053c7e8498eeb121628b452d871112ca25f46334a6d97922d027d2ceeb121628b48498a5b12fa372a775d09314b6334c64d8ccf09723bac6748fa514da3c7c5fe89650c9e347487d8cf9181641ac82084b9199e193c68e89652126296c72d8b17153d3c7e78f84b919a6333c7568f9f1d7e3c9468e8c9b1dd633a45c08a6ca0d7102c8354b81a20a2e0278fcfa52126296c5168f9f19a63ab475f83a51b96022478f84b9199e302c7928d1d19363bac6748a6d19aa3a0a756ca6d0972334c6678f251a3a2edc64d8eeb19d23e947568eab1d6228b48498a5b165629ac67c8eb916e22e2c53a8b8918d625f46e5860501123c7c54f871115223b3c5768a1d094232bc2be8dcc9d9f333c5358cf921263b3c1eb4eb999a6333c5358cf909723c9468e8c9b1dd633a45368fa52126296c7e583a91e5a3ae45fb840b1a1637240d291392012396c8158b171c35342e8498a5b1f4a3ae468586050816334c6678a6b19f229b425c8f251a3a2edc64d8eeb19d23ac4635897d17923aec5fb8bb71f960ea48498711201240ac4da8c2b191222246be8aff19b53aee75d8ecf19a6326c7758ce90972333c7928d1d01122a4478f8ead1d56424c52d8b2b196a1644657857d1b993aee25c8cd3199e3c9468e8c9b18d62f248498a5b1f4a3ae42058bf714d633e45368bb71dd633a47e583a92012386c7694a9f976e3f2c1d49009153e37dc75d80069c372edc4da8c2b191222246be8aff1c35342e7d28a2d2126296c4be8dca9e4b3e948498a5b1fca334c64d8eeb19d229b455d8fa5145a424c52d8fcb0752333c25c8f2519a6326c7758ce914da28b466784b91a162fdc849840b01123c8c6698c9b1dd633a47d28fcb0752388c5fa8b0d1bc236a411680bd1b2d342e6058d0b16ca2fdc8498a5b1f960ea46698c9b21ae1a946f08fd31f222adc5e68da918d60a546e44f259e4a302c6858b6516de2d8c86b86a51bc23f4c55b8da919da26dc6358f27979a3142792cb831d713f4e6698aeb1681388e6698c9b1dd633a453690d7185622247094a6d9faa3992641cfcb0752321c5fe8965190637da7d2ccd319363bac6748fd51f960ea46438ccf09723e9453685b31a3a2f1c7118bfd12ca2eec87d8b0b194211cc7e98df69c4712e46698ccf1f4a16cc68e8a7b14da326c7758ce9145a424c52d8e230e22319c0448f1f1e4a33547414e239f4a12e46698ccf0b66347464d8eeb19d23f545c091051cc943ee5dd8bc71f960ea46438cd31e5a44146fb8473194244e2741d0930e2228b46858b6f178e334c7968fcb0752321c645858319c231dc54f8e831bee1b0c89c8feb1cb643ec6d44cd594da28b46858b6f19a93c967ea8e6497032a7c5368a2d1a162dbc5e38fcb0752321c6698f2d1bee11cc6509138a20b001c67589cc99ab001c6758d769f4b3e947cf8cd31d7e333c66a8c9b1dd633a47ea8a3f220a31aa75dcceb2055441625c8ccf0d0e34745e48bbb153e3f2c1d48c8719a63cb489c8e65194240ac2399104a01311cc36190089f4b12e46698ccf1f3e3afc3438d1d14e6335464d8eeb19d228b4849871112ca25f4698860501123c7c5dd8fa4943b2f245f28a1d153e39ea548ca9119a63cb47e583a9190e322c2c18ce118ee3cec72b909316563e7c4f389e513c23aec5f88b81033e0b3c3e183871e493e967568eab1d62424c5958cb51d9e3e94657857d1b993b3e7ea8a9119a63cb47e583a9190e322c2c18ce118ee3cec72b8c9b21262cac0d284e918d62fc450e8bc91cca3b3c8158a9f180626d46448e229dd73e7c77584c106ea3afa775d0930b5a28b452d8a91199e2cac7cf84b91dd618b44a18c0b1d7e3aec70583a5123e17ec2c78f271d1a0ac479089651a16275c5c28fd50b8a2f7471a4f21945a424c2d68eeb1f3e18b475f8b2b1522250c75d83a514b6382c2fd8f27123e3a3415884b9199e302c79080ef1be6292c5958a911f3e424c4a18ebb01de28b42d6862d1d7e0e9452d8e0b0c0a022478f8ec116c22d7c3258d5d0f16348a525ca4b1cf13c8651690930b5a2cac5488f9f1dd6250c75d8a5b19a618b475f8e0b0b1e0e9430280891e3e3b042fd8f27123e3a3460182b11e4212e46678c0b08e23f547968fcb0752321c645858319c231dc79d90411cb632846d48bcf1cca2c8c5da887d1436342c5b08b5f1aba276425c8ccf21263bac3168c0b1f3e3afc2d68a5b1c1611c47e583a91b523f5473280891e461c84718887d1b0636ba718cd951a3927663c590930b5a28b44ec8df3027638c432789231a15276606781c91005275e077890d1be5286e7ea8ccf09722ff43278d1d1fa6388a760cec1123e3f545488cd31e5a3f2c1d48c871916160c6708c771e76395c8498b2b1436279421e913917e2399479a82cf18da073c4eb89d9134a348c62a8d030e423e8c7f58ddf2151) (ReplayFast.packedGroup 6 0x3e1282dca8d1512397a651cf2d19fa07443f58fb694f32eac7e64ad19e5a2b4453c8fdb19462cc41d48c8720b6444c89a800b18b626d43528c43199a396c7898b0719a60d5c67e8b330b063dec5788ae7156e303c6d18da918aa2e1c5bb893f1ffe2fb282dcf2d160e334c4af8cfd20b6339c607505b9e5a328c7898b330b06334c4af905b1e5a2bc46098b0716f6328c6218ccd1e26334c4af8b310752321c7d68ab11e5e28a466b8a111e66311282dcf0118a92ac67968b071e26334c4af8a2921c62f845d68a791fb62b445748f2d15e2304c6518c43199a396c7898b0719a62cc41d48ab1155a416c829905717ee36a476e8b011c26394c0fb8dc4a0b7328c6218ccd15a22cc41d48c87151a2a2482d8aa905b13b765688ab1155a15a42408c5b1dba394c57e8c9094f33cb46518c43199a3c4c5838b330b06334c4af8b310752321c7d68aad14f23cbc79b8ca31886333459883a9190e29e479790b114f2328c6218ccd16620ea46438f2f15a23ce40058c5b1a5942c685890d69e6f444c5bd8f01162a38cc5148c551a2a3cdc7b48baf093e305454d8d4aa1633cb467e8c0f15a2328c6218ccd1cb63c4c5838cd316620ea45998583001626d462d90b119c61d6c0968da31d1631526d1cf051b3a2eac6d14a7999462cc41d48c8714f2444c5d98ca316620ea46438a7922262a345448d771d321a9253ccf2d19a62c1c86d8c131e5a2c1c5bd8f1319a6257c67e8af1192a303a53fcb7b145e3da2651cc6d1e69335e2e790539706414a789cf2d1e26310c6668e5b19ae2cc41d48c8722262c1c67e8ca315e2303c4628fdb14f629fc53c8ad115ce2ccc2c18cd306ae190c56a8aad1b3e31545bb8bb31af2344c6508f05195a0e347b080371d0235bc5898be70afa052c5ae8bd719c6365c713839717ea383a89acbb31aed367e5688ca315ce2bc45d58d131b3a3c146d14d799766343c6198d129e2731b479a50658f860e1c7404ca39ef6335c59883a9190e444c6368f349ef73cb467e8c1314c6303c5468a8917663b4c74c86a495a33cb45838ad11f1e3dec65190649ef73cb45838f8f19a6207c7bd8f131e5a2c1c669895f16620ea46438cfd15e2303c673911318da3cd27bdcc7f18253c4e7968b071f1e193c669881f19fa31fc6098af1181e35fc79a8b330b0631b462a8bb31e26094c33f8da395622b54556823b1922368c0538f7a9e272ecc56a8aad15a233247898f531a1e35e2625d02b176e26d46448df693ab27546258d9f2269386603a8f40942328447b44cdd977a04a46fb4a1194223d9284ec23b213937d656c8c509db7278411f8d209b33424c4af8d9899032bb435689bb038232046958f911db532fe82c8cbf1bea33746074a73a126257c5148b79121239cc5398f689a632ec40848df8978b2e843188129178935fe16b83570c8600dc5bb8d7f16ba38027e5c97d145a3f2c40f8d30952f2a5c5498e9a9eb71ad462d8d8f15ca131c6d64ff39fe6333a710cc870752388481b81ed19f212bc7ad8c2b11123862597cc0513ea27ec5978f33054e2c8a79cc4af1eb538866438e2107512b0e5d98d0f06de3d72710cd8f15d62f345d98abb18a235da698cd911a623622551caa3153a388267ccc870752333c7e58bf506221f5c223822d094e33145978d8f1aae2c1c67c8a6b19b240dc7228ac31f960d5c6678b2f1aae2c1c5c390fb19b239145728d87065e3ce45398b811a2e31dc5988b7d1fd52e065c08b4b219e2f94882832f15ca2e1c1ab838d1bce300c1378e4f0a9e07cc7a08db51746305a882cd911a3e310c6368f349703345c63b8b311fd53ce65c38fcb06ae2cc46ad8b6f16ee2df460b8ea304de3ce47278c6d03e6315404d8db499f3331464383a917ea333c5979059163637d467c832f1dd52b0e572832f1766341a87dcb7b0042356a775caeb179a443489b854f1b5944365758f91221933e67e58357206e29ac7228ccf165e355c65f8b071b2a303a597cb2f16963ed2732cfcb1aae2c6c66c8b069f77333c7e58357050a2cc451d8a371f762bec7e0838d18ee2cdc2028b77148a3d045b88bd11bce11146624a4597ca01d466284451b613e465e684351f213e1e57581e51f0e3cf421a8a449fab2cc44e58e3b151e025c582513f9b12160a822c4b50982288281bcccf206e355c58d904519f9363e6c78b409a3b1a2c6c78b40a11f424c4af908ea24f2dcc0ed9126a127334c8498ca91a3a44fc6678fd518b639945f68eeb19f13f56732800b1a3a2eec6bb4e659faa3992775ccd3212632a468e8bbb227e341c5728b40a0932b947274b858ef2139458950419bce294c6f14d1d8972334c6678d1d2082424c6548fd51cca333c67c8bb3170a2b941978d06970b334c5a04c1d97663b4c60e8c92a0532ecc5728d06948b20ec5e24f459e8a3d04005854f1489302e7a18876a08341046058cd3212632a48148b851f960ea46438ca120923bac5f682d919d635da605cfd517663992775cfd51cc9424e66790930972296c775890b181640a487d8cd3181640a4775890b2126296c7e583a9190e326c5e38bbb158635342d6871119d22e04650884f08e637dc7ea91051cc92e066698c9b2126302c8148a5b1dd6242c5618d4d0b5a33a43888fd517022c2a87dcd1d0c9e274a561cc0b17762f1c669902919362b0c2608ce921f6)) (q (ReplayFast.packedGroup 6 0x365267dcfad19f5357e5b78d5ea0db424c2728b75041e190c8368b5b1bf5409e56890269f572cc47d54c7f951231fa8a0cad1228143665468a8921b1442e598910a9daf2b4476b4c5f95a2317a7a4cb311e912c765468b1ca02f2a3480b4ff195a23fc2870d0e1212530f65468c3ca1d343a48494cc79662331a6b2ccd31ac934865468d20a0e741cc8495097a12e424a86ed0dd2125426684c90929c172a247054f5f95a23d7a86aca8d21a940ee598903aa193432484950dba1b6424a857d0af21253cb67969094a1772cc485d505fa0be424a783cad11e0d39b673690929fbf3f7c8494e739ce6424a6d4cda91cb532565988c949b4b2cc46d24f9d95a23e72797cf2f13a9366e6cd89d49d3f2b4474f4f1795a23c5a56bcad115ad39765688e5c9d033a048494b8f95a22e3a671cce31cb5328665089d49d2f2b4474b4ca795a2329a79dcad11e753f965448fe49a5f3cb46974c2d96de30b273fce7f21253a1674290929cfb39f48494d3f951a34fa626ca8d1899356e6668d5a9ad733346b54b1596622c526a1ca891a8535365448d4c9ac72dbc6b14b1399a62c4a556caad17e52cf65988b3c98772cc461d4f6996623da27b3cb311ecd38b65468e2c9c533cb47144f6596623d927b1cb311ec52c366668b0c9c0333347004b2f965e37aa6d8cfad1b61379e6668de69bcb2c2c6f24de39616378a6efcb0b1bbd37665448dd89baf2a246eb4dd3965e374a6e8ca8d1ba137365858dcc94432a245104dcb9512372a633ca8918cd371e5468dc69b832a346e04c4f951a313a505cb312126282c5048f671ed204348394ae396622abc7194ba79f423e52702c7db0d6a38145d38ae29e4f074458d4ca38016328c793511196622b445bd8a2914223014645858319c231dc66b911113c5335e568909319ae403a4f1cb1b1aae2bc47894f4795a22b9474f4f2984de39aa5c2ccd3006e2e1253dca891bae29ec6334df18d1635c27dfcccd170e11141c68de6a23b44748494e5b9cb62752557d08b0ede32a264dcaaf193527766d68ca8a257180c7969093145644ac5a489dd16aa2df47df8df1054e3ca47a34b4d951a424c5a689e31cda2d5451a86f71ce628ac6e8904f1c592aae51f8c6a9b872c1c64d4dcf961613a46e74fa195a227d47d050fb999a2e0c87d4c61999a2c347008bf516e231827abca89197d38768498e1d1e5d3dee7159092955f305467e4fc395123f0a80fcae521262d344f189951792393c2a78f4117ca39b272cd09312fa25947404c15a0b6303a63ccad118f12bee568905919c231dc57d4f8b8f06324252bd09314ae1aa47c54b19978e37e2666c35721252a2640f9092965f23cc8494aad8bd6424a7d6c28521253f163a1909296df108c8494b0b81ae424a598c95f2125334e32190929e5b083c8494a8d8db6424a866ccc9001635da85fccc900161adc5e38f5d04763b6261bcad11776213c61b8f55152a3a5c35b4b85880a2e12687ccc91a1d3d1e51a8a2b0db637447168e730f1639f47a390bea24f28bc8934b5196a227748664bb5976a35da4eacad113a93e3e1c6835701ae23a45c38445208129fe56889c918be29fa71cca93152a38e26b6cc5522260f4c8474ca395a22bac78b4b33993633a2665c3a9190e444a789d09312be33f45838ce7181d416e5788c1295a32b4482d8cc91e26332c5998ca31ada3e3a599cf1316662a3482d8cc915a23cb4669881f16620ea46438b0b16de35b44278f8f1f8a3282789d05b19922b445168f129997416c6648ad1199635b47c74ccb99962ccc546905b19922cc41d48c871f5a2ab44b28b2f15123cbc18e8ccd16162c646218c1518da34d472c901f1d49332e6658b2f17fa2dba665cb3315a22cc41d48c871996213c5b74b33951a416c6648d3b15a22cc41d48c8716662dbc5fe8aaf1616347c72d8b191ada213c7c78ca11ef62b4482d8cc9151a2cc41d48c871e5a2abc6b68f8f145a2c2c5b7884f19422eec72d8bfd1e1634ec669881f155a3d5c6e18bd917222a6c5558fdd1826338c5388d8a9b872a3459883a9190e3cb4557911315a22eec82d8cc9155a3d5c6b68f8f145a2c2c5b7884f194231b472c8b331a3e2c645fe8cd3103e1b6c7d68ea50f9e305418e8dc315a2416c6648d6d1f1e3edc7ed82df178e2bbc21a8c991112384a6e1cc1314e2319c25f8dc11b86281c89a4f7b95120c743c08c1519c62a6c7ee4aafa0b633245688aaf194635b47c74aaf94522dbc5fe905b19922b447968cd3103e257c67e8aaf16f23d9464a8185181e35b45788f8f182629646e54aaf9e5a334c4af8f0114522dbc5fe905b1e1a3324568881f19fa2cc41d48b330b063eb45568aaf1ada213c7c78f7b1e5a334c40f86db16620ea46438d4f21b20c746504f7b9ef62a6c69a8aab1d4a304c72c8a6314b231b46078dcb188631543388bff0d9633342ca90b91cb53dee599858319c231dc4e44a899e5a334c40f8a88a03f3cb4669895f17b2407c85d4f139ada3e3a89acc451f5930d65748dac96df416c6648ad1155a3e9a597ca5b1e5a334c40f897d1b95333e5978cce9f57333c5b78faaa08f411c6674a1f943e333a66fccdf199d3ee67dc8cce9557416c5558aaf18692a264be8a209f6f3cb467e84c106ea3eda546cad1176e35dc6158a8d1512398a851c08721453e165e38aef086a) (ReplayFast.packedGroup 6 0x372a547cd8f1792282457289ed14ce2fa46468bbb151e3c145048d1719c2442c2c18b371b123d646208bf29e0b31dc7828eff1b1e32345478c8714122b945338f0517ee31b45dd8d8f179228245728f591ea62f6c4238e4f203e153c43b8b1f21de322479e90371bf2361c42d8c0318aa323c3bc81b916253bfe5fb8f530a26211c72782d90a9e21dc0f98f5f1e8243bc77f8c89185e1f0c5f290371bee37e457f885b17ea3de46ef84551c862c126d8c10119352fde35b8c63186643bc8a2c2d922893c166468a8f132a2f245668bbb1e0a31b45fb8bc9155a2fa46468c430d6e332435a8db11b12347c7848ae51bee44dc0388f409e0b3d647a98ba7108e2a245728e4f0a9e21dc74a8f411e0a32246fb8df900e21db47b58af119c936c663182d90d6e2f246468aed17e63d045448be500ea28ec66285151b612a3e6368995155a322c8898f2f0b06442c62a8f5918c60b645f98f099c8a2abc4b2897d096a2882787c6c31bd53c46615888900163c447878cc91e1234ec3528abb1e5e2a3c4e58e3d1fba2a54191851317d6398c88a8a9d1e2e3c345cc8bb30caa3d4c76c91411bba14347098bc319a13c362578bab1e1937d656d8df49e1b26d46ce800b1e1a30ac0cd8681181243f47314e739456277c7f789f313e228d45a38603215a39cc5f88a7716aa39f43c58e2c9afb04246be4bdf82122f7a6a2caed1a8a341c81b4ad7961636f456b5129952a2a4c6db502194122ba481050bf957642fc8944c6d98da3cd2527c9b31c5144d626091349eaf193c7ab8a211706293c7004e0b8b5a28b44be8d4314b616b47054db39b6643ba6a1cd4319353e8652d89d3193545167948e4ea22f28ac80b4ddd95b63772544d0591c8a2a246464aad9b1e29045334b6f9bfe307435b8f9398c60b647c94f4f8032393a70ed0371946305c7ae4a67965e363c57289ed1766410455d8c171a0e3d74651903698a32b9455d8bab1f9a1a946288ca318ca2b6c6834ad98fca13bc6fb8df90eda33926c0cae505b236b2597cbb31aee2cbc7228d8115b2363c5768a671b1238746b04b2f965e391455d8a3f1b1e27b45388ca31fe6388663f8b1a9b03360459790591c8a259438889e509d232d46a64c4f9392313c7bd8b1e9b032cbc7228d811b1e39145f48abb179238847e58aed18a235da710cd8f17922cbc6ab8e2119fa2b64722896515762724519831d14ce31448158c0f14f6288c6908e1d1e9d36066c08ff294cf0c745198965144e25f46334e219c8a2cbc82c8c7719c2160c6458c871aae33f44b28be91576363c7e58aed151236044be8c8d1fe63884538902b191e3f34607814b04be2cdc01b8e8094cb29046c74e6594e2328c7324b2f97662cbc7228a6514ce326c7e08afb0b0628ec51c8d7717d22aec6c78b6f155a3fca597ce45191a28e451b8b2f176e29945338c9b17d22aec57d85831aee2dbc6c74ad99c8a2b6451c8a37222e451456c8fa11c8a31dc6708583191628ec51c8fb7155a3fca88bcc8d1f6e2cbe5978ff295b34514722896520b2363c56c8fc31c892b6656c911715762edc5e489cd18a231e4576913ea22f3fcc63f8c9b197e274c6ca85b305ae288c6b5911695b325f44b28abb1b023fcc5db8bc9139a002c4da8c51171e322456c9065180637e26c0d05912fa259463f8c9b05ae41945c7805d1b02397a8a2ce45228a3f0c7225145947e451464c9059151232344e6800b1a762edc51689651576363c4f6897d1a9e319c3c08fd5194640dc5e48b9b139a002c66486a5176e2aec4ca87cf1eb2312c76c86c31e99353e5138a709513259425a8a0714b2326c2ae8a88940f28b47058dd7226b0dd464d4c999fb63fca50fc4b5143e375a7edd05912ca31fc4be8c9b197e274c6ca85b305ae288c1bc90651ad639b47a75145947228ec51b8fb71fe64514670858319162cbc5568c8ca28b31dc5d34aad990e3884647801b017a052c5564b2f896a2cba7dbcfb71b1e45145db8be915762dba7dbc58319c231dc5d35145976e35da597c609143e2cba5b7ca7115da3f2a6a6ca5b145a35346eb8c9b16de4512538cbc918a1362e4628b0c9a5f2d245be83d91a5d3d165728f44a09f3d6c3618473179228246988eeb206d278e6708c769413131c6c74deb99921ad46fb8bc91b1d2fce2638ae91b593cf64fd8d5721163a425e2c00703ca2f242638ae5178a3cf284ac1291742363a6fdcd8909d230b257ccbd115f1365e3f88d8ea0830cbc6c74b0b804e363a539cbbf17322eec5e38ed8971f01746c08b8e93cf366480789e7168e29ca822cff31e26008482d5023849a3d4a7d6c1d10fd6326a849cd1f1b0e444c6c48d9118aa01d42028fbf1989449e68b8f01166d36d60f68db49c3b160c63c49d59c3a2752598cb31224d2d465a890929f1f3e3c8494a7f966229fa522cfad148928465988a10951b2a3481150e39662438a832d06521253b6e5468edaa22f445c84950a3a146424a856ca8d21592a2654490449aff35fc8494ccd999a2c2c82049d39512274a65fca89197d3c065988f009cb7365c72d4c6f9f5a31ba738cad11ce12c7e5688b1ea01f2b448074ce79662339a748cb311d213fae5688feaa0af415c8494cd999b2424a898ca8922612e365c69092951f2b445474e2b9c56424a719cb311c653ba65688ee899a7334c6fd4d95999a)))) (q (q (q (ReplayFast.packedGroup 6 0x37e46fb8c030eda2fd46478ddf16422ab468b84fb070a2c4a6efc14b1ebe377c7ef83eb1f1633127e5ce4512ca296c3888fcb1462319c6eb8a510ede32346a38cc511d23732850c54f21422b626c0cc631b012c865908bf514ae408463b8f3b1cae39c44f98bf115121f0c6f14b2196422eec5448d8f1f863fb47224a5796422eec52b8c7715123e746528be917fa25947228d8f159a2f245fb8fa7108e393c2a78877226e32246b18df694af32d45444f2d9e76395c73889f31e5a2fc26b1cbf5204231dc79d8e571ce227cc5f88b2115121b0c0948c8d1fd63cb6851900f01de3cb2810ca89204239146b189ed14ae2dac84b4d6398da2a248108e451ac641644b289e509d21c446a68b2117762ab46c789951b9e44d46468f911a8e2c6c0e891131fbe33126e7cc6d17922a246b1905912ca279427487111a9a296c5568a211bae0c545288a311936373c889905717ea38aa80fcdeb1ea938ae6628df71c0e1ad2810cb21151242645dd90211c56363c8208c7717d22fdc7d38f551d46211c3e7901f1392445c58f4bf78d6e332435a8e9f1e8e2f247a0913717ee01c46fb4e2b959a363a810cd8f1642410454490991776279463b8bc91b0240846318f551d461f3c16f8e2b1392323469f8b1e96432a2459084e9213227947f9838d18ee2e9c82c8ea31772313c63b8a89164242647518d8f065e38ac58f90431456405a627cb2f1c8a313c38887cf1a9a32fc54d86871a4e3d5c1208eeaa08727248218f029d473cec5918ea313de329a590cff315120e3463b8f9d20b22c845328e4518ee3e745448ff31e76395c73889f317e21f0c6528d8f065e3b6c4e48dad05b2318c5938feb1b160f645be910d199a2e0c58d4d8b9ce20e3479d8e571b1608fc5158edb13c2276c6e04d8b9e063fac6d683d905b23b8c7af4b21991a18245908c9b05ae362a4f9c9f313f2403a771c7c31bc737942168de293b7276c5f84f039e062722666c38d199a26bc6f24a659f862a265328a889b9728b45bd80f91eca06146e54a8fa2162cda7c5c6c319192ec63408d31176219c45cf8f8a951331b45f48c4314ce363c5cd8a8915ca0cbc5478ff3071a3b8c5d682411eb21adc1aa8c631866340416c8ea11b1e2a241978ee31eb2318c16c900c9d433cbc6c48d1f14522dec7508bd1182e324474082d915ca11247278c8d1f0e3ca2740d0e301460614740857d20322c12750cb9b17d244dc6628bcd1d423efc3388c91a1fa300c6488b9d152e3982771cd8f15120cbc7718c6305b240346368ee318c60b6461986b714ce2a3c7f98eeb1b1e2a241978ae518863cbc6c485831a3e3154202910b1f7e32346628e4f156e3ca2771cc6d14ce2a3c6218ee318da2a3c7f98d2b191a18245338eeb071a363c544832f15ca2fa462190fb1a5632345478af12126442c7898b371aae31dc5d3509398da363c5e68a67151e3fcc7758a89065e2b945f48c432226361c8498c551e8610147c48fbf0c02331287dd03704de393c2a790fb1b0e424c62a8f41080a2dc46f34ee39b12160c68f8ce118aa31dc7809045174e355a87dd10b21f62cdc58d8c77174d34ae6c78a89065e44346368a67151e3fcc7758d8f15120cbc5728b9b206e34ac16c854f10ee316c64485691dc631b454490371a56316c2b4854f14ce2a3c7f98eeb1b1e0cbc5728be91886424c7dd8d57163641147098f0119163b7a771cf4117462e945e88f530b623eec7718d5716362a6c71e8ff3208a413c63b8a7e9c7b444c6c38cc518aa2ad62028fbe9dbf160c62a4eeb98da2dec5bb8d8718a92a3e6c78a89065e2b945cd8be917922a3c5dd8f5b20d237dc3618eeb206e09bc6988e4f05b2153c6318c251dbe3d347d38f551db2144c5c88ab51c792a266368d8f14ce2fa46218e45151228ec7228f091dfe33e4645858319c231dc5228e4515123c2477f8cf91916160c6708c7713da363c7c88ba7163529167f98ce719362e9c82c4a3b9b12160c68f8ce11dfe31dc51d8ce118ee339c64d8ba720b128ee7f98bc9132a2e9c82c8b1b19363e1c64a8c6316e63d6462a4f91932a2eec5e48aed15e23e147c88ad919923d6267cce451b1e2bb45448965190e33e46438e451e123bfc544897d145a25946c78b7b19ce03e47b28c9b1442028c82c8781147628dc5828a45150e331472c8bd10a1a2bb411683971c2215a436b820921ee308c5498aa31e0d3966647814b017a396267ccff317922eec4ca8cf91a8e2f946628db5029606046f14a87970e11146ad4f0998da2a247228a672226345c6438c771e763c2482c8a87198a33646368a67222639145448c871a2e31dc79d8f09150e33146c78aed17922eec4ca8cf917ca36d44b2814b0302378a66ccff319b211146ca8c9a9b6b323c3eb8deb1bee3d4c27781ab06de211c7c8903710b636d267cc99517762f246438e7b1e8233e435b84ef191e3d4c6fc814b17b6300c72c4a879b1e143403a8a871b1e2f4482c897d12ca3f6c63f8c9b197e274c16b8d950b660de451190651ad60f6400d8e6d171e3a946478865172a387a543cff3177626546a34f0994ce345c63b8f9c9513299c6468a891e12345c5438c771f29413e68b8eff1c8a33842c18c8b224e384c7f98bc9209e2ec46be4e13a1f62fd42228e130a1a331277fca2912ca25f47824c958fd63252782c1d114b2) (ReplayFast.packedGroup 6 0x338463b8b0b21c631b45908b7d1c8a36b452d8d9b1b12160c5858c431a3e363c5cd8a59144e2f245dd8fa116fa39146d68a5b1b12160c6708c77174d3e8682c8b1b1f5a2efc7808c551eb21adc54b8ab31d2d438e7f9864f01f2438c5bd8fa11e263c045f086b706aa30cc6ab8c5515f234047d582411c013e865be8e450c9e31fc7ac8a11174e279c82c8fa11b1136b66368c43164236b45be8e45164231342c18d871b22382c7f98d1d1fc936b66cd8d890b06347c6708c771b5a31b47058ff319c22eec5858c7716fa39147d68f0118aa3d645e88c8d1c6640743188feaa03b382c7f98b0b17763d6466486b51f0640726d6cba720b1407680e8bc91bed2f462398dea9c172df4722864f1b9531366708c77189a31b46c78b7d1c8a310c59089951fca347c6c88b7d1c8a28b45d390591c16323480f896b0caa37447514c4d9fe6365c5d390589ba327240bd89e11ba231345e84d9796fa391432789d31b2e326a80fcb0b177611cc80f4e1d99d6318c70e8bb31cdd38766368b7d1c8a310c7f28d1e958733ac6318ac29b2f2df463f8e4496fb2c845be8d9b1b12365c2c18ce118ee38746d682d918c63d644f38a109b5b2df46c78b211b36365c5728dac96fb2df470ecabb1b1e2b94566832f1766341c70e4b7d98da363c6218b2116fa2cec6288ff319ce444464690db193641642248d8f065e2e9c63b912722263d6259dcd1f1a2e364463b8d972226284682a8ea2a22331447f98ce716f628a45be8d8f222228445728b211b22365c6d682d918c62cec7da4a118b06338463b8ba6a223355c82c9045193644445089057198a335c63b832f22892df66c78ae5065e2df463182d91b592df66368d8f065e31447f98b7d17b22b945908f591e86211c28989e71c9e322c6c882d90a9e309457c8cc5170e0a9c6678d5b1aae411468b8d8718ee31545c28b1f215e180c4e486551c753d0e6c7832f1eb22b945908f5317463d0c6368d8f065e31647ac8ad118a23fcc6218b211aca31dc7ce8d1f1b0e364462a8655170a2724856900e9e873d0c4f38c8b1b2223ec6628dad1fbe3d7a7a1cae51e8621dc6d64f5f9ebe0b624f3cc6d1886160c68f8ce118aa366463b908f1627242458f4d659a2e2dec7ac8b37224e26941a483851aca2c4c5ad877f1c513e767ce905919ce279c64d4dc78a7e371a628cd8f18da31445de8a0918862c845668bc915ca2f146759069191a2e845728a090d6a316c6d64ba1974242543188ca11b22366c89b8cc50b0642846708fcd1a3e3cf47c38c77201d41a66288f5b20d131466368a0918862c846288d911b1e29047a28f0f1a3d31466288c8d08e63fb46c74c51941231446c78ae521de35c46c7826f206e2b945048db31b1e2b945e48bfb14123d0c47d8e950a9e36b26d9c8771b5935c672782d918c635c2877cc6d21de363c5208a0918862c846c88f0f1a3d3a5674a8db298a32b346c750ef9b1e3d165db8abb14122b345cd8bc915ca3d14683903721de2b3462850efa1423b6487788931e99317662e8df69f0f089c8574a8f951e345a889cae518c60b648a34d719fda2eec5e48ae51eb23d54850816b1e813fb65dd8fec9e1f31b45dd8d8f17922b944f68b211b222fdc2c18f5918aa42848859137191a1b0c7ad8df69fcb2b446c78b2114b644c46468fe51fe62f245dd8f0f1ae2444c6318deb08e632847c38b0ea22731b482c9131191a2c847ac897d22262eec7aa847320aa37dc2778f4d14e63c9c5f251139942364466285832226315464d87eb1e0139ee5e48aed0be611cc73d4b0f998a444c58d4d7197762f245908a37147a2e9c63b8ce10b0636442398df71bd613bc6388d711abe2c3c6b04f0f9776363c5689131191a2c847878d471eb225f47aa8be503a21fac64d905915f628dc51e8c710b06357c6c886551ac12f966368a5b16423c048938dd918aa31dc0bd8583139219546c8513194b616b43b791311492375a787cf0f191a1dbc4be91309fcb03e47f2511383a2415a568cc6d1b1e28b47228ae5228e153c568832f18862c847ac8a291456444c68f8d871a2e364462a8c7716762be47518cc5139219547aa8ba317763d047f98be5170a0a9c5c38c6f163d2f463018b1e95a32b9463182d9228d3ec66218c6c93e327dc645858293ef27dc6708c7693ef27dc4f8900e93e727cc6708c769b0b36145688fb09e273c4c6e58a5920b538066488cc5170e3802888d1111e5d3a466368c431a3e3a4458a8b1e9c332f4470c4b219b1e2c84670858319162a245f48ff314ce0fac11f871103ba32347228b0520822b948a382d90a9e07cc6758e93185e435c68b8b7b1f1e33146058ab7228a2a6481b80210bb221c458d8d93012e2ab2533ca4114ce2fa47f9838d165e2b948208b2119c2160c6458a891a2e2dec7c78cc517a227f41c686090892378c5298b0c93fb32348a28c0b030e008464d9059147227d44fe89ff147a30b46fd8d1517e234447e28daa9a232f945828f411a212ab66388d60965f2c845448b2f1c8a2ab468b514595ca45147ac912698172b945e88075181640328a2c6b718c630cc55b9144955b296c51880f91bad2fa65908ce10b06322c5448be9155a2eec4ca8d171f9626545dd8a891b023e9c5ed8ae517922b345908ce10b06322c6438f59166e42847a08be5108e393c16c88771912)) (q (ReplayFast.packedGroup 6 0x1c86b8b9900161a946648dff20aa3c5c6998bc90aaa3d3476c4b2399422c8c76d8bf09d473c5c0054ee9990e322c2c18ee91d4530de5cc8bb70caa3d5461b8a9d217d39ae5cc836f097639ac7d34b95801629c46648dff1e2d2f2e5e58da89647363c5a890991ef636a45ca8b2299bb33745db8abb19923e9c6ff836f1eba29c478b4cdd8016435a735c6b718663a6c5778e6a94e32bb45384b9597962e5466e8ed909dd4336866884f199237fc6f890d6a19b002c86b4d91990e322c2c18ff11dd3338463b4df180161a946f88f16978f2f2c66e4d339bee34cc5e38bc918ca14bc78b4ff1990e363c645858318f23ba47f849f1990e27c26c2cd85190f321c6c7d04107512c8634385b319352b663528bb714f240ac56c4e459b322c4c85d49e78872279a820cc6d208239145908d8f1b22160c6708c77219a310c68f8ba71aae41646a28f12a0b331b45908d8f1b22160c8668c431a3e41047228ce118ee2e9c82c8fad1e0231545d68d57191a2df456b83551992318c6808ed11e2609046f58f8505be1f5c7348f7f0ce22f7a56bcc6d1642363c6c88583219a310c68f90411c8a338463b8ba720b23eb47808f5918a9279e1e98b1ea08331b45908d8f1b22160c6708c77219a310c68f8b7d2082403416c8c631eb2315484789e718be410c7514b0b8a1e2c7a6c7cd8f16162b5c5be8e7b191a2924722900d0a9e2ba47f990551eb243345cc910d0be6302c7a08ba3174a3d547a986550b623a6c4f48ccf1aae2c6c68b8c77142227247398b1f0a1e435268bcd17208a449a667cccf198939ee5858c8d16fa2eec73d8d8e94932c2c56b8f59219a3fcc5248c6d16162b5c7ac90cd1fe6304478990591b0e31544e9864f14b235fc64d49d38c9e274c63f8c9a9493355c5d38c771a2e03e48934d7f8b6635fa56bcb0b0d6e318c16c8ad71c8a292458a90cd18e235846e58f8313f627d463182d915ae39145858c8d219a25ac5d38f3315f631dc5918d870b1a423c85d8b3701f22eb45e88ff29b97372c80f8d169b9731dc5d34a49a0b229246e58ff30c9e274c63f8c9a9b972c2c6468bbb17a13c4e7f9864f1e25407e63182d915ae391451683551a0230cc35b8b7d191a2c2c8668b99203e3fcc3278b7b01f2372c7b29127144e2f841208bad1b1e17cc6488c60962b30cc0088b7d0caa3fea646d0cd16fa2c846468b151d22322c6c88f3d1a2e31dc5d3905913ee2a6c62c86550d6e318c61982d900222b5c6db8e45012e28b45248b050c3244d24fbcc6d219a3cf468b8c771b0e27dc4f98b211d22364458a8c8d13923cec51590cd1e7a345c63b8ba720b22c847488d91162a32345be8f590d6e318c16c8ad71c8a19f450391349e77315479d8a111456433479e8d1718ee2e9c82c8b211d22364458a8c8d0d6e318c16c8ad71c8a19f452491349e773cec72b88a520da2fc458e8b4d163d41b651590ad134a41b458f4a4996fa281e52c8b1b2292363a89ad135140e29246ec4f3d96423a446c88b15191a2df45148f3d2216422c63b8b371eb21adc1aa8c631866340416c8011155e2b5c7198e451e662cf47198bad048227d46388b2312d62d0c51b8a390cfa127c6e94b439686358259ed059167a2c8c622896b2252358433e849f1ece06140808d42a2532eb41208b43968644a422190fd1d2d422e6468f3d16423a446c88b7d2116318c16c8aaf15ae39145d39059167a2c7a845cb211d22364458a8c8d142238cc5d3908b1aad2b5e7f48b7c955f3fa45574e9198da2c5464690cd16fa310c2c18d1f19c23cf48858c7718aa3d6463182d91d223fcc56b8d5720b2422c58f8b3d1c8a2fcc6c74b3d94522cf41138b651ece43246d84ad78b06338463b8ba69d2331b42c18ce118ee32348668c431a3e11247484b1598da32348668c4316422c2c6a28d911fe6160c68f8b1519c23cf463b8b1e98b32df454d86551eaa31645d188bd15ae07044e550cd976643347308d4517662aec5be8f531b1e0dbc5768a711eb93a6654b8ab31d3135164ca8d8e9cc339845208d8e9cc3363c7f98bb3157639846fa8d76998b33147e04e6196fa363c5768bb315762e645908e611b1e2ecc5be8d451c8a31fc81b86a522922c6c6498fc0a06f363c5d98b7d1eba3b4c1b790371ea6452435b4e619b22160c6708c771cc22df46c78aed13da2ecc55d800b1992316c7a98ba7108e39947278e449cc33d74769836f206e3d4c5e686b718662acc54b8e609927324c6648e0720aa333c6624c938016435a6a2cd4516fb2c845be8e45192636446cd858314b6338463b8d9718da36b45908c931b22160c6708bb3173231dc6508c871b362aec70e8a411b1d38764f68d8f1792265484e8e1d18aa01a40038df71bf22fd43b68ce5191e40ac00586a519923b647aa8b5308963fc45ba8a4e9b2f3fcc6cb8ba720b1324e6498a411b1d324e6d68ac3000e01a46498ff3176e347484e8b99157627b46c78bc91bee37e431886630aaa339481586a5136a2e5c76c4c939b5a2df47228bb31616324c63b8ce10b06362452d8d9720b228dc51e8d5f21ca33240058d76a1cb2ecc7aa865518e23582649cb0b1b5a2ecc55d8b7d1c8a324c6d68bb31992002c6bb4c93992643946c7836f174e3d746518e209b5b31b45be8e45145a310c5908dad144e296c6c78d9b1e5e36245cd85831a3e) (ReplayFast.packedGroup 6 0x31066708c7718822ff484d8ca914b230f47748bb90f9e25f47978a9b14523c147dc8c9516e63ebc62a4c419916160c6708c771e5e3f047d88d1f16ca423c52c8c5519523d646208c3496f3322c2c18ce118ee2de47748bb90f9e2c9c6648c33196e1f6c0088e3896f328c45bc8b131b4a37947b44b13907e2c4a71cce391f7a397285dcc3d2175417e0e88c14a087410c4ca8b40a087322c7e08fb11a3e410c63b905f1f861adc5218e9ea0872f546458fc11f62347c8218bbb187a3ba43e78b2719921f6c35a8ed720e22cca821d0431916160c8478c5518022eec1208f5906aa33243ed86b5187628a45ec8d9915c6331c58f8be1215e406c6d48b9f16661b0c6fb4c3b9dd21f3c5e38da9215e2c7c42a8c3b207641c47d68ce8a087410c6544fc3945244c47e1505f97763d545a086551f85410e6458fc11f62347c8218ee921772e9c5148b791b3242ec6d28b1f20be428c37f8ebf0b3541c616f907095572c245555109987a4424774505b99fa28a46458583211e2c6462a8c0f0482416c69a81d121763ba25b2cf2f187a3ba43e78b27186600447fd4a5994522c647dc81d114b23da481d8b65163e282c7424c3d9b322c4a510cc8b1f823ec468f8583182628845838ce118ee30f484d8ca913ce28ba61ecc8b0b0628846708b071f8230f4645858319c231dc5838fc11f62347c6098f2f18da3d6463182d918be28bc8068ca8945f28bc58c8fb914d6074466f903b13be2c7a66fccdf1fe629647b48f67021a41ca58cc1010fd63d9a609cc8b0b0631e46b04a219fde322c7e08fb11a3e160c5108c13109e328458c8ce118ed304e7f78c8b1f62347c2c18c1319c231dc4e48c6d16322a34650817b1172448c5e48bbb1eb2332488986b516122802891ca3f2245304e645858319c230f2510ca3f19163f047d88d1f0b06338463b89c918da2efc5fe884f132a074c6508c6b161225f47d6831d1441448e67e8bbb18d62ae458484732246304c5318c0f021241346b34c3d99163ec468f8c77139231b47ac8c6305b2317c61e8ce3223a278452d817b21b9447665485d91ca12a364f08a29151a2c7c88e83d31b8e36127e1cca11f8632a45728bc9159a2eec65a8bf71eb23d4c54790a1108e2ccc89b8e4f0d86317258cc9c9047e3b6c4f08a8d1b0a447458f513197922eec66491130d6a32a46fb913108e62cca5dfcf2f17762e647ac86b706aa332468086b5177e3a7c3c18bb116312efe5e48aed1a623a645df8c6498db322c7d88d1f0b06272462a8c6d16622c7a58ccb1918c92b0e6508d811585321e6548ca114b61c445188a7b1bae37960e88fb89f833f046f24f11990e3c42636cc6d190e35b27f9cc6d19be3fcc0e88cca96532ca46364da99b1e36a2797cc871e5d322e6438c8a9f83321c7e04ce39b1e338a650cc87194136166c289f117e1315662a8c6c9ef73dec80b8b1e9bcb37946e18de5147e43326e1cb071b8629045a04dc3990e2ecc5cc8b071b862ff455d8c6718d6290c650896519522b946839047179a328c74c8f5d0d6e153c7a78f52a19b321c645858317fa43348138b23194237fc5b78bb7157627545ca8c6b1eba2c245748c1696df3cbc5b78c8717322edc55d8c8b0b062f2456c8e9915d631944f1902a96df31ac5848ce116de31dc78b800b176a3ba44868f2ca04f43345fe902713aa31ac5848b6f1e2e002c86b4dff990e2edc6ff8bb715762e546bb4dff9e5e37fc6c78bb7213a2e6455d8acd17922b6474c8ed915d63d1c5a98c65161232a46258ce918262fd43618cfb1b5137fe6358b091aee2dbc78b800a93ab2e645db8abb17922bb474c8ad8a19b321c5fe90cd1646259465050cd990e2ff481390cd12ca3282796c9d51e592b6635b8dff15b140ae6438bb7157640ac60e800b0d4a26d478b8cc9191229c45938d331e5e3ba45fa90991e592c8e5db8abb164630dc5ca902a9bcb37948208cdd119a39ac86b4cdda082290466e90d69bcb2c1c6f28a41168137966f28bb31b862aec6358df521ad379651f8c871fde322c2c18bb318f22e646e18abb18d6319c6f28c871942370c6358bb3213a2c1c55d800b0d4a332462d8f0b1f1a3d4c7aa8b9120922a6c2d89114a0933cbc4238fc3209232a25c8cd8f13e236146438ca1157635845c88e251b522d445f887c31b9a08fc18e8f2f15da27726f2ced31eba411c5e68aeb1d321adc1b78f529b9b37343a88de498cf370c6358bb317322aec6338c871486370c6358c8b0b062ecc63c8ce118ee2c1c5f18abb0016328c664904720aa3d5450890290caa32a46b08a331ba236447974c679da63d748238bcd15d63a6435b836f1ea539ae5208ea299bb002c6648dff1e2d41066439041176e337473588cd132a3a8c6bb4e6b95362edc55d8b95205639ac7ae4cdd990e2e648668ca119ba26540e98c6b1612321c4f88d851b1e3fbc645858318f2358418e8a33176e2aec4be8c671446289c4e68d210d4a2fc474c8b51179541067979041109e26540e98f4d194141067f78bb7204e2c8c86b8c8713e236146508f2f00161a944da8cc9191237fc5938ee913aa2fc478b9041179234cc6fc8bf50eda378c2488e5a9e9b31ac561cfc316112c8e8138bb70caa3d54664800b21ad409e64389f11b0a2edc84e8f2f17323fbc6458583204e31e455d8d6116462edc84e8abb1586))) (q (q (ReplayFast.packedGroup 5 0x42b45854a2d9916160c6708c77145a31ac7e08d0f18fe3152516c027145a2ecc55d8b991cde28446e886551eaa33240058ed318ca2bac5e68e989423009c5088cc90016435a58ecfc1163a43848958b1e974f322c7d88d1f174e328453c8c6b18f22c2460e8ea321ad30765d9824d183a408c7c98e6ea04722f48114c79994229e46358f2f15762ecc5cc8fc118f21adc664800b1da63d7425d8c6515de3a6c54d90d9182531e653c8c6b1f8224c45168fef1916160c63c8f2f180a2ca47e08931145a29e46358c8b0b062ecc63c8f2f157630146b08931063a2c826b0cd611536435c6758b55144e2bbc50f8e691e222ae25aacb551916160c6708c7717323f0400586a5136a3a8c78a8a971d32367478388bd09762dc487e8d3518aa3ba45bb8b491a5e0f647148b1f1bce17fc51a8e7e9653361486c8d6121ae33ac5948a2715de287c7348f1115712ca6645858319c231dc55d8bb317323f04352834b1d463a6445e8b9f1a6a2ca47748b77134a0f641a48e2916b62d1c6698b1ea1b324c418e8b219642436253ccbb315763f04645858314f231545768df521ad2bb65bb8f2f15da39bc70c8ab51b5139be5d986b70d4a39ba53ccabb176629e46fa909c974f322c7d88d1f1766160c6708c77174e3cbc7f48f2f1766009c82a8f2f0d6e3324631914900163b4c73450559eaa415432a8ff09fd331ac6878c551fd231ac63f8fc09fd32c245748fe90a3a0b6460b909e9a1f29e41208d0f001531fe3278c7f1afe326a65bcd350f9e33246198cb70fb6004471c4fc19f82322c7d88d1f144231045838c8b1f823ec468f904317762ff4427899503a632845558cfd1462296c3888dd714f6417a5ddcc8b0b06410c6708c7717763f047d88d1f2176322c2c18ce118ee33f45dd8b270d6e0d546648d010d6a2ec466486b51916160c6708c77179237dc58c8c3d1dae3ba431882df158633a258cca29211e2c6462a8d31181d2ec674f8bb1187a3b5c77487cf178e381416f8da90c622ae45c68ca0976328a48478b1918aa2ec46074b279916160c6708c77164e416c61e8ee8a17742ec77487cf164e33246198cb70fb6004471c4b07960e2de45fe909b1d8e321a5bccc8b0b06338463b8b79177e33246198cb70fb6004485d8ee917721f3c71c4bbf964e42ec7744c419442322c7e08fb11a3e160c7978a9b18822c1c6708c77177e26540e9914113761adc884905b15552efe645858319c231dc5df8c5516ca423a620ca2119163f047d88d1f0b0631046458fb11a3e160c52c8ce118ed296652c8995168129667978a59187a3ba43e78b27186600447fd4a599916160c8478bbf18a9) (ReplayFast.packedGroup 3 0x33845d6824118ee391465b8ee898273f046098b7b1916160c7a48ce118ed3d267a48b1f13ce277c8744ae995d21adc63182d9228e40347298ae11d3d28fe51f8fb0982b305467e4fb199163ec468f8ba71fde322c2c18ce118ee28b46508edb18262ecc84c8ee897672ecc5da87cf001626d46158d3b167e38e284ccfc1071a3fbc84c83d91dc6361276dcedb14563dec6c24a2d976628b4737865518d619545d980271eaa33240058d7698d731ac584851d1eaa3324631800b05b23d743b48e509cdf28b46098e6f14563fbc645858319c231dc6878c5514222c748368d849cdf31ac584851d1cde307474f506da0da)) (q (ReplayFast.packedGroup 2 0x160c6708c771e063ba45898f63211e2f8462a8bad04823d6435b83551866340463a901b21fa2e7c5ce8e971d3230245738f289e5f304c7e08ce71e5e3c0407c8449004230546548b3315d23d64645858319c2315463b908f153630f48848ee9137632045dc90231d3d3d6684d8f589e03322c2c18f0118aa) (ReplayFast.packedGroup 0 0x28fc7978c1317aa3f046738b7b196a3c0407c8021182a32a45148b991916))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040182015000004000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040182015000004000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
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
  exact peel_all [8,34,47,58,66,103,106,114,134,156,158,160,169,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b78,b79,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
