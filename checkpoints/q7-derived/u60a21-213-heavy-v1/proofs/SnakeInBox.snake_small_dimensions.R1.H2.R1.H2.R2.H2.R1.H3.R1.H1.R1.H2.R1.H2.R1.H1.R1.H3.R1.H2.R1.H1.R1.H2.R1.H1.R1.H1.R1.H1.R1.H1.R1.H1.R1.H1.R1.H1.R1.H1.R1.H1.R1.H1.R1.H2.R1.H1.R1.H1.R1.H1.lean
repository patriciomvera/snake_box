import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1084492905179650891422031331382)) (leaf 4210967)) (.fork (.fork (leaf 140202833862871) (leaf 1158785629363652716749034913876)) (leaf 4506063))) (.fork (.fork (.fork (leaf 460020114175) (leaf 119311307448473)) (leaf 4473241)) (.fork (leaf 123709890896077) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 708149458509379421723259224078)) (leaf 52822711)) (.fork (leaf 136905641205941) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4522395)) (leaf 140204444672231)) (.fork (leaf 48856629288) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 92919001391241)) (leaf 457066963705)) (.fork (.fork (leaf 623) (leaf 53975463)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 136903762043093)) (leaf 42336097181701)) (.fork (leaf 18143888236565) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 35736342749209)) (leaf 439079592649)) (.fork (leaf 53330676293663) (leaf 4243789))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 443777786579)) (leaf 72018749874179)) (.fork (leaf 56628003266567) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 54712833)) (leaf 68726792233005)) (.fork (.fork (leaf 54663675) (leaf 4260113)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4440571)) (leaf 101717107974313)) (.fork (leaf 130303739076653) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 26)) (leaf 69823350956063)) (.fork (leaf 1049843277800734667185862017064) (leaf 56711925))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 5021876)) (leaf 470758843163)) (.fork (leaf 138003407855771) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 478275953455)) (leaf 54876693)) (.fork (.fork (leaf 70927023349823) (leaf 4473257)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4342041)) (leaf 18144022437905)) (.fork (leaf 70926621089897) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 62127843434573)) (leaf 4391289)) (.fork (leaf 58022805) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 57629541)) (leaf 822053845287149898848545570828)) (.fork (leaf 80823433846787) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 123709622395033)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4309255)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4538837) (leaf 14844950634499)) (leaf 58383297)) (.fork (leaf 120406926319643) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 55531042054213)) (leaf 66526426865737)) (.fork (leaf 4440475) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 68727732084829)) (leaf 455590388467)) (.fork (leaf 4555177) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4227401)) (leaf 57645927)) (.fork (.fork (leaf 62125695672361) (leaf 4489665)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 445120127705)) (leaf 4325755)) (.fork (leaf 931005867408065628105368862776) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 70926621089889)) (leaf 120407194820635)) (.fork (leaf 1208302022488926717672722595944) (leaf 4571545))) (.fork (.fork (.fork (leaf 4374815) (leaf 119311441272983)) (leaf 55433817)) (.fork (leaf 123710025162959) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 48930482233367)) (leaf 99517413531813)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 85218258296859)) (leaf 4489627))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 767577834835439091427274276902)) (leaf 99513654485013)) (.fork (leaf 631) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 50064736314)) (leaf 693292364427837485998026178568)) (.fork (leaf 50601672770) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 86322064891931)) (leaf 125909315919971)) (.fork (leaf 4506055) (leaf 4473299))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 43891023967)) (leaf 44535388905541)) (.fork (leaf 4473239) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4588009) (leaf 30239724216359)) (leaf 70926889394241)) (.fork (leaf 99517816021045) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 53286355050)) (leaf 866625127531766708720460546126)) (.fork (leaf 52232641437767) (leaf 55990941))) (.fork (.fork (.fork (leaf 4440533) (leaf 29139004465157)) (leaf 4243739)) (.fork (leaf 792339658304644129070137081888) (leaf 846815668756404478836625522758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 119310501748873)) (leaf 24740152582149)) (.fork (.fork (leaf 67626206978075) (leaf 4358455)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 61029808201775)) (leaf 445254361817)) (.fork (leaf 136904298930329) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 466060649233)) (leaf 4522397)) (.fork (leaf 1168683104938148213610415063128) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 55040553)) (leaf 34637770743823)) (.fork (leaf 4497955) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1025081454921766890906921844766)) (leaf 29140078370853)) (.fork (.fork (leaf 4358513) (leaf 585)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4374829) (leaf 4424089)) (leaf 58384743)) (.fork (leaf 4538777) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4243717)) (leaf 136904298930377)) (.fork (leaf 4374789) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4506083) (leaf 4268551)) (leaf 4211047)) (.fork (leaf 66527500755017) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 72019286777859)) (leaf 124801482793059)) (.fork (.fork (leaf 58384665) (leaf 931005867666333557036501762104)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 454113813233)) (leaf 56628003282983)) (.fork (leaf 52212482138) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 4358523)) (leaf 4440573)) (.fork (leaf 95115071037453) (leaf 4374825))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4260209)) (leaf 69826438291503)) (.fork (leaf 48934106505241) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 16084238292916330507)) (leaf 98)) (.fork (leaf 58203051) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 457335431929)) (leaf 53332287332425)) (.fork (leaf 655) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 1257824460501553204927940493436)) (leaf 4358525)) (.fork (leaf 96214716899371) (leaf 478410187567))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 18144022454287)) (leaf 1064700371882249584611865968782)) (.fork (leaf 86322065793051) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 56695539)) (leaf 4309361)) (.fork (.fork (leaf 56548065) (leaf 51129505521691)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4227369)) (leaf 70927023743073)) (.fork (leaf 114908697059465) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 51133264076869)) (leaf 119307280490633)) (.fork (leaf 127008828317795) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4243781)) (leaf 123710025162911)) (.fork (leaf 4506001) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 123709085573325)) (leaf 52229017165851)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4506065)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58219437)) (leaf 4555235)) (.fork (leaf 96218744217647) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 35738356146207)) (leaf 4588001)) (.fork (leaf 69823216672815) (leaf 133))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 140202699514015)) (leaf 435857973953)) (.fork (leaf 4538783) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 100615985504407)) (leaf 4227353)) (.fork (.fork (leaf 4473237) (leaf 871577492225609516479219892256)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4563499) (leaf 130306155323469)) (leaf 4571547)) (.fork (leaf 68727597867061) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 53332690001999)) (leaf 639)) (.fork (leaf 1079557465668652625655670014100) (leaf 4522461))) (.fork (.fork (.fork (leaf 122) (leaf 1010224360840251973481320742936)) (leaf 54680061)) (.fork (leaf 871577492225609516479488393248) (leaf 48933972287557))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 99517816152117)) (leaf 134702322458677)) (.fork (leaf 53795217) (leaf 4243715))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 577)) (leaf 871577492225609516479488393296)) (.fork (leaf 4210975) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 140202833862863)) (leaf 53330676293649)) (.fork (leaf 641) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 55614063) (leaf 54843921)) (leaf 106115691372703)) (.fork (leaf 58384647) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 66524816023605)) (leaf 4309317)) (.fork (.fork (leaf 53565813) (leaf 62129454243913)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 54139323) (leaf 4243741)) (leaf 673482905652376172523805573128)) (.fork (leaf 53332555767837) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 51132727140421)) (leaf 911196408632676376074215096368)) (.fork (leaf 4473267) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 476933612333) (leaf 1109271653573455062323789299776)) (leaf 4440493)) (.fork (leaf 55073325) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 713101823203226734181090525200)) (leaf 4505993)) (.fork (.fork (leaf 53205321) (leaf 473711993635)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 4292973)) (leaf 4456953)) (.fork (leaf 69826572574823) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4440477)) (leaf 4530727)) (.fork (leaf 4571549) (leaf 4276487))) (.fork (.fork (.fork (leaf 4571585) (leaf 53331750412305)) (leaf 4268551)) (.fork (leaf 1059748007188411278803332268172) (leaf 30239992635415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 137997233135739)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 123709085573265) (leaf 732911281978543932467369508872)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 53598585) (leaf 43435608825863)) (leaf 111610833232003)) (.fork (leaf 1158785629363652716749034520660) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 95110776004621)) (leaf 58006419)) (.fork (leaf 44) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4571523) (leaf 53025075)) (leaf 136903762026697)) (.fork (leaf 1223161534459014884902752075886) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 70927023743041)) (leaf 1247920940039705215139034103928)) (.fork (leaf 44535388905489) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 57285435) (leaf 48933166964805)) (leaf 4424093)) (.fork (leaf 458543538941) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 76424849481731)) (leaf 4522491)) (.fork (leaf 53332690018391) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 44964896879) (leaf 99509896421429)) (leaf 57269049)) (.fork (leaf 69826572574767) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4342045)) (leaf 434515632827)) (.fork (.fork (leaf 130307497500845) (leaf 99517815234611)) (leaf 55827081))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 46574649350)) (leaf 66526426882133)) (.fork (leaf 29138736029701) (leaf 4456913)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 451026428647)) (leaf 70926620958785)) (.fork (leaf 99515801968661) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 43756789853) (leaf 125908377215173)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4243835) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 673482904471784551806394269704)) (leaf 68725718556749)) (.fork (.fork (leaf 4210971) (leaf 4456849)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 55450203) (leaf 1242968575382764907675556167798)) (leaf 61029942616163)) (.fork (leaf 4473335) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 136904835670185)) (leaf 46843117578)) (.fork (leaf 4325729) (leaf 4227345))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 643)) (leaf 41877512257)) (.fork (leaf 437603017411) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 56629748359175)) (leaf 4301323)) (.fork (.fork (leaf 47834058006599) (leaf 458677773053)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 53221707)) (leaf 52231030431771)) (.fork (leaf 437334549187) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4588003)) (leaf 1084509830362490931464203714614)) (.fork (leaf 99516339658901) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4424185) (leaf 812149115899509319876720754696)) (leaf 792339655980340863884071403552)) (.fork (leaf 458812007165) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 441898509007)) (leaf 98416693764227)) (.fork (leaf 4522423) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 56367819) (leaf 827006209981051255601953849414)) (leaf 56138415)) (.fork (leaf 583) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 43431850270727)) (leaf 4210999)) (.fork (leaf 25840603750407) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4587973) (leaf 4374849)) (leaf 56351433)) (.fork (leaf 732911281978543928618877485064) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4374817)) (leaf 69825364418591)) (.fork (.fork (leaf 123709622493337) (leaf 437468783299)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 4424189) (leaf 1218209169838954549289179250796)) (leaf 931005867666333555936184696888)) (.fork (leaf 4374813) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1109252612881106658073752371264)) (leaf 4309253)) (.fork (leaf 34636696870935) (leaf 53746059))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 58384737)) (leaf 57731273269289)) (.fork (leaf 58384761) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 136904298930391)) (leaf 66528440279095)) (.fork (.fork (leaf 105014032031895) (leaf 56924943)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4325757) (leaf 673482905652448238364382052364)) (leaf 95115071070253)) (.fork (leaf 105015642808479) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 66526963769429)) (leaf 4325661)) (.fork (leaf 35737416622125) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 40132468775) (leaf 693292363247137775041065943048)) (leaf 4506085)) (.fork (leaf 635) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1158785629216065251710269030484)) (leaf 54303183)) (.fork (.fork (leaf 4292909) (leaf 1262776220732490710621275799678)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 866625127531766708720460546078)) (leaf 103915996995637)) (.fork (leaf 118208171548823) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 124807791796355)) (leaf 4587989)) (.fork (leaf 70926889607261) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 62125695688749)) (leaf 87421577486363)) (.fork (leaf 70926889525345) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 101717107974297)) (leaf 124808194449539)) (.fork (leaf 4391295) (leaf 4342113))) (.fork (.fork (.fork (leaf 4325659) (leaf 4374841)) (leaf 4210991)) (.fork (leaf 53959077) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4522453)) (leaf 47833655336967)) (.fork (leaf 693292364427837485998026178580) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 120406926254107)) (leaf 35737416605713)) (.fork (leaf 4309265) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4292929)) (leaf 66526426767385)) (.fork (.fork (leaf 7194383321030331514884) (leaf 87421711769627)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4325753)) (leaf 48933703852103)) (.fork (leaf 123709085556881) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1049828770395719859609753681960)) (leaf 4260193)) (.fork (leaf 4243795) (leaf 4391243))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 117110136348821)) (leaf 53582199)) (.fork (leaf 4325725) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 53331750363153)) (leaf 464718308107)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 841863304062557166928214392852)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 96211495673871)) (leaf 599)) (.fork (leaf 70927023611969) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4538765)) (leaf 4276521)) (.fork (leaf 44535523123217) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 53762445)) (leaf 121510062301261)) (.fork (leaf 4243763) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 42280214599)) (leaf 54494462076)) (.fork (.fork (leaf 42334217707533) (leaf 33538661785629)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4260137) (leaf 21442020302851)) (leaf 30238650343447)) (.fork (leaf 4210951) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 139103322218709)) (leaf 140202833862815)) (.fork (leaf 139103322218653) (leaf 53401953))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4366867)) (leaf 4301323)) (.fork (leaf 35738356211759) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 762606125262424593148619816980)) (leaf 40669405231)) (.fork (leaf 4587981) (leaf 4235779))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 4563499)) (leaf 4505997)) (.fork (leaf 30238247673863) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 438945358537)) (leaf 39035280089091)) (.fork (leaf 128106594902153) (leaf 442032743119))) (.fork (.fork (.fork (leaf 42682916941) (leaf 836910939368709853920291733522)) (leaf 113811198828687)) (.fork (leaf 52232775721031) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 42951385169)) (leaf 56631493189671)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 70927023824991)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 107212249784323)) (leaf 461765157637)) (.fork (leaf 69827109511271) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4506059)) (leaf 35736342749201)) (.fork (leaf 57662313) (leaf 55777923))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 56875785)) (leaf 473980461859)) (.fork (leaf 46734143692805) (leaf 53332555800609))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 53385567)) (leaf 645)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 30239724199943)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 58384681) (leaf 4292891)) (leaf 55056939)) (.fork (leaf 128107132035209) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 911196409186092210183895384112)) (leaf 4342049)) (.fork (leaf 911196409186092210184164016208) (leaf 4456863))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 66528440164409)) (leaf 4407803)) (.fork (leaf 473846227747) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4309289)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 54499815)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4358445)) (leaf 653)) (.fork (leaf 4588027) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 139105067032699)) (leaf 443509318355)) (.fork (leaf 58384725) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 121510330736797)) (leaf 67626341195803)) (.fork (leaf 4342047) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 48934106603545)) (leaf 48934106603603)) (.fork (.fork (leaf 444985893593) (leaf 58384767)) (leaf 4456919))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 15971647750865510403)) (leaf 911196409186092209084383756336)) (.fork (leaf 16079734143533146123) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 140204444672215)) (leaf 58384685)) (.fork (leaf 4235779) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 53332555702301)) (leaf 122606218076311)) (.fork (leaf 1129071441495703231432567619656) (leaf 4292961))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4407683)) (leaf 139103053652125)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4276569)) (leaf 4522391))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 127008827564131)) (leaf 105015105904687)) (.fork (leaf 464449839883) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 990405230067978467210733617168)) (leaf 4588031)) (.fork (leaf 464852542219) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 48934106112023)) (leaf 25839664226311)) (.fork (leaf 140204713140347) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4522393)) (leaf 4407731)) (.fork (.fork (leaf 123709622509781) (leaf 55531042086981)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4588005) (leaf 53331750395921)) (leaf 4596271)) (.fork (leaf 62127843385361) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 57730333745221)) (leaf 45631544647683)) (.fork (leaf 56187573) (leaf 56498907))) (.fork (.fork (.fork (leaf 4407791) (leaf 43433863536647)) (leaf 24740957888517)) (.fork (leaf 970605443289509498214958530568) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4358503)) (leaf 58186665)) (.fork (.fork (leaf 51407077454) (leaf 136904835899561)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4243787) (leaf 1178586625400023222798062420060)) (leaf 4596271)) (.fork (leaf 110511187435657) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 802244385921482852506127581188)) (leaf 1005271996146377638875499642902)) (.fork (leaf 51132995575877) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 68726792429613)) (leaf 46440415236)) (.fork (leaf 48933703852101) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 95118293082253)) (leaf 134705812644067)) (.fork (leaf 457201197817) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4456857) (leaf 69826975031351)) (leaf 85218258313243)) (.fork (leaf 861672762837928402911926845516) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 55630449)) (leaf 629)) (.fork (leaf 1005271995260933923337441165334) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 47380054034)) (leaf 4506089)) (.fork (leaf 54532587) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 53614971)) (leaf 4522421)) (.fork (.fork (leaf 4325683) (leaf 110512261243017)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4506029) (leaf 4211019)) (leaf 114912858317001)) (.fork (leaf 4432411) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 47830836387863)) (leaf 57088803)) (.fork (leaf 4530727) (leaf 4424073))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 1247920940039705221737177874552)) (leaf 4473301)) (.fork (leaf 4424105) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 648721082183211673325238550535)) (leaf 4506061)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 138003542139035)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 461630923525)) (leaf 250)) (.fork (leaf 53331750035473) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 131403384938543)) (leaf 955748349207967563039883952259)) (.fork (leaf 66526426865689) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4555261)) (leaf 56630151028807)) (.fork (leaf 52883652708) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 95118829920301)) (leaf 5014110)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 7129)) (leaf 4538755))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 42334217674757)) (leaf 134705544077493)) (.fork (leaf 56630687948871) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 688339999733990172990103502854)) (leaf 61026049810447)) (.fork (leaf 4522451) (leaf 58384695))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 53332287234073)) (leaf 139104127393965)) (.fork (leaf 4432411) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 55974555)) (leaf 70926889607285)) (.fork (leaf 96214716899367) (leaf 460288582399))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 649)) (leaf 4489727)) (.fork (leaf 112711552868493) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 61027123585067)) (leaf 51944013910)) (.fork (leaf 4211071) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4506057)) (leaf 851768033450220264447797690392)) (.fork (leaf 56531679) (leaf 62127843434569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 29139004497941)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4374801) (leaf 62129856897071)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 123709085556937)) (leaf 85214231765019)) (.fork (leaf 4358441) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4473337)) (leaf 56171187)) (.fork (leaf 137997233119323) (leaf 70927023743087))) (.fork (.fork (.fork (leaf 53926305) (leaf 134705544192197)) (leaf 970605442699177659059233914888)) (.fork (leaf 101716973494325) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 931005867666333557035696324664)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 461496689413) (leaf 140204577906811)) (leaf 4227441))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 53332287348821)) (leaf 452368769771)) (.fork (leaf 53332287348809) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 123710025179345)) (leaf 114908697059469)) (.fork (leaf 443643552467) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4456841)) (leaf 35736342700049)) (.fork (leaf 4374791) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4211039)) (leaf 62129453998121)) (.fork (.fork (leaf 453979579121) (leaf 657)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 54696447) (leaf 822053844696854088489839919116)) (leaf 56892171)) (.fork (leaf 4407711) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 40266702889)) (leaf 35737953542169)) (.fork (leaf 53332689936415) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4571561) (leaf 106115557138605)) (leaf 732911280207620468745741565960)) (.fork (leaf 665) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 39058595863)) (leaf 53332690001951)) (.fork (leaf 55528894341157) (leaf 4522493))) (.fork (.fork (.fork (leaf 54352341) (leaf 99509359386645)) (leaf 671)) (.fork (leaf 56908557) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 970595771292620742025836265480)) (leaf 822024830477183337389646970892)) (.fork (leaf 31339638497305) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 137997098901595)) (leaf 5218911)) (.fork (leaf 72019286728707) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 140202699579599)) (leaf 4424165)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 633)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 123709622460617)) (leaf 140200686117039)) (.fork (leaf 99509359501333) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 140203773255855)) (leaf 51132458639373)) (.fork (leaf 575) (leaf 43085619283))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 46734412161093)) (leaf 139105067180253)) (.fork (leaf 935920755438411884356153589818) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 53332555735117)) (leaf 53778831)) (.fork (.fork (leaf 53330676293661) (leaf 4243805)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4489723) (leaf 16084304263614980227)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4260169) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 57072417)) (leaf 53332555767885)) (.fork (leaf 57105189) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 49796268086) (leaf 58039191)) (leaf 1119161876109595754168954421316)) (.fork (leaf 4424149) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 58384687)) (leaf 139100905971885)) (.fork (.fork (leaf 4276601) (leaf 123709085573321)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4555237)) (leaf 53942691)) (.fork (leaf 70927023825015) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 119311441764563)) (leaf 4555181)) (.fork (leaf 140204578660475) (leaf 4358465))) (.fork (.fork (.fork (leaf 4538779) (leaf 35736342732825)) (leaf 4227357)) (.fork (leaf 105015105871919) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 85214097530899)) (leaf 58384717)) (.fork (leaf 100617059377319) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4407727) (leaf 136904835915945)) (leaf 96218475782191)) (.fork (leaf 136901614297269) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4489645)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4489725) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 4465183)) (leaf 39033669476355)) (.fork (leaf 4391241) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4309323)) (leaf 35736342732817)) (.fork (.fork (leaf 120407060602907) (leaf 119311441666201)) (leaf 4555191))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4538849)) (leaf 96214716899343)) (.fork (leaf 4325697) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1148880900271092483464258715728)) (leaf 1208304440598833875861399470184)) (.fork (leaf 48051224604) (leaf 4440451))) (.fork (.fork (.fork (leaf 4407775) (leaf 65427854876743)) (leaf 31339772813337)) (.fork (leaf 4555201) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 140200686117023)) (leaf 99509627953173)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 95115071037483)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 127005338443943)) (leaf 802244386511814691661852196868)) (.fork (leaf 58399683) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 56154801)) (leaf 4260161)) (.fork (leaf 45636067449) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 66524279119897)) (leaf 1178595087991454503742496538716)) (.fork (leaf 68727329169461) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 135805324288227)) (leaf 4325759)) (.fork (.fork (leaf 4473317) (leaf 106115288703129)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4227393) (leaf 53328528744465)) (leaf 62129856913457)) (.fork (leaf 713101823203226734181224742928) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 85222151577731)) (leaf 53332690018385)) (.fork (leaf 14844279480323) (leaf 4325687))) (.fork (.fork (.fork (leaf 58384741) (leaf 1208304440598833875863278780520)) (leaf 4522465)) (.fork (leaf 101716973658265) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 30239321546759)) (leaf 55253571)) (.fork (leaf 647) (leaf 475322802985))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 139104664461493)) (leaf 136901614280857)) (.fork (leaf 101716972740661) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66524279136309)) (leaf 436126442177)) (.fork (leaf 53332690018337) (leaf 44025258081))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 125909316690019)) (leaf 673482905652448238364382052360)) (.fork (leaf 114912858284177) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 68725987057749)) (leaf 615)) (.fork (.fork (leaf 107211712913411) (leaf 66528305913909)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 87421577420827)) (leaf 62128917192777)) (.fork (leaf 4506093) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 881482221023039860632889884708)) (leaf 105015105675311)) (.fork (leaf 70926084202605) (leaf 4424141))) (.fork (.fork (.fork (leaf 4374809) (leaf 72018481422339)) (leaf 118209782210711)) (.fork (leaf 130) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 128107668971721)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 21441483431939) (leaf 47832447000599)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 51809779796) (leaf 2163392811492445440261135065858036871672676356)) (leaf 1153833264669796396540917596242)) (.fork (leaf 35738356228129) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1163730740281207899548793618518)) (leaf 4440557)) (.fork (leaf 68727060930605) (leaf 4276553))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 66528037642313)) (leaf 4522389)) (.fork (leaf 35737953558581) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4391293)) (leaf 53331750395977)) (.fork (.fork (leaf 4243837) (leaf 70926889590881)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 4292893) (leaf 625)) (leaf 861672762837928402911926845468)) (.fork (leaf 95117218521101) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 65427989127267)) (leaf 69827243532351)) (.fork (leaf 117111747322053) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4473303)) (leaf 463241732871)) (.fork (leaf 85214231748619) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 70925010280481)) (leaf 57731273482279)) (.fork (leaf 4276505) (leaf 681))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 85221748859011)) (leaf 1163737994057491022557568221270)) (.fork (leaf 4211023) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 69827243663455)) (leaf 454248047345)) (.fork (leaf 53823291506) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 464584073995)) (leaf 4260225)) (.fork (leaf 80814775779332) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 127008962797667)) (leaf 35737416605737)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 56515293)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 42817151055) (leaf 72019286745091)) (leaf 55958169)) (.fork (leaf 58384693) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 58384753)) (leaf 45501833335)) (.fork (leaf 1247920940039705221736103870584) (leaf 4588013))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 4440501)) (leaf 52232238784583)) (.fork (leaf 4276533) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4456951)) (leaf 46732801122309)) (.fork (.fork (leaf 106115691372719) (leaf 4555257)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 435992208065) (leaf 70927023808609)) (leaf 123709890928845)) (.fork (leaf 85214097530891) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 443375084243)) (leaf 114912724066449)) (.fork (leaf 136905775308983) (leaf 54483429))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 69827109511223)) (leaf 4391281)) (.fork (leaf 123709622493385) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(endC h 25 true (by decide)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4440541)) (leaf 4407703)) (.fork (.fork (leaf 4571573) (leaf 980510172086854270676569718796)) (leaf 172))) (.fork (.fork (.fork (leaf 4358521) (leaf 62126769446957)) (leaf 1109271653573455062324326301760)) (.fork (leaf 123709622509721) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 52642485)) (leaf 114912455172233)) (.fork (leaf 53008689) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 69823216607263)) (leaf 58384669)) (.fork (leaf 123710025212113) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4473305)) (leaf 139103322218701)) (.fork (leaf 827006209980988204657079271438) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4587983) (leaf 70926084202601)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4424129) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 67626072694811)) (leaf 851768033450251791294591041608)) (.fork (leaf 439213826761) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 58384705)) (leaf 54335955)) (.fork (leaf 940910596906454227163330347068) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f3261cc597179930de0ff8bcc986b0f3c5e64c3397961c0c5e64c3197960ddc5e64c2f90fa2f32616cbcd0a622f2a615cbcd03462f2a614cbcd12f62f2a613cbcd0f322f2a612cbcb08ae2f32611cbcd016a2f2a610cbcd13ca2f2a60fcbcd0d262f2a60ecbcd060e2f2a60dcbcd142a2f2a60ccbcd04f60a9260bcbcd0f120a92564cac9179930565e682951795304e22f8bcc982302fc5e64c0f93e22f32606c6a31799302e18a8bcc9813206c5e64c078db2075a602c6830a3e15d43b5825b11ae053c4358901088201ca601c7fd056130061c4850097872f0c2c182ee97eb1f6c5e68af315de2f3a5f4c36d16922d1c5e8878713e616745378bdd0d7a2fa426a4bff91e21a8429d8bfd0b4211445ff8bc317322fc4194845d05de0dec2c18283024e05945fa4bff85c20f0c1774bf58cba2fd25fecb990bca2fda5fdc2770f0a2e245c688ce97f31d740798bf497ef1f445facafd07952fc65df8a2b164a2c8c13481850dd22f125f9cbdb154a2a8c54e8bf315462a745e8829716c22d945f8863697e727cc5b18b69052e18dc37e80ac97e329ac37e824517df27745f6c59d14192fae5de88bf154e2a9402d83ef122a13544f987c907aa2fa649a841497cf29045518a9d088e187c0188be297a32f6c1b680ad0f0e1bf42ce8637141a2dac533c24514d726945358a6514ce245426a8081090129ae5de88bf01d61f24040891514d613525f2cbe117b62f9429389dd0b3a21d40568bc9141a09140408bd109aa2a5c5b2829697a31a3429389dd0b3a02b443a8bd097cb2f6c5f088750a4e02b454d8aa117c70a5c5b0863697c31a345edc20517bf210c12289a517ba2f7c5338a6b17b52f7e5ef82bf0eae210c19a824513e602045a284d497bf03ac24088bf177a299448a4bdd94d229b45edcbbd122a2f663e488be97af0b841e1845097ab111c5b68b67148200c430f8637152e0a5a5e9c41509a92f4631b8bc916d6283426a824501012f3e123805c979726845e54bcd8ca62f2e3b6842a97932f2454b8a9f052e2d8c4f94bc98c6e2d845b48297153227ca5e3c43d16421df25e2c43d175e1df25e1c9c7178325645dfca2b06ad2ef636c85b2977706242a54bb98b0e152a5dbc1ed0a952ed6115854a9767152c15381b89763152c45181b8975f152c1c981b8975b16ac31f4bab842a18fa5d4c7310c7d2e9e41b87ac974b266c3d64ba38f761eb25d0c4730f592e7e06e87ac973b1c343d64b9b8f5a0a642344b998f5a27dc2344b978f5a207c2344b958a96073c0674b938a960e840674b918a9600540674b8f8a96292c0674b8d8f5a1ed41c74b8b8f5a11b41c74b898f5a035c1c74b878f5a22b41c74b85937618fa5c1c3c50c7d2e0631f803505492dfe31f832105492df631f882b05492dee31f873f05492de631f806905492dde2f180ce96eb09340674b7388b6033a5b8c0cf13da22825b7c0cf062222825b6c0cf09a222825b5c0cf121e22825b4c0cf0b5a22825b3c0cf042e22825b2c0cf07d222825b1c0cf00aa22825b0c0cf143a22825afc0cf0f7a0e3a5aec0cf08ea0e3a5adc0cf01be0e3a5acc0cf116e0e3a5abc6fb0c7d2d561b5863e96a721cc31f4b51871e14940674b4f871e06640674b4d871e25bc0674b4b871e18740674b49871e240c0004b47871e083c0004b45871e0f840004b43895e06e25a0c8ef03712cfe0f981b8967b280c0dc4b3b8d5e06e259cc32703712cde03681b8966b26440dc4b338c8606e2598c2ad03712cbe3d981b8965b11ac0dc4b2b8372296c2a54b2983721c5c2a54b27870e06e2592c1b90536152a591c1b913f6152a590c1b9104a152a58fc42105492c764d982a49637199c1524b19859e0a9258bc7df05492c562018468962701c42344b11932e11a2587c64908d12c362378468961703642344b09915e11a2583c55508d12c160d68468960718d42344b0188d2244c3d64aff88d216c43d64afd88d210a43d64afb837204a44504af9837223fc4504af78372168c4504af5837208244504af3947a0a92578c16b05492bbe49f82a495db17b41524aeb84a20a92574c75f05492b9e20f82a495cb26b41524ae38cc20a92570c2cd05492b7e3eb82a495bb0a94035863e95b719041524ad9854a0aa431f4ad7854a034c31f4ad5854a229431f4ad3854a153431f4ad1854a06fc31f4acf854a295c31f4acd854a1c4c31f4acb854a031c31f4ac988920a92563c53511412b1631688a095870a344504ac18f3a228255fc45911412af605c88a0957727a44504ab98d32228255bc72b11412ad650c88a095671b2c4504ab186822282557c8a10ec6033a556c8a10112033a555c8a11362033a554c66511412a9e45087dd019d2a9645080ff019d2a8e4508573019d2a8645083af019d2a7e4508023019d2a764508a31019d2a6e450835f019d2a664508867019d2a5e450851b019d2a5645084d300012a4e450813500012a46450891100012a3e152832f0c7d2a360ab82a4951724ac1524a898ba60a92543c23d05492a163a682a4950710241524a818002193c4504a7f80020adc4504a7d89fa000253dc93d000129e62f3800094ef093c0004a7580360002539c00111ca0e3a538c1eb000129be0008829071d29b6000891f071d29ae00085c1071d29a600083fb071d299e0008067071d2996000898f071d) (ReplayFast.packedGroup 6 0x1df41778ce31baf0f0c13482e09bab1fec58d8d909ba7315452e4dcf8a22373a6e8c4a50866373e3028861178d373666182129b9714446734d4995fa35226e4c76b0201371e0fc89291a3137161718009164d370e463853a9b832e1465d888c9b7f36a422885a111e136f66658a5c9b7714cc0e24db989de1eda6dbcbfd0a7536b63598dac9ac335841584db599b61dca6d9c5f50fc208ca6b6cd6d11e136c645887bf0a8536be04e843d177e19da6d6c60915a536ae252877d10c210ca6d4c51104d20b841e182ee9b2f122c6cb85e49b1f35f42f2848b06f61a8422e853b0652231c6c7875c9a63156c6984d639ac600625e1cbc30c492f861318be09acb35941494d359a6a19726d3c2ef0ff60f0c3c84bc58a222f126d2c9e1148a0bba6a4cb99079623c417780f3148a1d744f087269a2307e42e88477070a1e9441083f30a1234446a482db0e9616742c882b11a0e33bc5f44da3856236862c8874a9b3f0e242c54d9d90a6366e26280029aab1bc42648d549b33335437a8b3d03c5365e17788f11b2b0f0c6b64d9399ae12126c8c3e501dd363e5d8843d05de23c43028727094a29144f04d6187d635826c6c86b0881339e5fe8ce705dd362e28187e09b1302ec6c3c139072134fe6648d3e9a2334445f04d8588fa17ec0fe4d83894a2f16219860510c22f126c0ccc30e5d35fe1c489ae98c32d2c6304d7d99ce0bba6bdc7910ff535e607787fa9aef0b6c37e4d419a820bba6bac503093535ce3788d549ae30a2c4f54d6f8e4e1d726b6c4510b41343e68789889ad732644744d0b98d6342a699cbc30c4a34ca6b4c2db0276017c2ff4d678276017c4a84bcd996e2f325e5c9ef143d2d0e59f8b43179b10443a98bcd02562f2a6b2ca4d1ac70b1c69ac1651a6a2f0c1414d51814221ac6a888d69ac317d408c849b1abf1bc43bf4d5d888e0db416d8d479a8e17fa6adc6f107d635662fa849a9aaf2fdc444803c9aab09cc0394d5387862f0404e4d518bea252c24d814f0de2353413982af00e5353e29986d09a9b280463f86ac9a971e944104d4993ba149c25189511a8f017c458813b0f7e150c2304d4588c204ec02f4d438756059a6a0cbb1087a2f5e4788bbf17ae1682688cd1104c534fe5af8b8d1726070269ec0f3130534ee4c48d398ede03142dc8a229a6f1f4429d4d35824e23c2699c5a111e134c631c89f904421b7c2168be09a5f3384251876f144616e4062898901c21d2c0fc85910ba211dc3df83850a861e94230882102760fcc02f817b0bfe270416d80310dfa111c4ee81250b3a2f2449a8bd313e628341228d07056134b60a7807312961104695c8d710d534a629981ba961b289458685ba9a4f32d42948c3d0b75349612f8d239162071c3df88949a333464532891509022f94251876f144616e4062898901c222c2690cb2907fd2b4e4618ad30585347e6368b9906fe1c1c18589e71026161462c8b4b169e2e0a5e8cbdb17a21bf44f98b690c6d34765418cad06a6346e0bb8abb04b934665de88bf01d62f94251876f144616e4062898901c222c268bccef13e534563b788b1144603842dc89890189344e2ce8787052d344651185b9018a2624687c0e1116133e667c8a609a1b0e5c09c89169a17324444e4bd394de2f4c5ee4d0998920b043ed83f097930db435e83d50b3a27743c386fd1791340e65d8d029a0f2d1c5354d0587122982681c179111934064be839699ff1b9412e4cfd975a081a67dc7f303e133e61c4801099ef298467ac38914a12fa65a48b4713e629bc54f8bdd09aa2fa420a8bc9126a1bf467886bc99e728344f94bef952e2a6431b89f30dfa2fba678c9dd0b3933be506824497c306bc46f819b17c12fde2f28bf699db10f41778bbf19d70b841e14ce999c61df2673c26905c20f0c22885a111e1339625286050879338e51586e8977f2efc0c24bc19782025a670c87517c12f6e0568bda97bf23f45ef4cdf8db2253a66ec66f05ad336e3f2849e99b315ec0f24cd7877600b266aca3b0ded334e1b4887099a3148c0ca4ccf92d61862666c2770f09332e22180a6999327543434cc785f2200a662c4b9023d330e1e680449983281c35a4cbf866220f265ec4f302b132ee49785d4997309043a84cb7881e01fa65ac0e7117532ce2ae81cc996329243804caf86ea21ea656c9790c5132ae1438796995314ac5e54ca783422f2a652c9771795328e3118bca99430a045e54c9f8f1e2f2a64ec6d90b8d326e36c823099332f2c213863e992f2f2c047863e970b2e145e54c958aee2f2a649c1e1179532461db8bca991f00a45e54c8d946e2f2a645c6f3179532261b38bca990f21b45e54c858a422f2a641c1931795320615c8bca98ff2f2c3e08bcc98fb2f2c23c8bcc98f72f2c0718bcc98f32f2c0e58bcc98ef2f2c1cd8bcc98eb2f2c37f8bcc98e72f2c1b88bcc98e32f2c43c8bcc98df2f2c2968bcc98db2f2c3ba863e98d72f2c218863e98d31b6403c4c67933a2f2a632c64b1795318e15a8bca98c31b6451f4c5f8db223ea62ec6d90b35316e36c83d298b31b64265838e98af1c8c5e64c5587ae2f32629c04b179931465078bcc989f1afc5e64c4d86722f32625cbcd005e0a92579caf3179931265e686f90549311e4eb8bcc988b1a245e64c4385f62f32620c805179930fe25d8bcc987b04845e64c3b91ee)) (q (ReplayFast.packedGroup 6 0x10cc1c58b611c422f94683824516922d1c71b80a103f21744683824516922d1c2888ce3131a1df445887bf0a86118409d81af00be357469785ff0c6e0b6c5f48a0d0982389a71bc605087a2c843be88b110c21efc11489ff0a86118409d81af00be128c6ae8d2f0bfe1dbc092863705b6288c7118be90b72283406284c1112a38dc65d8e61130a32343428c8f0f46071c04e80ed0a7a021c7144e379162312c3db82c11c6e1a9457085d10f7e1dbc51185b9018a225402e8e45187e30d43d181c704ce380a71bc2c115da23641f84e278ca2389c7308c8d191e1e8c04e80ed010e0ee2713c6511c1a02840fc89290f6e0b04663802a9cc332ec3194d919b2215c45178e609b2310f43028ce30efa257c1ae8e618f6e027464786329cc7398c706874b00821a0c28f8575011a1b4c5b38e5f06520c4c4788bbf05c23654444803d0a7627bc50f876b11ae21ac05081f91252260c6a48677176a170c185837f192e398470681f9125235242528c9719c6181421e8571145e1edc04e8c8f0c6539863be895f06ba02743db8c8f0c65398e706874b00821a0c28f8575011a1b4c5b38e5f06520c4c4788bbf05c23654444803d0a7627bc50f876b11ae21ac050836504b6260c6a484a517322fe43938bb50b860c2c1e3868f0aca2e2c5c38e631c1a1d2c02086830a3e15d404686d316ce397c194831311e22efc1708d950a7627bc50f876b11ae0d944c18d49094a10cc5cc8bf90e4e2ed42e1830b0d1e2e2c5c38e610e8a2d5c663820715ba3644302843d1642389c3be82ef15ca21841e1889f0f2238dc3fd4e639cca1df45908e63087a1d143028b57198e081c56e8d909ccb338c7328605087a2c646d34d918a22338c44f877d05de0f0c3c88d909ccf2e345c3814f18ce328c2734d918ff62b946c84e6588662e345c38ce310c2181438e843d189634846198c55029e319c2734e6383f217446a484a511e22e645fc8727192e2d845558d07048a2d245a38b21087a0bbc458860507861efc28887910a8626343fd84610c0604ec0d7805f1aba34bc2ff81250c6e0b6c711865117d2398c2bc802b141a1a9404d84c116a6075463187a29cc71f2c4a9802a9cc338343a580410d06147c2ba808d0da62d9c72f8329062623c45df82e11b2a222401e853b13de287c3b588d710d602840fc85d104b6260c6a484a5176a170c18583c70aca325c5b08aab1a0e2e345c38b49168e1a4442384c7087a053c3028d4d18ce14446718ccf131a1df445881af1aba34bc09286371c46194451c87cb03aa2d4c3524e5f96c22c8c21e8e0d0e960104341851f0aea02343698b2511621df472f8ce3130618142528d489cbf2d9c5b28b6310320c4c50f83290ed62a8c0d788d70c6e21ac0508d2e9cbb2e2c5c48e5b998a15fa72ccccb171a2e1c0968ca3105933e665a8c6b195a33e44494e57878220d43a14e558c9a0e126becb25164635f25edcbdb052d394e65882589ca331240818ae1043d393e66e850d16121b8a533c10506da111c0928b7117de299a726c3e5090937965708c4910ca0f943e6821f1bca1062725ccdd185a30945144e49955608426feca051bf9391e3b48c7713712f261b68bd1088e13540928415179224d2722c76f144616e4062898901c2174449487bf0f6e150c61e8d669c8728342ec4cf383022c6c1254bd194de29cc54d8aa117c629ac5e8859d048a2d8c6794bd195362a845e882969c8327243a08ada9c7f016c1f78cde9c7b246426e82e3086a095440e821f00ba2af45598aa89c77021471cc5bd09b938de6bc8b070ac538d641c84249c67206450f4e318ed6235a717cac90445354e6a982ee9c5b1b641014d2b81421dac6954e2b96462c945e24e298962309433f4e03996a380a713c2ef16421df4671826905c20f0c3c887fa9c4b2a6c5508be3020a1dbc51185b9018a262407088b09c47012427b815f17a60f544f94bfd8bca122c1bd80bd043205d416980270c2a23cc3fe877f05621bc45fe849b0a7617d435083ea9c4303ac24088bf122a29945de4d7d9afa387e6f48ce89c3b1d6c1f64e1b8b2208ea5f8c4a515ea2be45918b2517e22f1433b82a3013a31440de4e1985b6385e2a18d459a8a17fa5f1c36d13ba1e1c37e8be2961b32d45648b0c9c2b32d456481f7188a088a6cac2ef1b2a2ff2709cb19075a03ba708cb8519762232675cbf119d60bba707c1f90ba1383668c81ae97db26143db4bef96e22dbc5b68b6706da2f245f78935052e2f4c3c38bed13e5382e0308c2710b52f1e5d98bb1177f09a45df8ce3178d34ee0708d3a99ff2bc43e58cfe9c1313141cc4e078ee21212702ca850cb2215267cccf91139380e4208d0a979f2bcc65d8ae1188212545e74e0188ca31e44c54dff959229f42dd4df9997631246fc4dfd8ee212126fdc7f90c8a044a6fcc8c1187e16d26fbccad15c6164c0bb4df592521eda6f9c2690ced37c65c286329bdf09cc4b486f10232126c15885f517fe0faa6f6c17b138137ae65d8b851119356e1c4889a98070ca46b2821902ea0b4c013861511e6300c3bf8bff1ab537a65d78bd7887a2f5c1774de787da37963ad83169bc705e46e04ce18946338431b4de184b2377e6008a509a8323c42d08d4108a1359e2308d67070137763bf81189bb70eac0524d41976635026eccc65120219a26a0cd411642) (ReplayFast.packedGroup 6 0x32dc5a14d0b996a342a5faccbb17e935366658d4c9c0333747004e479962391a634cb5918d1301e60b8c069a43312c6904e0b99ba382a714ccb11c5134765788d1c9a072e146814e1595be14a470a4d49991a378a5fccbf907dd3866660850f140a022a5e8cb85191a39825e0cbc117a214ec70c823297e72b246218a249a5f06bc69783850f4a20841f9817b13822db45ff83eb0bea126c5f98c03198235245e0853b044a38644f78233143e2f443b5874511ae0d925f9c32911622bd457d8b2517e62f9c16d81250bfe017c09d84610a862f543df84a50ba238ac0fc8467014228d43a28b1b0ee2058c1258a7517d6089418e8baf16da23c43be8ce304d20b846ca853b1c3208cc6018ae5113e1eac49289d30e5a09fc57d832913de287c3b588d706ca1d1458d8dfc9783227c5e08a05175e339c671877d07ca331c5694bc1940a2ebc6738ce30efa2db45ff83eb0bea126c34d831d15ca2f040508a350e8a2c6c7034bc1980623c46ca8bc1175e2ca46738ce30efa182404e8c9f063a21945cc8bf7116234cc64c8b6d17fe0fac0d781f91b8e34442e88e790f7e1c1c2a187f308c212a409d805f0bfe0b6c5f18bc515ba2c6c4748745117a2f741b24bc5975e339c671877d15ca1a6c5028b9917ee34cc5e24bdd829e252c46b4bd18e5a2b9444f8b1b1bf938666c88b6d17fe0fac2fa81af02021f843b5886b143e02844f781f911620ca42e887bf1c322fca5f1cc031b421fec5d78b6d17e60ca45e9859d155a2f8c47880c91a92119c5e887fb01922b941f28bdd1b4203243fd8b6d17fe0fac2fa849b1ce21fec5b68bf3065203246a4846717a616745568be31c1a2a343ca8e7500e637bc4948cc70ff62c6c66b83e515ca2ebc64c8dd501de1edc3048179013a2fb464f8c8f0076002c5288381098a0e24635800306aa226c2a380cb0c76099c4268e169ce31d1451a8441140a01ca5eecbdd1ce22c6c663848497a31df4671826905c2365429d89ef143e1dac46b886b06ca11047388073151a1e5473a4bdd9b421fec1f28b6d17e60ca46a4854900ca2f4c2ce8aad17c630445728bff07d617d424d8bdd17a22e6c51a844100e62f1456b8ad9198e2b4c59c8e57043a0e0c6034e7999321edc0bc8bec978b1fec66384849b971f6470b4d499cce300c6d08ae516520c4c4c18d49094a372c5e2853b07ca27bc50f876b11ae21ac1b284411ce201cc58d8dfc9cef13143004e759636261c3b8841a9bab2b846ea4e739996261c2488a5c9bab1fec4328dd49ce30c743a24e6f993207c43f987071cc139b665d805d04c216d272ccc651cb139ae5e9859d17c60b6c0d74e17973636d26b4ccb710012fbe65b84b497ab35244c18819143e1dac46b886b014207e42e887bf11612f6669d874b116207e42c885d117b22f543df8245024a150c5f784611ad206ba67accf511352f564588bd50f7e385c3f44def9c4637bc0fc4e6987121e026d3c3b504e537e646c8ae11bf1391627588d70e661daa5f4cc590756204a710c2bf1c4137b63d2882107e637b2711c02714e70b4c5e3c1751b2f08646b2cd65017a0dec6cb82e1178e122c53985e49a5f2ff432688b09a6334c44584a6786f6117269dc8b11a76299a733c6d31af30234732c5751b23147c601c6831b412ff60aa8cef99de2ff46be8c0294e735f41944cef9a822ff26d0c0410e96383268ccd190e9616445a482b097cb2f940d74d199a3206ba5eccd0705612f265e48da117b12f265a382b097cb38842518be497b334640d74bbd97b22ef25eecbdd179229a4536805a9c4b3574712859c9abb35746778a7314d5357653789f317f32fe46ae80cf128e0e3a6aecd5d114221a40674d5d8002258c1c74bf997f23574000860f071d35764508363019d2fe6067816f071d398e65b82d91261373e56f8cb5159225c461b85ba9cbf337414f4bd39a0e09145a48b470d7a283449a8bd313e52efe4788bbf05c2365429d8e0d0e960104341851f0aea02343698b67176a170c1858e5f06520c4c4c18d49094a27bc50f876b11ae21ac0508dcf1cc6050c0fc85d111621efc2a184610276017c71389510ede288c2dc80c5112a32ec1bf8c971cc226146188c8b0702097c0e38ac915be25c42dd4e639cc638343a580410d06147c2ba808d0da62d9c72f83290626260c6a484a51b9e1c741c6889f13fe23c45df82e11b2a14ec4f78a1f0ed6235c43580a103f224a42e8844106ca040412d867717322fe43938bb50b860c2c1e3894916c238845f28d07048a2d245a387b71892357470681f912521edc6a484a511e22e645fc872719c6181421e82ef07861e446248b8d170e1fec0ee8b1915de36447328b351af211540a78e671a9a027466783df188214344e780729af31fec3a28cc710b235e439682329abb1df417788b107861efc3c8854308c204ec0d7805f0946357469785ff024a18dc16d8e2309422fa450684c11c8a383449487b710ca1fea722ce511862391461f8c410f46027463183090ff619a4577884107e2120c3524e279c422f9425181ae9c6f335c4db4d9199a203a46908c55029d373e6e784329cc7325c5b38bb50b860c2c1bf88f11c1a1d2c02086830a3e15d404686d31cbe0ca418989831a9212945df867705c2365429d89ef143e1dac46b886b014207e44948889007a398c6c88cd10ba2))) (q (q (ReplayFast.packedGroup 6 0x33443aa4cc39716330c5ca879e952b332454a89fc98c32a3c262857d18c131a660a8389047231a27f1c05b09aa245435e8de09fc330543f9874918d13f7e60a85cf18d13f7654788dd18c1327665e8b871939326e65e8b8719353f6e56e89450ec938ae57f8139124e38aa7eccaff098a17347154fd795fe0e2411b8e2a9fab2bfc3f987471c553f4e57f84071c553f4657f81531c552ff645881c717fa19343884e5591622ff472a4d4b8702352c1f9850897c30e045f080c50b7135de0d78d770c6d338667081ae9bdb37b40d74fcf835e0b6c1b64fcd835e128c2934fcb852e1e8c30f84c097bf0a5c3d1878717bd34c614b861f0249375e6eb82ee9a6b0f2c01e87d11111299e1e583291a6a299a6eec3cb007a34d43824d379a6e0f2a69ecd3d079535e619484eb1af227bc02b4d63865200f46b1845c9b170ca42458a6697972f2c1944e679cce0c4c1944d97829e08cc6cb8d8a9b23053c1198d9112960402732ce6504b6053a6bac14f1b2e35d25e3cbc70cd608ca6e4c2331b923642539c2b10e8a29cc1da8ddc9c470ac40398e2312d2046270dc2b10f6e386c6984d5f8562357c08c4fc9806218da6f9cdf3013935966b285af09d53f1e39984ea9b4f1d140398a731b4d3f163a280731b4228d42204fc38e8a28d40504c0398060d943a24d8d80e636346d04bc391e21fec5e185a09adf35bc4784db9807a122c3824cef99de36e27e0c75b1422212a603c75b091a301a7dfc75b102d3ef63ad84049f771d6c20c4fb98eb6208a617c5bd073e30ba7dbc5bd0d8a212a7dac5bd01ea301a7d9c5bd044d3ec62de8a129f5f16f43674fad8b7a01d27d5c5bd04dd2e7609c855917392e0e09c84a717053ea609c8a5e9f4f04e430b4fa5898a07245ce4fa3898a042c5c14c59898a1e6c62c4fa1898a17ca7cfc4c514b13e7626288829f3713141d84f99898a00e27cbc4c508893e56262844a99030e2403d8c809f270e2405b8c589f230e241aa4f8f871221fa7c6c3890f613e2e1c482709f130e240554ec3818225b47614adb8182052456d4f8781820f6c4254e4981820c347244f8581820b246034f83818227d27c0c0c10d513dfe060880c9efb03040c74f7b8182086a593c9bd11522c9a749c9bd10663a4a7bcc9bd12462b6a690c9bd09d234827bbc9bd04913dd64de8a089ee726f409f4f71937a1a9a7b7c9bd06353db62a9823f19013dae2a987ef17052dce2a9853916e53da62a981a518b12f561d5801f17a93d9e1d5833b1d713d961d587a116e53d8e1d581d29ec30eac0cb4f5f875603527aec3ab087d381e33e82eb1c0d3d6e33e85c91d253d6633e83791a212aa633e825515513d5e33e833d10953d5633e883a9ea719f41b74f518cfa242a7a7c67d08013d3633e87a69e9719f427a4f498cfa15b27a3c5c5072a2c9a7a2c5c5002630ba7a1c5c50be22aa2538c5c50cf229c27a0c5c5045e348279fc5c5120a392279ec5c51192301a79dc5c5148d3ce62e287ae9e6f171414e4f358b8a1b02799c5c502653cc62e289989e5f1e8c13c82fe9e5b1e8c22384c09e571e8c4ee8bde9c4327cc35283d502bd390e4f986a51c8638825dac7f312422ed2794c7f3001e2e72793c7f3133e3202792c7f30b0a2e0a791c7f305222dca790c7f30d2e316278fc7f3107d3c761368e069e3710dc7034f1994c6381a78bc82f1a413c560a68d209e271c746904f118aa22c9a787c5491d253c3618f8c2e9e1708b456d4f0989c62b6a783c0171a213c161d18d109e0704bc7244f01899a392277fc8151c913bf62d38e489df716fc7244ef992862aa277bc16d15513bd6026884a9de70fe44254ef18fa6301a777c065180d3bb62b58bd49dd7124c5ea4ee9828e2ed2773c32317693b962728bb49dc722d45ce4ee18816320276fc8e717053b761ec8eb89db7069c5b94ed98c622dca76bc98116e53b563158c589da721ac0504ccb888e04925f0ca2317c12ef627b8bbc9bc324d45dec41517792fce65a8bf29ce731447394de3996231fc63c8de11bc537ee6588dfa9c0b32b47024d1b995a346a6ecccb11bb1374e6658dd2999b33343f84ed199960012767ccb113993b3666782889d97335c24b4ec9995a224a763cadd12193b1666381b29d8730c40544ec199ae0b4275fcccf09fd3af666785ea9d77333c0b44cb7996e047275ccaad10913ade65688549d6b32dc2ca4eb399621fe2758ccdd0a193abe66584e69d5b325c0ea4eab99ba1ea2754cccb10593a9e665814a9d4b332c1924ea399aa1b72750ccb108493a7e666856e9d3b333407d4e9b999a076a74cccc107c53a5e65886689d2b33745144e9396021d0a748ccb702b53a3e66e863a9d1b33740654e8b99aa28e2744ccb102253a1e65882ec9d0b33540f14e8399aa15e2740cccb037939fe66e83509cfb33040454e7b9982108a72bccc113692fb66608256998b33142274dd599aa1bd26f7ccd5005539c6656825c978b33043b34be395fe223a73cccad1299344655688809b8f32b42824d33995a17da5fbccad02ed381e59587f699cf331c44b4d95998a25d2671ccc504fd2fae662878c9c5731b403b4bd5965628b2736cc491cd92f9e5c78cd1126539865c28e609ca332ec7284dff996a37fa724caf31c912fc66658bf09c5f32d47174dc1991a37026f8ccbb1be136b61a28dac9687) (ReplayFast.packedGroup 6 0x35146d885d103f23b4c7188bcb21fa400c4ae8d32a2071cf4576811b1a6543f66db8d6d0ae20d7470f8dd6a0df2d9c6d48d6d1b6236dc695c5d1179634ac0fc5063a1ce34f45e98aa320c62d14837904f1f9230fc39e89ff199643fc5768ffb12ba34ca68ecd1d21f944066a28fcea1fb2d845e98cf11aee36c46a24d1d95da439c69e8bd31b6235147e78f2d187e43bc39e86d50e6a36a47b88e6d200a37140ee8d7aa1ef2d9c5ff83eb1ab22d845e98d6d1caa36a46f6873d148243dc0fc8d1d1ada36a44ff8aab21fa35148608c3f17862bbc88090049a3b3cb47978fcf1f9243fc6a290c115da246c6b98bc315422a7c5a48d1d1bc207ec6995101a172375a87fcb491a0e411e7108a6914da29bc82350fd8e7a2d246838fcf1cd6332c54f90ef1c4143ee6059042a1ef38342e890f71be943e67e78db11a8943de5558bd31ada36c46d48d4513fe3f3c7358df91e5933d664788e31cbe33d486650eda1da353284acb99212943ce5e98f2d1a0e39546f68a411e5e2d245b08fc9153e38846b68da90e7a43cc568811b1a6543d615d872d198943ce6b68da90e7a3db2878cbff07d638347328bdd211f423c5e550ed994643b2877cae3023634ca7b6cae3023639e2876c3c702223ea46cf84ad192e2d2464790ed05be238c5df903116fe3db2876cc8f1cbd34d62f290e7173234d2875caeb0876158a874cbd31c4e35146b38fcf15d610ec5f98f2ca1cf38347198e671c62423a872cb8d170e329c75750438a823bba7b6cf6d1836410a871d03914aa3b2269ecb991a79438657e8d36a1bf099c7f450dd975601bc7ec4e9d971a2e2474e50db96d62da479050d9a0c629045528aa3153a412c7e48b6b16d22d845358fcb1a2d435e6f485e4a1ab35f42f250d399263fa2868c73d15c63c243fa8bf6a19f290c74850cd8a0e3fda865cb6516c63162825cf2d20962f7a864c9571fd142165729084a18f2a745518d7717b543166188c8d190e43045fe8ae121870ef47fe50c199de36c285fcc1b07120a1405850bd8d422bf45338d371a82179285dc38d113e426c3598b191c1637a41818ce8a17321940ee8e1ea16f363471886a117960fac5ec8d591ae534b66bb8bda9b43368400685411a5930166028da0a0ff3f3c83f509398aa424a85acbdd1b1942ce61e8ffea16306747ff50af9f9e344a856c483082e42a2855cd591da63f0c855909917b942ae6ac8ed31f8600345ee50a99f92344a852cfcf2149429e6708fcd152e2f6a852cbdf213e3caa851cccb14823f2454b8d30a14329a45368fe2a13f2a5c6bb4e679c66399c718909d9da62f6284dca1b0d661f32690c6271a4142665458c131ddd425e7188dc9180607a46c64dd18a22374284acafd1bb9424e7688dd308c62a52848cd0f1a7134d657e8d34a11f3b4c83d4d3d9ade34f2846c01118021c3c7ae908b98c62d84844ce5320b641da69ecafd1a79413e8278da4a10f3f0c842ca1b1bf9420e7e78aa3153a41fa840cca900de157c753507f9e562f7c5b08d76a0fb2a8c6708a9d16c23f345ed507b83f2368c2e890799a8e415283bcc631d2d41d66bd8dd720cb41946765073953a2f6c8318aa31f92344c5e98d5f1aee41c62e88d46a0df418c5518fc91e563cb46bb8bd320db35146af9060a0d72d645ad8e52a0d32c9459190679be636bc832cbaf19d12d166778db11a8a2a8c54e8cf120a7414c6bb4e439c862d1435286bd02bd2d165a28a6aa0c739546f650618ba236c282fcc8b1fd941765b08fc91e5a318c7298e9720b72744810505982c62b6449d50579916099c12f8fed19ee384282acaa3153a39aa829cfcf16c2344a828caa7154a2fe410e8cdea09f2c9459185111b0541368268aa515462a747e78d7716d62da45b08a6b1a26345a826caa5153a33c45ed904b96ca2d8c68b8a6aa0932a8c5528e431aee33c25dec05b09aa24544f986a504f2202c38f8bbc99bf016c66f4de180b6135448a89f307aa3782823c05b09aa24543528049177938d66588c871c6941166248cbb077a16d26fecb1b1bf935ae5948139139635aa763c4c5061e3b1a756caab0aa60b1475650438756114c0584be3983619f402786c6983330642e2870917c5410660d85c507ba1b1a81fcb290fe612a46b5503d8fe6133c763503b8fe61e4c058503995561fcc4628eaca06f30640db8be2a06b306c10586c6a0672ca40868d6aa0632ca41738d6aa05f2ca404c8d6aa05b2ca433d8d6aa0571a7c763502995561f3c7565027955603c47565025955612247564d2795922b9c693502396b632bc179502196b632bc08b501f99b6060a80ecac9196a0fd280dcac9196a1cea80ccac9196a2892684caef1976342280bccbd01b5405665e8556a02732f44594d8195f636026e6cafb1b99404657a8cd10a5d403e57a8cd106e540366698af709e1402e6698af7125940266688b8f0bad2a466578a911155401e6248cbb0e6d40166248cbb00b9400e6248cbb07e140065648cb514493ffe5648cb50b753ff66248cbb043d3fee6248cbb0b693fe666d895497272d6c65784b2999333245c9854e997f2e2465f860c9fef32ec5c2853e9feb32ec5c289849fe732ec5c281aa9fe333641d24fef99a62e4430d4fed98d632d444e4feb996a31ac1504fe9996a31ac2a34fe799a22e3c1214fe599a22e3c0ae4b95971e)) (q (ReplayFast.packedGroup 6 0x2b8c5e18181163646f473c51d39b6e35b46d885d103f22d846d489ff228a290487f8ccb1e5e3f2488b91b12181472e69890ff150e36dc6b68da90e7a2f0c57881811ce147468e88db71a822ffc1f58d591b6217440fc8fc31ada36a439e91cb1b6e35045ff83eb1ab236c42e881f91f862d84769914519963f248e48bc2a397472c87f51d19a6243fc6db8d4117fe0fac6ac8db10ba207e47e18d6d1b521cf48e54b739b6e35045a48b471b762dcc0bc8ff4a39f0c246a951cd940a12128e5ced3198e21646d987ff1a65472648d91c7965e35ca70fcdbb1d5a31dc7304b2f95ca36dc6b68da9113e1eac6a08bff07d6375c66388591b66028c39685cb140a33142428ad3167a2cbc70f50ed9b6e35045ff83eb1ab236c42e881f91f861f1c5ab8d6d17162e1c631902520522f0c7ca8d0115ca081c6638add175a33b48e181dd17a24302855cc471d1143de7fd895d1d6d459e6d885d103f2459c6588ed31b6e35045ff83eb1ab2331c48d90f71ae5459e6db8bc3163645145b090ff19963f246d885d103f23b4c6a08bff07d635646b68da913fe37e4860916718be35ca8a5caef229543de8b390f698bf36dc6b68da913fe37e48608ae515422a7c6588db10ba207e4769889f0d5635045ff83eb228a29045c48b49170e331c51389071b661cb4077848519ae0d846a98c8f1cc2002c5288d9b1f2e35c46ad8e991d1a380462f8ca319b642ac7f490df177a32cc5fe81a90fce2f328b3d14516c243fc6658fc91b6e35045ff83eb1ada36a48b38ccf0faa0ea420e8bdd1aa6319c07490eca38b18243768e1ea38736dc6b68da9113e03bc5838562a3832c6c6db8d6d1b52227c0778b070ac546fe6f484551e2546f628b80eea37736a466882bd01d233b45ee8b1f226146e64928ef2a36f36a456c8a8f2072334415e80e919da44c45ee51b59b6e42548d08d6d1b521cf48d691b5150e2f0c57881811ce146d66db8db10ba207e46b68dd7228a290487f8f2f18c62f0c85c90c123622d5c3e390390e0e2f428d9c30920ed46be7fd8c231e1146c65e88a51180232348a28b6121fe332c7e48aa1153e3b4c7188db71a822ffc1f58d59198e46c46678811067e08346b98fc7235e2f728d8ccc71b6e2f0c5728b1b1da635045ff83eb1ab235b46d4889f1caa41dc8d88db717862b946a08bff07d635646b68da9113e421a8d8cd73144e282c6d98d4b0e5a00ec24251af930e35b46d480cd1a822ffc1f5914514822d248558bed09da2ef28d6cfcf199643fc5438bd316c233c46bb8d6d1b521cf48d251a19a8a3f3c66590ff1b6e2f4c67890af16c246846bb51ab9fea0af42838bbea353322c73051a79cc23fd46458d251b9e359a8d2cae32347046c75b51a1998e2b8c6b68da90e7a442a8cfc8111b1146766d885d103f23b4c7188bcb17622ecc889519b998e1b8474587c31b6546666d885d103f23b4c7188bcb17622ecc8c6519781662c6478951958a320eb470f514b987e452a84ed08f1b6642728c9ca9d222b36c42e881f91da638c45e58bb1222946463138de8a31f143c7458ac51c51463628c83ad2225457e5508a9f22da38a4605915ea3172a8454f822922c6459410e5075a1ce34f41ae87db0ae241d288acbb3222946268949158a30f3f3c796508f8d420fac7068dc91b66423a8c2cc9f1aa5460e5708c3f2009460615d872d1d16384c28c8e1ea2ff1cf45718a851d6e35b46eb89ff15c62574801917da1722f0a8bdcc110f2a3bea8bcc5931c093ea665181111f523a328b7cb6722dd45de57b8af51d092b0639e82291581379e6f39116a2eb2f4c82a90af16ce2f2a893ce0d17a633bc6fa8b4503f23b4c7188bcb16ce449a8b9d14722ae36c28b8d1451482332c6988fcf16ce2d846a28fc922df2a8c8ac516d98863a228b5cc09223545a67fb8cf721bd45868b08e88a2cf2a8454f8229228a29045a49163177a45966058a8b2085458e0d48e28a1df43bc7355161988e354a560cd33158238a28afc1a9043944e60598de9227233a28aecc411cda401467480211bd1456e5b69159979636c48abce3122ab17448a9ced303f144066658db1220145466b981f8a1db2d9c5ff83eb171a2e1c7188bdd21da3f1a8a7c86503ba444a8a6ca0b1b11452e85c9004a29331fc74651479afa35045e551459caa37b28a1cbcb1c61450628c83ad11a2419a6c4cb89170e362474c4dc78e5a03ba699cd3315a2371a89fd0e71a7a36a48278d6d1b6236dc2e881f91da638c45e58bb11766374289eca851ce144ee58d8484a2732b8489bc103200544d6313912ea2671154898cc551e2544be6048a8d1df531f658f8f1298f72e345c3800b0e0e3e8c67d8c7b18fa3aa2896cc4302862b7c586512b98160872894cbb31762375c8908ceca0f32f4c8928cf0a24f449c5b690791795449e5e98cf11b623514892cd77152e42ba891cdaf1be644865908ce8a23f29047e58f2d223b2a5c7e44bf395be2fca88dca8d13c63bea88cc0b31df62b64789511795c2236480151158ae20d74889cce919c92b1e3ed8d09158e37ba888cb89170e12fc74c510f97122e1c35d88d51d3144363968484a217046c69951099b6217440fc8ed31c622f2c57b8af51bdd36266c48feaa20f439c69e904f20dd4416288857106ba360a881cd6d1b5227fc39e8d7d15da2f4c67891031aee) (q (ReplayFast.packedGroup 6 0x2a3c67c51f39b6e35b46d4873d17a644046d891671a8a42ba8f8caab23d236dc6a08bff07d635646b68da90e7a3f0c0fc85d11b6235147e78ccb21de43fa881cb611e2236dc6b68da913fe35048a290fd222e3f24665910321fd47be5558f111b6e35b46d489ff1c1a17446fa8db121fa445c8f6cd451cd547ae64f903ea3d336dc78891dd1785479e7b3837ea3cb38c46d88d451f9e0fac7138d3917a6333c8de8bdd12b603dc7e38f2d18c641dc4208ea11ace00fc6e78d22a3c739645ee51e198ce268c8de8ead0959477e7888db71ada36a44ff8ae121fa40128eecdb71ada36a444f8dd70c0646545728b1b143603ba8edcd01205147663ff8e78a3af0aec74251d59e2236dc6b68da913fe43f480151cf9f92332a8decb8d170e319c6518ea897830aec6625185989a3c4a8d0cb1b0c4e3a1e6268e86a3a736dc6b68dd7238a474a788d0951e220c748d05191951a2b944ff90b9200a400c61281031df6464467451a19b6e46846b68da90e7a461476981f90ba2440466391669597329c6b551859b6e2f0c5728f1123422aac84a8d4117fe0fac6ac8d6d1b52227c39e8dd7198e246c42c830122ce36cc66591010e5a3f3c2e88d4503f235cc502848515a62b7458c90b91bd233b48608ce916e618248c2902ea1572f4c7968c0921554576570915c9e233c448d08aab1b6e35045ff83eb1ab22b2c7e181f90ba236c46a29079212a2f0c5728c031b6e35045ff83eb1ab235b46d4889f198e08940648db31f8a1cb45028485163234bc6764acb9e2236dc5e18acb15ca2c6c6db8d6d1b5246848bd8aab212a35045ff83eb17a6331c11280c923a207e42e88db11a8a3f3c83c8bc115ca36a444f8bdd1b661ca439691bc978336345e091c319da44d437691ce959736dc6b68da91bae46845e18acb15ca2c6c7888aab212a35047068bd3198e089406491d103f217446fa8db116e63514256804709b23f3c83c91d515ca2c6c6db8d6d1b5246848bd9095113e35045ff83eb17a62e345c38bdd1b6635343968cd1117a03bc8978ced0dda3efc79651d59b1a2f048e18ced1dce1bb489a84bd1aa63cb47518e591729473e8e78f2ca37b354c242836101dd3efe72c8d5295972b944ff91bf217237a4801810319d140ae0fc90711f9d383e7078db09e2346846db8d4117fe0fac6ac8d6d1b521cf46639167220217440fc8fc323422aac6638f111b6e35b46d4873d22ce44046779145152e332c7e481791fea002c6308b73095a17440fc8ed3170a2bcc84a8d4117fe0fac6ac8b8d170e2e64546917b17ba2f0c8da8b1b15ca35cc1ef8d4d19a222f477d902b185231ec5658f08a2f72a348bd5167a1fe2b8c89e4f11a34236dc6a08bff07d635646b68da90e7a2b8489e91010ba207e47e18db71ada36a44ff8dd715c246848df8de919d2040c8be9002a37f2a345708af313fe189c58f8efb18523094784810f1ff544f689e90fea34342548d091bf2342425478891a1212a459c6c28db71b6217440fc8d4117fe0fac6ac91b5019235ca788cdb71a822ffc1f58d591e2236c42e881f9063a3f0a788c31d1b6e2f0c5b08bd319e235146bb8c0315422b946db8d4117fe0fac6ac8d6d1b52227c3d58d7d198e08940648db31f8a1cb405185cb140a3314671848515a62cf46e68b191f7e3c428dfc31d1b6e2f4c8578d451b6217440fc8d4117fe0fac6ac91b5019235ca8ddce1f04f9474e58d8db71ada36a444f8ae52135364e3b891c29d0f1bb47894dd3930e374a8a5c9871cad459e6c28db7178646848b3909515ca36dc6b68da913fe375c5e98d451f9e3cb48a58b1b16c233c46bb8b53113e08a46a08bff07d6389c69c8e0d198e089406491d103f217446fa8e87199e19c48c5915f1b1a359c6d98c8b0e5a3984242800b0e0e335c6cd903921be30546918c391bf53a1e6638ae517a635147e78f2d16362d846788d771b6e35b46d4889f045235045ff83eb1c4e34e47438cc717a635147e78f2d16362d846788d771b6e35b46d481431a822ffc874918b19161f541d4841d1cc2354c3838a511afe356c6c982bd01d20efc5df8e6523a63f1a6c9ccfb15ca35b46d4889f1a822ffc1f58b8d170e40e46a68c7f1b223a343968d929d0f36347188db30e5a12140778cd706c2354c6478e6114a2356c7468e011946327c5ee8bbf181a04244718d231f8e30e429e88631d0d474e4718e9ca2cf36dc5e18b1b22ce42528dacdb717862b946a08bff07d635646b68da9113e421a8b3cc6316c22f4c6788d451aee2d4c6db8d6d1b5227fc6eb8e0d1c4e331c8b38ae51785459e18e80c923a207e48e58df5191a2f443838a512072300433890771082359c01d91ad913e050c242826b2035472e85c9116a3a336dc6a08bff07d635646b68da9113e421c6b951a1a12a451452091a123a242548a28a41239646b46db91a11ada36a439e9167150e2f0c57881811ce146b669890ff150e36dc6b68da90e7a2f0c57881811ce1472e8a28a41239646b46db8d6d212a46848da8da90e7a2f0c8e98b1b16ae36dc6b68d4117fe0fac6d885d103f23b4c8dd8b611b5227fc6eb91451482332c7978fc918c640e47568707095a2f448608aef22ba40148018d53184e128472c8ce9237e2f728e9d0ff150e2bc40c08e70a35b46d46db9095234246b46db8d6d1b52227c39e91d3150e) (ReplayFast.packedGroup 6 0x375c8c48d511a8a34d48e58d769aff35b46ce8d34a3eb36a4827906f1ada351469a91f51a6a2bbc5b391e91a160c5c7dd8d9ca3eb460418b8fbb1b3944e6593904f20de35146bb9117062e3eec50d80ee964f2bbc4ff889f2006062c0774d9d844a032484790fd0e5a37f2685caef16c22aac8f48bd319e2389c69c91751aee38c48b788d9222e3b4c7fd81dd01fa21940fc8c31186a30f483385d11a46359c1848267108241dc6ce8d0aa35f2bbc58d8b6121ce34f45e98cf1150e06048d7904f20de35146bb8f6d0e6a3dc488b81dd10ca2c9a8d7cc490e7a27fc73c895d0fea46ba8efd0e71a7a477c6bd4d1da2de35da8f0cb5716ce47a4667856923c243c2831d0631796455c68e50fd8d420fac6ac8e0d1ae641ec85b518197a633c47e78d771bf23cb28efccc716c22f4c6788ceb23d246246a28d771b5227fc89391df20ca445a8efd1df1786354469a50659bae0d742b890649aa32d9c8f48ceb179638c476981f90ba22d845e98cf1231235146bb8fcf1b5227fc7138d391bf22b8446c8f2d1ff630c46208c35187a354c6918d670612099c42090771b3a380a8cdcae7187a39b28efcb6117a633c467591e9231235146bb8da90e7a2aac8b890ff15da442a815cc4d232d42ee12f8e10a3ab36dc6b68da9113e375c8ea8b191bd236b467451d595ca36dc6b68da9113e426a788cccf16ae197c2b48f111aa546167698db71a822ffc1f58d591ada36a444f86e109be36cc6b9872d140a2b4a8a9c5d11b66454a872c65721c947c669890fe9e2347845ee51e9998e47a2707ce0f1a8947a68f48f111b6e35b46d48dd71786465457291f1230a475485d918523aa2dcc6db8bc315ca3c446b68dd7232a36a44c68c8f2056333c6ea8cd123de37a458c91c2a0572b946db8d6d1bae46548818de91632470a85dcd5321762dcc2568ae51b6e35b46d4889f1a822ffc1f58b8d170e333c32f88cd20561b8426f8d8d17ba36cc6a6872d0cae384c676502b9ab22f4c7e1902b23bd47be5728db71ada36a444f8dd71a8233a477383e5193e03bc56e902ea3ab46148f491f11b6e2f0c8ea8f111ada375c8ca8d4117fe0fac6ac8bd323de43040fc8d451da63f0c7e790af20f22d54339919b1aa235147e78ed315ca36dc6a08bff07d635648c08db71ada375c8ca8d4117fe0fac8e1856921fa2b7458c8bdd1b3e33b46519138a303137c6b94d519aa6021c32f8d511e5a35cc476833323c9466e7888db71ada36a44c68d4117fe0fac6eb8dd5016637a48cd8ce8a3cb382476451398cae40c28c2d1e923e236dc5e18ae51e2235b46eb91951b5235045ff83eb230a44e48f2913923d236dc5e191f1230a2d4c5728f111ada375c8ca8da9131a2e2c5c38c8f1cc2002c6dd8f9523022b946db8d6d1bae465466791031bd22c648e151819baa33441038add238547966a990bb199e197c4668e9d17ba137c6c65139a3d236dc5e191f1230a2b947888d6d1bae46546a08bff07d635646d48bd31f8607e42e88db11a8a3f3c89c8aab1b6e35045ff83eb1ab247a47e181f90ba236c46a28e6b18062f0c8f8918515ca3c446b68dd7232a36a444f898d0286323c730800b0e0e294473b8cfb18024794745918119a619446d98ce9012647ca89ccd532176477e04391df1e5a0d246808bd0a3e7221c72e5185955647547888db71a822ffc1f58d591ada47bc86081f91a8a3b4c7e18e6b230a47cc6a9865f09be35ca8c2cae51b6e3c446b68dd71b52227c4c68d4117fe0fac8c086e11b6547ce7698b531ab2333c8f08bdd0ad2137c6b951f1a3d236dc5e191d515ca3c446b68dd7232a35045ff83eb1ab236a48f891f30ba207e47e18cef16e612b48c291e923e247cc6db8bc323aa33bc5b9817f1a822ffc1f58d590ba207e47e18ed31e2235b46eb91951b5226345a48b47191e39843838f2322723b9c8818c9f175a333c8178cd11ba946166a990bb1aa33b4c6d48b8d199e197c4668bdd1aa2334432b8ced1632461289ccae51ada36a444f8d4117fe0fac6f48e1319b21cb46d989d90bfa3972881c0071b6e35b46d4889f1bae35046748ee707ca327c5698cd71d1947565728f111b6e35b46d4889f1bae4754081818b19d2384c6f451f19b6e2f0c5728f111ada375c8ca8da923e2440c89c91f523d236dc5e191f116ae440c89c8ae51e2235b46eb919519aa36a444f898d1a822ffc1f58b8b170e323c730800b0e0e29446dd8f951afe3e3c6ad8eeb155636dc6b68da90e7a43cc76981f90ba236c46a28fcf199643bc87f4eeb9baa3a2c6688cd3040e40e456e8bad18fe319c63180ef0ac62efc6768cd90e5a335c283880f1dd6364474688e30a163b328facd5321762aac7888db71ada36a439e8d4117fe0fac66788cd1d3a2f7476981f90ba236c46a28fcf1cd6332c88590fe9d3b2d5c5c68b871346387c2568d4ca1e72d5c66791e11e2236dc6b68da9131a35045ff83eb1c622f74068895b01ee43cc6f78fc718c6334c81c8e9d0826238c5df5139955636dc6b68da90e7a43046a28fcf199643bc87f51df98063564043865f119a3cb47e28bdd191a0ccc6ec50fd97a626ac2b491e31e5947be6db85d11b6235147e78f111ada36a44ff8dd71c4e34e47068bd31bea47bc57090fd23aa460c8ef83bd1862309461e90af20f2348c6b38f2d227219cc13388411df6))))) (q (q (q (ReplayFast.packedGroup 6 0x4241338eb504ea366c701917f21fd482e8f48eeb22860c7490391e923be48145b68d2b21e62a748938ae1189243fc8f68a850daa1cd451091f71ee2401488a9002a41331547a051319b5244c467651159846040c0878e41166e3712903d207198e44528bed1e919a2157c79f8c1121e1481e8f48eeb2286481c8f491271bae45f48f48eeb063a450a8bed17d1a69481e6b6831d1a6944568f491df240a2db469590f321ce34f46d2912723da1cf46d48d831af548168f491df20f235148b98d3523d2449c87990e71a7a36948ef90791a8a44fc39e9145152e3f246659205198e47b2902d1e91dd60c748a150f3a1ce34f46d291e923be45145208bd3215e34c46a29173237e43cc69a920521ce34f46d28bd323be42bc6a2913f13fe3bac8f49173237e43cc69a91151caa450c8938ae1228a29043398b5520ea460c8028fcb186230d461e8bfd164e352a902d0ff198e351489f889f13fe1cf48f4912715c2439c69e8d7b20ea400c0c5895d17f52c9e13391ff908233e25fdc0ef15b239e2879ccc721e5450e35083eb1ab23f0c5ec9142a1e72f4c8ef90af228a29046988d131dd647a48798b6d22862fec8f48eeb17a6477c8578d1321e62db48a18d45227e1eac8738d3d22b62bdc57d8d7b17d621648474bfb863a43fa5f5c7ff0e5a2faa879cd45227e27fc8738d3d21e635ea775d1df23d2449c8738d3d17a636947758bfb1dd647a489391ff16361f6c3018b2697f744fc6a290af20f2331c4f190e71a7a369489f8d451f9e4414827851124022db44f18a8d23d22f4c5c68b8709ae3dc47c18f3f0cda30b460a8c11181237bc6ea90f11e5a334c1728ccf1af20cb46a78bfb19ca198c6538cfb1d51480e8f690ff15da47da900ca8d15c240148018c27184a040c7248efd1b8a353e58f8f16a3ef1cd45108f7123ee3cfa8ffc9ff1dd6439c69e8da523be47a48938e271a722f4c57091ff153a446c8bd8bcf182a309460490051cda41148c9857120ce35147e790791e5a2db464a8bcb21e238c472c812d1da612b40fc8d4f0ba23a8441c8d22a3ff47a48738d3d23be2f4c8578d45237e35ea8fed14514822f4c4d585691f96396487851fb950e39c2552caa522b544565e991df215e351468991e9224e1a841f58d59228a41cc7e49115222d3bae6638eeaa3f33dc477f51f7984a4012879d1df23d2449c35083eb1ab245148398fc921e6445a8c8c6bb21f93bae8738d3d1b4a477c8f4912717a63bac8c8913f1a8a42bc54690e71a7a36946c18aef163636448fb83171f76286c07751f7951a360c2888aef23ea400c61281031dfe36ac3138baf19c93b363138a8d184e30946908efe9b23360c5778c491ee23ddc8fa900301de308c4758f78a3233bac8ef91e9224e2f4c8c891e921ce34f46d28d9123be2db4695889f224e2bbc7668d9d21fd464669a8d6d22e6375c6a29191215d3b368f4873d224e2bbc5438e70a0c72db48314d91913e27fc8f4912715de2c6c8ef8c490d420fac6ac914517a641cc83c8d4521e6445c801900501de3f2461188eb1a262a3478450f383ba21948ce4eeba1ce34f47758da91af546be3ca8c111e7d418e82a91589dd73bac8738d3d23d2418c8d791bf1af5418e8f4912715c2477c7758b6d1a561cf487f8a871ce1466e4298e46a37f33ac8c451afa3d2449c8ef8bd31a8a42bc8d78b6d23d245ec8788ae113fe439c69e91bf233635ea8d7cbc31a69466e5b691e91a8a41545e58e311da607e42e88fcf1c4e34e45e98dd719da2ebc674919b1cda359c6208c35187e354c6918f2d0e5220e44208e591c8e41be6a784ac9f1f2a948ac4d2ba28a29046989101153a34aa884cbd31f9e42bc66591669dd7439c69e91df23d21a841f58d5920e641e46a291891af547b687f8aed2279477e8f4912723be47b46638eeb0fb647a45b3914316c22aac8738d3d17a633c48848f8f209e41bc6a28d771542445c09b8f511ea637346a886e1211d47b666390e71a7a36948f4912723be3bac5b3914316ae2b845b08bd319e247b48f4912723be3bac5b3914316ae2b8444f91af1ada34d43e391cb04fa3ab4631831d20c547b66d4904f20de35b46a28d351aee1f1c6c19117062e3eec8e5827d1d5a318c18e90629aa30aec39680a317d5342e4458d789b0714440ee88651b05472e5b391430f8e2d5c5c58b87040e246c42c8add21fa423c3968a05090946be4ff90e71a7a36945b08aab23d22f4c6788ceb1bae46bc8c48d451aee46048e58d0b1a693bae66390e71a7a3bac6a891e91556439c69e89ff1af641d467591ec9dd736a46bd4f8f96c22f4c67890e71a7a2d9c5559109209e41bc6a28d77222e0c5c70e91e922e243bc87f5109a3d227fc4c691171cd644246a251eda22e46248f64d51a3d22d9c8a18b61155635fc6d491af17860c7469a4d7fa1ce35ec69e51af8e7a47a48b890ff15c22f4c6788ceb231235148858d76a2871a841f58d591c1a3f0c601907b2285477e8f49127235e477a8fac51115de401473681dd1b0544e60ee88651b89418e8f48aab22e243fc5b08b67224e1a841f58d5920c546be6638aef16362d848738d3d17a633c48d787db227146be8f48aab22e246bc87f8aef21ce34f46d28b6116ce47d444f89ff23d22aac8b891af21fe2bbc5b38d7f23d22aac8b891af21fe2d845e98cf119d6) (ReplayFast.packedGroup 6 0x1cf454391e921ce34f47358d45237e35ec5788e709cd72d5c39e91e921e62f4c6788e271f9e35dc8b78e6b1ace322c73087071582177481c4ac196ce47a45e98c6718c643c479680f7158142ae8f4911d21fe2b8c543916721ce34f46d28bd319e242ac39e86d50e6a28846d4904f227e3d447bb8f351a8a35dc5508d7b1636342c6e28e1323f64572855cae31ce1473e8f4911d21fe45145e990791a8a44fc39e91cf1eda42a28fdc72d1b01342e28c83e501dd3dc62b490f09e0f3c1c6f9515d8d222c7c12551a7a34e34e27c7cb671f1d459e6639166a327334420989a319da43c4898cb192261459e8738d3d1b4a47a45e9916716da2d8469590ff232645747b8873d0daa36a489f8f511ada351469a90af153637346714f71a2ce47a45b68b611a5643fc8848d45154a480c5718f7099c73d4c8738d3d10b2246c6bd908f21fa1ffc39685cb19c545768c9916721ce34f46d2915d1a16459a8aecda91ada457469a5193a3d2459c5b68b611a5643fc8c990e71a7a36948798bd3228605e454391fb1b5244fc6b68d45215e442439a8a2100b246bc7d590f11a6a44fc6a28fcf0a2243cc5c68b872156467466888bd1e7e33946168b1f1a4146766a684ad1b763fd28fdd1e916da2d8469590ff22862b8c39e91faa2cf47a45e98cf1223a43fc5719167233a47a488e90ff15c6477c8738d3d1b4a2f4c6788b271b5244fc6a290791aee2d5c3e391191afe47b48dd51679a6a35b48b98da91a8a1cf48858d76a3db3ddc39a519da3be47a488e90ff232646748f4911d21fe439c69e8da517a633c45938da9227e351483c8d77223235ec39a8af116363ddc2b18b0701dd467669a8a871ada36a439e8bc315e239c28efd1e9223a43fc8a18a8715c6464c8738d3d1b4a2f4c67891df1b5244fc6a28d771eda35ec39a8b1b1eee286c0775193998e47a48c98b6d16c234ac87f8aad21ce34f46d28bd3233a36a489f8d6d1a8a34d48578a9b23da45748b386d51ea23d4c7aa8dcd10b235ec84787ff0e5a2fac6718b3d05e2402a8f6d19316da47a48738d3d233a413c5e58e311da607e42e88b611a5643fc5e98da5227e35148578a8515e63f3c6d48d6d1a6a14448798e271a722e345c3914323da2b8c0bc86d5144201647fa8f4b1f561c1c5288cfb180246bc87890ab1a9a334445e8f3f19ca30a460a8c1d184a302458f8ea91e5a390463c8ea11c6a07bc0878caf240d2b2e23f9032a2fb2a748ad515da3d22db45b08d2b21fe2f4c89f8d45215e2a147e78511171a2e1c8ae8a2100b245f48d78fab21e242ac6a6811119f61ce47518939097a2b2c6e8515d96c244fc6a29108a40f3a4469150ab999e1ca410690ab1be546768f4919316da2d8469590ff0e7a2b8c8848d45154a480c7b8ce71150608742c98d32a4072a9c8ad4d0ba3d22db45b08d2b21fe2a1c39e90e71a7a2f4c89e90af1a8a46fc6bd8af11ce144f639e90ff15c644f28f6d1e923262db45b08d2b21fe450c5718a871ce1464e663919323d2447487f8bd319e247b48f4911d21fe439c69e8da517a633c45938da9209e44fc6bd8d4515e241e46bb8b570f8e446439a8a2100b23ddc7d58d0b237547b669a8d6d22e636a46a2873d1aee2f0c578910a9cd72ba48854d0b950e1f1c5ab8d451f9e47a448d90fd16ce43cc5e98e1f095a342c7968c6323b7476c5e84b27a1ce34f48f4911d21fe45145e9873d164e227c39e90e71a7a47a488e90ff15562d5c3e391191cd635148df8d7b15e246ec5438e70964f41e46a291bf1af62bc489e8d1322163f228ddd0f323d246ec8e55119955647a488e90ff22de35148775193998e47a488e90ff15c6450c54390f321ce34f46d28bd319e2477c2888da9209e44fc6b68d451a6a3f3c83c8d7716ce2aac5508f6d02361b5439a8a2100b238747a88f771e6a3cec7d58d7b163640446c0872d090a335c1b08df3191e39845288d5b1e0e0c2426487291e5a43f48c990f09e0f43cc64791e916ce2f2c7188ed303f217447138d391c023a3464f8bbf0212238c6918d790fce070c03e8f06a023092c2f08b3105664042685d1e9171a2e1c8c990f11a9a333c1298d0b1c51464e5508a9f130e30343ea8f3d22c6087288ed145199644748b851df8e7a47a48a191cf22e243fc5438f6d1cd635148b98d35113e1cf48f49143228a439c69e8bd322e243fc5438ae31cf23db43ff85171f9239ac6898d4516ce46fc8478a271af637f487e520595ea2bec1254eeb9846308478451cfa28a2a5c8e79166a1e7331c87983171f7627fc6d491e91dd6450c90291df2326351483c911916da439c69e86e109be35ec84790fd0e5a281456950f3a3d23bac8a1920516aa477c8c98d4520f219cc88c90f3153a2db45e58e311da607e42e88fcf224e2b847138d3917a6460c8028f2d186230d461e8d23164e359a902ccc721e6464c6a28fcf199643fc5429119240a2a748f4912715c247b490186d50e6a02cc7b89137a26e371288cd20523d241d48935193a40a43cc54e90e71a7a36948f4912715c244fc8c989ff200a400c6138c25020644648ce5205a1e62a748f4912715c2477c7138d3917a648145b6915b1a562f2c6a28e311f9e3b4c0fc85d1240e4574663920aa2bb34d46b68da91bae27fc8ae9183200a400c6a98f2d186230d461e8cb90206348c6b38ce91072)) (q (ReplayFast.packedGroup 6 0x3ebc8ae8f7d0fc6463a805ce571cfa15048ddc835043947b673090f2a2eb32345a9848f04be423476451d795ca45046f9918b1c76473a735ce591d1a327c7f251bd97a243ca783c9bf1eb145de8738d3d1b4a348489f8d4520f22f4c6788d771b5235b482785111a6a47a45b38bcb1c623b4c0fc85d115422a7c6a28fcf22ce439c69e8da517a60c740648d7b21fa2b9484389a9010a3eec7d58e39234e1c1c67d917722ce47a45b38bcb1c623b4c0fc85d1234e29446ad800b1f42366c7048707044a427405180c921fa2d4c8738d3d1b4a389c5cd8b9918c643bc81c8d671d8219c48e78f06a2ef3cb48bb8b67199e1f5420e90f1237a37ca8bbd163043a2a2c2a09176a1d32f4c6a28fcf1e5a43cc7138d391916323c64190e91be6348c7b7841d12c244aa8bbcc0b1e792c9e8cc8b1b113e2b9450d80ee9a4347a469090791a8a46fc35083eb1ab241cc593889f21ce34f46d28d7b163646648c5511995be16347174d21964e47a48a28bd319e234848b78fc91aee439c69e91e9237e35ec58d8e5522ce227c4c681431b4a2f4c8c591412232002c5288e091b3630048bb90f3191e39545a990ef1a9639ac199869520ed39ae57291e921fa10ec8d651779e5a45dc8968d4a9a432c9c5e98cf11a8a34846bb4cff98862bac21d90009a5700ec6a550bb990642ea8bbd0f321ce34f46d291e9237e35ec8a08c8f22ce45dc25f8d2aa2ef439c69e8da523d246fc6bd90fd135645dc8cc4d2b91aa3faa8c5cae5143603ba7b8cb5316ce47a46318333207243f466889a31ee23a12690cd451f9e459c5a990f323d22f4c69085dd09be43f48c58f2d18c640e43838bd09a4335147e7814322ce2f4c7138d211ace34ac71391671a8a3f3c6908d67028608a48f48bd3001635c467f8a5118021c1c71391671a8a3f3c6908d6715422a7c5a98b6719aa263487991e918c6323481c8cd11cd60ccc1fb9077213a333c8eb4e6b8e0e33ec0058f9f1b36382456f916723d2439c69e90fd19ce024c7358ec899ff3cb48c5915f17e633fc87e4d2b9a5647a455591751c623b4c0fc85d121e6389c69c8c8d1c22373c6924d2ba25a3cb2735ce6b1af62c6c8ef91aca34f43cc8d38e269a432d4c8798c8b1a4243cc8f48bd31c12366c8778f2d231643f425f8d2b20bd34860058e60a25738a461c837d22563a228c5c9ab231544665728d4521e639846188c8b19062ff46a58971007638ba593cd8523d22c9c83c8d4522e634d48df889f22ce439c69e8d7b210f2b9435083eb1ab203246ce90fd210e2f62593d1e921ce34f45938d4522e646fc69a8d7b23d2459c5b3889f15ca3672593caab23d22f4c6788fcf1aee45d47188ed303f217448f4916f22ce2d9c44f90e71a7a2c9c005870714a238246cd8d711802446467d91e922de2a8454f916717a6348467d916716a6389c8778d6716ce47a473590fd15be43cc6468b67113e459c8f480c907ee12fc69a908f20ee2f0c3968695163646b407783611aa534867968d2121fa47a48b78b5316ce227c11490f31c4e03241fb84bf1a6a423c7648bc30e5a159c58d8ae5090a417c66b8d672222333c8af51199ada35ec69a8ae51b392c9e0a190f3234e389a8efd1e91c4e43bc1998d67087643f267fcccf19ae4442735cadf0286473c6a98e5921e2261c84c821d033a163480d50ab991e354a89ec0a30e9e04c46624d2196ce47a48c58ccf083a1f546a99109a37a43c2877c8411c0634ae2b38ec8a39f31143bd9000a2cf331c8b3511d999645c488e8fcf153a456c6a25167a2ce439c69e8da523d22f4c8e78b6d16c234ac87f90ef22862b8c884873d0daa1cd46d4904f227e3d447bb8d45215e2a6c6e68d7b1a4243f46a7850b213944268f491cf16da2d8469590ff15c6442473891e91a8a2a949018a83043a164c6994d4f9ea62b8c3968beb1c261f0c6e250efa3d2473c5b68b611a5643fc8b390e71a7a36948798bd3150e43bc39e86d514423dec288904f227e02446a28fcf215e278c8d78f3f21e230b460a8c091e5a36646a784ad1b763522877d1cf16c2439c69e8da521de47a48e78b6d16c234ac87f8a8721ce34f489e91bf1af62bc4738513da3d2473c5b68b611a562f4c6a2913d215d43be89f8d4522112ede7a08dc49a9f39648728df319ca28bc6a74d9996c233548738d3d1b4a43cc5c68b871a921c1c67d8f1f1cb237cc6cc8ccf1a9a3aa45db8fe69b3336646ea8a2f1b892b066078541180e3c028e7d16721ce34f46d291e9228a2f4c88e90ff239e47a488e90ff22ce439c69e8da517a633c456091e9223a459c8a28bd321de42ac8f4911d21fe39ac8b350efa0f235148df90ef23d2447487f8a870e7a439c69e8cff1af543be7e4913d1a252b066d4904f227e35146bb8d7b15e22c6c56086d50e6a3ddc8ae8563160e03ba8e7cae3239e47a48a190e71a7a36945e98cf121de2f4c678873d23be1cf4571910aa3bf35dc5718e7123d235147c78a7f150608742c98d32a1df36a4827913f1a8a35dc55090ef0daa3d447a98dcd23be2b8c8738d3d1a4235ea8efd0fd1af63544285909ca39f41e48e78d45150a44fc689873d22163f22690c7351eee1b548ae919d163237141f28a0515a5467639a8f77143603ba877cd45155643ba82ed05720b9457628c83ad1b892b06578910aa13b1a841f5909c9cd7) (ReplayFast.packedGroup 6 0x45dc4f18cd5151a33048978b1b198e2db48b390e71a7a369487991e91c4e35246cc800b0e0e14447cf8cfb19ce2b045c080c323ae43cc6908d490e0e3c7c67d800b1f4239dc6cd8dbb22ce19cc6468b6121ce34f46d28b9b1732380c7f588cb1c6e397472c8b7713b22f9c6f1902f1ba1475e6b391d71cb243c473a8c111c921c928bbd12f15ca43cc6468bd31a422d846a290af151a33045b6916721ce34f46d291e91c4e2e6c5cc8d4900161c1c6cd8fa119f636642888da91ada34d46ce89a9010a46bc71c90f11cb238dc6f99189239e359a6ccd0f31a4235243838cfb00163e846cd912f15ca32345e98b611a8a42bc5468af319822c6c6638b6d22ce47a47138b9b1732227c8bd90f11cb238dc8c48d67159210ec78482e9090946264208feaa25f331c6908b6116da43cc8b38b8523d2439c69e8bd3225e34845b08b6d22ce43cc8f490e71a7a389c69c8bd32312439c69e91e91b3246fc6bd4d999b322f4c6a28fcf1e5a45dc6908d4517a62d848578d991f9e3cb460490e71a7a446c6d48d7aa2ef45dc5e1912ca313450c0bc867316aa0c743708d7b178636a467591891a6a08a45e58d451c623f3c8578ed315322a6c0fc85d122da34845b691e919d62f2c7188ed303f217446d481432312459c33990f302f2389c69c8c8d1a92002c528837f1c12366c7348f6121de359c56f858d1b9e473c80d8d231aa632cc41c9160a2db3cb460489ab1d1245b4714912b1862311c6b38caf1a46340c6a982671f7d44be87e84df097e03248a18d7b178619cc6d48ceb231234d45e58d451f9e42bc8bd89e321e244bc7968d491d0a30145bc8b7f16fa31ea7dfca5106fe39a47b091619d6a3d9c7f7c2df02123fba896cd2116da47a45e98b611a8a42bc6d4917b21e244d4676912f19a208a460490f31c4e2e345c38d35225a359c6458e6f1a9a333c39491609b33439c69e91e91b3246fc6bd4d99a2ce366406184db16fa3efc6638d2121ce34f46a28e851b5235ea742cbd316c242bc4f1905521e635245288c01001639dc6dd8707191a2db45c291e9169226348bd911b21e230547298e9716ee20e41968ccf217e35e47428f271172329c84e91f31dcd36668738d3d23d236648df8d7a9b333efc6638d8515832f4c6908b611a8a42bc54689e315362a6482a8b6d21e6459c8f48e271a92002c7048d9b21de359c56f8ac1043a06746cc8143223630947ff4d998a22163480d8919027a3dbc79f91af0cda30546cc90f09f7f43cc6468d2116c22db48b391e917a645dc6d48ceb23123efc6a280c3215e45ec6a490f114a231946008e97041a2f0c69a4fbfa2ee2f4c6908b611a8a42bc87991671c4e2f4400587071c12366c67d90ef1ace2b7c7df5177a1ce35ec69e4fbf9a422db48f48da9028645ec8e78fbf21e1348669091e922ee450c8b390e71a7a369435083eb1ab2331c37084df213a43f48cc91e922ce45dc8a184df21fa1b8484e8cc71a4245148738d3d17a633c467e8d7b140a47848de91e123d2459c8bb914309be43f48738d3d19fa35ec50286e1213a1cb45728b67198e34846d28aa3153e2a848b79207179614447188ed303f2174487491ed0e0e30a432d8f511ea637346a84c299c2612145698ce515ba450420991eaa37b3f246bb8f2d1a8a26ac88380cd0b9639f28ccd07320f2351489f91bf113e35ec3968a0523322b4a8f0d1e922ce45dc8a184df21fa439c69e8cfd1af62814370909d0e5a331c6908da517a633c48f08c6322ee47a48b391430dc242748738d3d19fa35ec3968ae516ce137c87e8cc71a422d546d292070a2246f4383903919a2104c4d18ce521e20eb458c8c291c2547866bb8d45220e033444f8ad3228247842e58e1898533154614520781460aec39687ab0b96331267ed1e922ce45dc8a184df21fa1b8484e8cc71a422d548798bd319e22e2c5c38da919d646244c68d451f9e35dc15d8cfd23d2459c8bb91430dc242746908bd319e233ac8c48d451aee0aec6d4898d198e2d548798c63191a481c3838a5120723dc46008cd120ee333c74252079be243ca67ecf2d13563a2c7428cd11662387c676827d19f934868b391e922ee450c89ecbd319e2331c18e86e109be34d484e90fd1ada45cc5e1872d1b52375c6a28ae50f56227c6bb85cb140a44f42428ce9163237a28bbccc722ed45665b38aa722b145de8bb916721ce34f46d28d21227e351483c8b5317a633c46bb8fcf1b52413c28890f323d2389c903917719aa459c8738d3d1b4a348489f8d4520f22d4c5e98cf11aee43cc5c28b9b18c6323476084df097e45d4708800b0e0e29447048f1f20723e2c6008e691f223b246ec90771ca6159c1ac8fe50d2a285c82d8baf1772407c7d18c7117dd3b066d490e71a7a35ec58d90f3191a318c66a916716a62d9c6d2913f209e14448f48e2717362e6487e91bd00161c1c5288e091b363e8467d8f1f2072356c66885dd21de359c760843b23ae3964735805121e2333c6bc898708f6395c7428faf0fc5481e796920715422a7c8738d3d13563df2903d0fd097e0fdc6bd909d16360aec903918f00161c1c7048d9b19f63b242b3905f1ace44248af843912c245747bb918aa40f439c69e8da5228237cc8c580871eee19b47454c299f763c52884cb67199e03dc884518fa1e6323c7304f7d9af62814805885107ce))) (q (q (ReplayFast.packedGroup 6 0x43fc6658fcf1a8a36c42e881f91ae6261c7698db31ada36a43d580cd228a29045a49099177a24946628bc50a6e25fc8e051fda12a0b048608c8d16ae398438385dd207147ee690914521ce34f45e991fb202235148fe91fb202235146908db71a8235b45ff8da907d61cf46ac8db10ba207e47698c5f126e2a1c5719095236a2f0c6b9818117ee1ffc7b04c5f9b6e47ec8088d451b6217440fc8d4117fe0fac6ac8d21228a43fc6658fc901da42548da8bc31ae62c6c62f51fda37e44746d2917321fe44fc49b86590ac22a1c571873d1a6a3f2468991591f1e47f487e8d7b03022fdc3ff8a27213947f639e8a8704ca43ec6fb821c9c332fdc3ff909c9ec3289c6d951ab9b7646ac70f519d8f562494779826b198940466908bd319e23f3c6bb8ccb0ac243fa8d8c89f13fe42e407782e903163bac7fe4e0f9b6645de3ff8bf6a3f745145e991fb198e45145208bd31b6e35b46d4873d17862b948bb8cc71c1e36dc6b68bc323ba42545728d4117fe0fac6ac8da90e7a2f4c67891b1150e346c6bb8d451b6217440fc8ed31ae6289c6d987ff17ed46c66638e0f1b6e35b45e191dd212a2b9458d8d4117fe0fac6ac8da9113e375c8a28a4121fe332c7e78fc91a8a2a5c6d88d310ba207e47698d732362289c8608db32172371a8bbcf2f1e5a43fc7e48a871a3547ee88e90ff23f62a1c66390e71a7a2f4c678917721fa40448bb90fd15c62a1c6638d2121ce34f455d87cb233a34d46d28907144e42747b08d210906449c6468ae3150e439c69e8e2722de39845288c0120ee282c68d8d670e7a1cd46d48f771af62c6c396803b09093d8683c8d45227e1cf45fb50119aee35148df8da522e644fc2338d7b163648148088d4521ce34f46d2913f0e7a2b8c6638a27213a1ffc5fb51fba23e3cb47e78fc922de3512808cb271a6946765438ae31a422aec6638d6d1b521cf45fb517795c62a1c66390e71a7a2f4c678917715c62a1c69090e71a7a2a5c55087cb1a361cf436a8735144236a47a88f771e6a3cec6bd8a051636467424291fb202145de6bb8d45237e36946bd913f1636281439e889f090a459e28b8bf69c1f36dc6b68da90e7a46d47079166a25f261c2b48e56a3d32e345c380e9041a35328f1d1e31aa5459e5e98cf11f9e35dc66590ff150e2b8c68d508d930e2c7c22a841aa2eb32345a9884122ea415c708908d0016366c87750f386663762690cd2116c22db4879916721ce34f46d291e9198e44bc8bb914302f20c7437084df213a43f43968b3d1ec244fc50280cd113e2b4c8a08ff50b961c1c67d8e1922fa47f27b0ccc7225e45dc8b391e922860c74370909d09be43f459e872d15ca34845568b6121ce34f46d28bd31a8a3f3c8578a9915363d8450291df0cb602147a78fab1f5e44ac8738d3d1b4a331c897917715ca47a48b391430dc24274396831d09be43f459e8f61140a477c0428e391a422d548798e271a92002c7048d9b21de359c294901aa2573cb44d58e29225639f411a89251521477e2888e1315a6339428c8baf1b553d866908b6d23d2351482a8bcb1c623b4c0fc85d117a62d848578a9b15323f3c663912f22ee459c8a1831d0dc2427426f90fd167a19cc87981791c4e34e45cd8b990452050c7b09177225e47a48b3914315ca050c5aa8d210ce643cc7138d49001638246cd8ec921de477c6b3852920353d867968c09135633fc714912b1d12359c6578d231862099c681800b14a20dfc6cd8fa11cd23d847b390df1d6a3fbc71b4b3d8e5a2b9469a8d6d1b52375c3d5889f0b9628142428ad3163237a46748b3d167233143bb8f0ea2ef44bc6638d211caa43cc8b390e71a7a36948f48b1b22ee43f425f80c907ee427457281790e5a45ec6a29173227e34d444f848501de335c8a08ff5191e002c6cd8feb1a5545ee8b391e922ee43f489783f7213a1cb457284bf1636331c6908b6116da43cc5e990551f9e42bc546917b13c630448788dd91e5a302479f8efca2f7459c8f4917721fa44bc1fb909d0e5a2b940648b1b198e34845b68d351ada36a444f917b211e121407790f10016335c1b08d71222216946a9508fa1e6459c8f480c907ee34d48478bc30e5a2c6c57280ef090a0d848558e609bb332346a48ddf1bb130464f18a8d163630448d78efd9dfa26a48ae80eea2ef45dc89790e71a7a369489f889f140a2c6c6638ae514361212805c9ab2015421e18e9086a2ef44bc6638d2116c22f4c6a290551f9e42bc54691771e5a30246cc89e313563cfc77e849d22ba37526ccd12f15ca2f4c6908b611a8a42bc7e791771e5a30245b691e920aa2f2c7188ed303f2174454690f322ce439c69e8da51c4e2e345c381790ce636642888da91ada34d46ce89a9010a46bc79f8fab1c7243c4668862719fe33946b38c8b234e39bc1bf8d4d199e236c7148caf1ecd366669090f302f22f4c5b08d45215e302454c8a9b16da47a482a8bcb1c623b4c0fc85d1151a33047138d3917362e345c38b990452050c8bd8efb19fe43c46688d671916340c005870714a2366c7d08cfb1cd235346678e29225632bc691826721be3ad40a08e36a2ef2f4c6908b611a8a42bc8bb89e3151a41548978b1b198e459c8f48d990dc242743968ac10cb626a47bb8fbb22ba3cfc3368def185a1f0c78a8dc495832b946fe4d9997a634845b08d45215e) (ReplayFast.packedGroup 6 0x24dc2ed8ae31a6a449c8d58d7f04fa331c8e550e7a3f634848a290e71a7a2f4c8f88d21228a2f4c5a48b471b6e35048ce8db71a822ffc1f58d591ada375c8fd8d21228a2f4c67891031b6e35045ff83eb1ab235b46eb8d21228a290455f8dff1d3a37fc5ab8db71a822ffc1f58d5923f634845e98b8b170e1f1c70691451482332c7978fcf21da3512706d0ff09062f0c70691ab04fa081c48d8bad177e141c7fa87072072318c7968fcf1a8a36c42e881f9238e3b4a706cdb7178635045ff83eb1ab238346fa81f91da6246c5978d729d3b42543e582c121fe332c7978fcf18c635146d890c10ba207e47698bc3232a3a746db8d6d1bae46545728b571b5226346a08bff07d6143c78891c323aa3a0c58c8d5319a237a475691ee9d3b35cc6638e9ca2073f246bb8ccb1e5a351487f8c6321da36c457190950ba20d2c27c81f921823f0c5ab8bc3232a470c5e88b190e0e440c676519da0f2447c76d8d451a024674690914514822a5c69890ff090644c28cecfc91996344c87f8417226147c688e914321fe47c48a18d21228a439c69e8bd319e22d9c72a919d16ce34845e98aa322de120c3e58bcb1a8a449c7188fcf1da63cb40fc85d12286476c69a8d6d1b52050c6468c6316ae2d9c5718e271a722f443838a51207230047348d5b08262efc67685071786464c58c86ed1aa646dc69a8d6d1b52227c5718353140a286c24251b7a1fa1a5483b8a0b1ace373c69181091c02397c66b8c75236e406a8cecfc91aee3cb46a28c63220e45cc8df889f233a318c8a18b5715c6439c69e87c7204a246c6bd8f9521fa0d4c8e5519d9a6a0d2c27c9127191a46744d190f11be229447c58c011af64174690834b220e03347c79159140a15a472b8e7d070646ea82ed0fd20ba352c01d9020a3e341e46a29173237e47c46a290e71a7a369489f91bf22e6450c69087cb1a6a35ec8fe8d210f9634d444f873d15c6450c50283531a362b64242872d10b242728f8cfc91a262acc3ac8d351af647f48738d3d1b4a44fc39e8ae322860d4c5fb87ff10b242728b8c2dd17ed47f648d90fca043050c39e8ae3235a406c56c877717ed46765ab90390e0e37c28dbccb317dd476e6318b570f8e476a898cbd12181440e20990389d3b32346318b571b6e35045ff83eb1ada47546a9869517a23a743838dbb17ba40e48818cd1082644c46f44dff9a422aec55e8abf15422a7c6db8d4117fe0fac6ac8d6d1b521eac41381430e7a47ec7068bd31c4e300c7e181f90ba236c46a28fcf19963cb487f8ae309061f2c6fa9095191a39845288c011bfe34843e590951b6e35b46468e6114a230047c5837f0e0e318c55d8da90e7a35045ff83eb236e348455c8abb157e2a8454f873d05ba46745fb8a83043946de6d98bc306a62fdc54791b720720af45df8ced0a0e221c47c86ed17aa354c338810911c640847504dff9f8a204483b8a0b1ace2f0c6638a2717ee36cc56c8acd15061cb48d6821d03b233140be8dfea3f734848738d3d23f647f48088d4518be2aac8b891fd202235146db91fb1a4245148f88d451b6e348446080ed218233fc84a51f19f92332c87f89370bb6425467f90c0a2e345c48b991bf22b23e3c87f89371a6a35ec8f88d21150e35148738d3d1b4a44fc39e8af103022fdc8b989371a6a033450290fb043a29e48e080371cf947c648d90fc98bf34848a28bd318be34848a28a41152e15848f84c5f9f92332c689912b8cb243fa67fcd4517861f1c5ab8db10ba207e46a08bff07d6356448d8d730ee235146d885d103f23b4c6a08bff07d639548738d3d1b4a44fc06681431962330467f8d4b1916398400587071b363e5c81c8c5d18ce3fac5ee8cd722971f548a551fda3f634848a28bd319e247f488e90ff225647f488e90ff23f634848a290e71a7a2f4c6788c5f23f647f488e90ff150e439c69e91e9223a43fc6908483224e2f4c8b78b570f8e35147e78f2d191a318c81c87071cc147a683c8d45237e36946bd913f15e2060439e8d1a98bf3f246bb8f2d1a8a46fc6bd8c5f21ce34f46d2913f019a1cf48df8d7b03022bc45438b6722b23e3c5ab87c718c6409c6cf91e921e2246c87e8987140a2fdc84c8bc514f2087262fcd1315322a6c55891c1123643f2895d12b1a422f4c24187cb224e34d48a38e311da607e42e88db11a8a3f3c83c8f2d18c6323462f512b9f9235dc7968d4522e634d427c8759224e344c6468c6316ae398438385dd20713d860069098a0bb32348a28bd31416417262fcb571a42120c8938e610e0e177481c51c19a8a439c69e8da5227e1cf40c08af1150e2fdc821821d11ea216484e51fda3f634848a28bd319e247f48e091fd1b6e35048fd8d21228a2f4c6788b49168e2f0c58d818118be47f46db8bc303022bc45438d6d1b521cf468d4c5f9f9235dc7968d4518be36dc6a28af11ada375c5ab87c718c640e438391c321722f448604c5f9a263b6c20b8d0117a243028e0d09509f21f2c3ac8fc91aee344c7968d452182318c5ab8bd10e0e177481c4bbd94161a546c451fda3f634848a28a4121fe332c7978fcf1f92351454b8d3118c647f46db90ff19963f3c6a28db10ba207e47698d4117fe0fac8a28a411f922a5c6988c6323f62d5c69087c7204e367c8f48bdd17862aec55f8aa1153e331c48d88591b6e35045ff83eb1ab2)) (q (ReplayFast.packedGroup 6 0x483c66f9024a41f046c2b08d5d15be3f8c87d90b1033a06a484889191ede368c7ab873512c235cc885851d1c5148366368bab1f453bd654b8db11a8a3f3c8254cdf8e6a3dbc56f8b0ca38f2a6c550906da0da414a830cd0f1abe37d28bfd17f19e235648308c431ab22a7c54b8b7912323dbc7a58d5f0ba236c46a290af16c6432c00590bb1a4614f43f38971179a3a4460e91c719be2aec5888ef49fdf3fbc8af4b79a162373c02d8bf91bc23164665800b1f9e42ec5fe8d44a2ff33c46218d591c4a302c6af85d122fe050c7b78dbf22be25842f28a971bf636c46678d45215e2d5c57e8d370c8e482c5ee8c67134632a45bc517f98862b7c586520b81ee246c6dc515f9aee36c46a250619aee35146af9060a317357472190a12212462c6ae8e43221242848af905aa3173f8c85889191ede2aa439a85930ac2331c6994e918fce3a428afc9191ede1cd48128aa8a21329948c98fe2a31f3f346708cf1152e2a8487d91069efb2f2468c8da32206404453551ef98ca3c9a83ecae120fa34e46428c931a4641a41de91ee9cd72a346079042a3931cb48f95133963e44ca7edc5111fb637cc5d791c899f32d4c67c4c7183d2249473e51b796362bbc3b891f51b060c5c7dd8562a2f723048bd4cf999161aec8ed8cf91a0a123c8db50c3986a430a5dccbb91e4933ce5438cf2a0b72ba46024fe5988239b480280211b893dc661b8f709e0f19447834ec18ac246927b8c8771ffd44b65768a8b181e105c8968eee98bf30d462f4d159a2a3caa6efcf6117b937060bc8dc1191a377a7fdcca51fa947e68fc8ffa98531bbc74651ed815e39fa68acd151f9943a66058eee962b2c545e251ab95c246aa903ca3312ce3ca28decd231a71371e58d8ae51b8d4766571810723b147868088a6a9c772b9474e50eb96362bac21d90eb1c7640025bfcb7f1b9d33f648c8f8122ba177c0775199a02229aa8f9cb1b0c0603ba63dcc8b23b6341482e4b7f9e7a04f25bccead095a3a9a602cc43161945de571810722ed468e24191a29d0b2b8c46c8fbf89063fea8b0cda3220544b639e8a8d225945b639e8c0f151a19645718eef225b3bec4428e70a2372a1c1328d1aa3af32346f84ac19b7e27fc67490b91ca13db62418f6c9cdf374444f918d0a1e3662854c85d234e39c48858a852151459e571856315a62b648b3510da21a36ca8d3c7cb0eb242a26cecdd1113e1b948c68d9994362b4a847cc37211d42ae56f81431d3944460ce858d20352fae663850b1af62fac6d951eb88fe47aa847c9711c5d3bf612382c11a5930463e587591e8545c657191709c1f2b8c663850b1c1d4266294858d203538967128ed3213238c25fdcae3198e142c6bd8db30ffe1cb45fd51319a4634947ae8ddb226134ae0768083215145ee7e489a71a25411674489931d9d317e1de8c5f208929e61d98eeea1331a841f58d5921322f2c5b78b7114d6404453c8d5f0ba13fbe6af85d0a02340445378d16a13341346a28db11abe174253cccf114f22a7454b8db1179635145b68d7694f329e45e58aa323d336c48e0cd4520a529e65b38d47215d33fe87d90c716d62da467f50fb96ca2d8c67fd01114d547f630587791c3a473287bc73d13fe43da810ccc710b2383a829d05319e146ee04a8beaa3cf479c6f5505d94a2384287ac67521e940965718a830236158475b51a395c62a0c8d14a9198720df47674f4f8e5a477a8c9d0b11ede1cd456f9178a36f29447084b038e7a08a47778e939ce20ecc7444ebf98ba417a8edcc8b23b530be0878e409ee7305c44c8fb11e763cc47b9900f166a2cc459b8c2f1c8219543e282e91d7e234c4b28e929d7f405c75f8b031d29299657186591512305c6048af3188629946e7813d1ede3cc479f8f3d0e6a258475b91cd1d121fd444c91b71c8129966218ae30cb22a245328c09152e464c75b87771ffe24647b78f4f12c22a428dbcb05202d464e6048a970daa01647a78fab152142c656f8c432161433e61c837d219d476e8ed905e9fdb3fb48edc2fd1fd144c65f78d69013e408a548ce891d9e264c54851ef81fa3ff28e1cea7114e3aba788cc390a7a3b3a74ccd711d312cbe5ab8c67134640e28e3cc431b9e14f47b789611d9d2efe0a190009c4b368c7128d191792440c8088a6aa1db3b247048c8d001638427edcce5004237ca8f2d1e5001538ae5d586471c553eb65828b37060a1b9480b8fad1fb547365428ae31d6e39c43fa885d181e305c5798f3b1e7e47347208e0d966e403a8ceca971b46467274ec5290076406a6ffc85d2215306e60991cc9bbf377c729503b983640ea848d091220d440e67890911f99467668a8ce0a3e30e0c77751cb98ca083474b51cd87063cf276ec1230bfa35fc0ef8edca2e31ffc8b851c9831a36aa8d5cc352089451660a8c651dde0e0c7324d7f86023a8a883cfcd17b547fe64891fe98bf1c847fe5011a142345a721d0a11c85439e68a907ca3f734848fd90e72022317c6a29107113e35fc8738c5f16ce2ffc1f58d5920223514883889f23f634848a28b8b170e36dc6d885d103f23b4c7e18b5723562d9c5ff83eb1ab236dc6d885d103f23f0c7698d2101da42548e48bc2a3573f2466590ff126e176c571909521821f1c8d5827d1786081c663891b10b22b746b98db30e5a47326bfd11d228645cc8df90ff16ae) (q (ReplayFast.packedGroup 6 0x35047128da5225217945d98bb11b6217446bd8f1914e62c6c8a78a051c463d6489184c90b4a3c028a7cd3d1a8238948948d7b1b62174478c8a7316362b946af8da51f6a227c2f28bb31762453c8c68db9198e12143968225178d3c067808db89eb334f489486b31af5453e69e91291af629cc58d8ae51f6a227c50d87cc9a1b182469dc3031c1540de44f8b1923f9315e62b8b171122045481b4f199a7a350471291291af636c42e88d5f1b4a3ed444f85e517662ec4370831d09be2f1c6dc8e23231a3be65028ef89d7f32447f54bd9a2ca35ca7c4cd3d225235ec7c48d3d1a8238946d285e517b22ecc5d8831d09be1b846dc8ebf1ae628147374ebf9a7a2ec45d98da5231a3ed444f8b7116de2f1c77c8a051c4617446d88d45165e29bc68b8a6a9eab1aec7f54f019a7a2ec45d98da5231a2b947da889f1abe29cc6ba86032266342c8894f899a7a350471291291af62b946d28fb5113e1eac2f28bd917662ec450d8f8916162c247808d3d225235ec7c48a051eaa03246638ebe9e0336e4780918d23e63f0c66383f71c262f1c6728ce90f863c644ae8cc49eab34f47aa91291af6369469d8d0d229e37d40648e22a29f2ecc5d8914e9f1334f46a08e25225235ec50d8ae51eaa36947da889f0bca34ec5d98bb1198e2b4c8c68db91a1a121458d8b1914e633946fa886519d134365c88b8f214234347514f559a7a44a46bd8da51f6a227c5d98bb122463d5458c8ce519d2331c6d6505d8c120f943e64f558d663ed444f8bb31762286c57291fd0f9a33943048ce8974f397c5d38e8c9ee72bac8004f0197b23c04301850f1b4d3a4e7fb83a71fd13de60b091829e032ecc5d8918d1d7f2b9450d8fb5113e2f6456980ef140a2c6c6d34b2f99e22db45b391249f6b34f45d98bb11ba2369277cc6750d9a2b4a6e3c8e11b8d42866478e60a3fb2b94376909a9c0b328439490dd1c531c647464f8d9f1a367c69f8d4c9c873574721507b99e2418469c8fcca203440487f4e3f9b1635b42f250cf95422a7c3f38f11183a302c8678e3ea1232d545a98fc3233b46746d190909b872f2468c8a6b2022368c8814d6f991640e43838df09a7b38cc69e8e251ade370a873cb6d1bda2d9c8514e67948237b672a8dec9c6738cc7188ed31cce41ec8734a6f94da29a45378fe29eeb42046ac8d5d1c863dd47148e051c523dd48408d5919c234e48308d591aba390c8fe8ce11aba42845558d591abe174469c8a8318163be46878db11f6a368c6b38ed31ae6322c1c18bdd165e1c1c73051fda3fa35646af85d119c234e46d88ebf1acd38167f190fb1c0a33846af8d390ba241846708d391b623afc6b35045979234648f051fd9872357c2e88ce11a722a0c6058c1715c6343c6d88da31a8a35cc6bb8bdb15e619648fe8e8913561f548228f3d1de2301c510839d1e023adc80787f5166e3de2822cc0b187219648fe8e89135641147678af315062b8c7498735144201647b98f3e9d272a0c6058e929c533dd46ae8e4315c642046ac8a970ac2046c7148a971eea35748408d591abe3d546ae8e431816158481280591f563c446ac8d5f0ba236c454b905d1aba43ea82ed1071a72359c6918d251916099c82e8f891a0a317482f4f559bea43ec8484e299fc643ec0d49091220e357c6fa8da31a7217446b98db11ace3afc3f38a431c5210e43058f4b1eaa3d5c7ac8e1d124a13b45a18dff201938a67888e29183a433c35b8e1d1f8214748854ebf9916348c692826720ba3e246828ebe9eeb357472190811ab23dd45488f75210235646708d3920c235646af85d11aba390c5418c0b18f6357487d4c7b98f63fbc8ce8ed3241619645418ae31c1e2bcc61c8c0b19821cd451080591e623cfc7d58ecf208a3a247b980d115fa405a905cf3d1442383a7f7cfef17b52a467f190fb19c2357c69c85d11c0a31ec8304e058b262b8c7f78bdb0cb230247028a911f5601627ded0171f7a0e7263dcce11a7236c463d8d66a2bf3f542a24f759aba390c57190811ab22a5c2b0811b1eea35747218e2522be3b4c5418c0b204a288479e873d1b7e179402c8fab1e621b547a98f511b5215846608d5d1b862bf480b8dcd1ade482c7148ac517d53dd67f190fb035242448838d5f1bea34e42e88db11ace31ec61c87e714863dd421c8f4b1eae2c445e64f759c523c4460e8e910d6e3dd4782875b01f13c1670e8fc100863c14760910b07fa2b342cf84b703b22d048064c7b9a4634941338c7aa2bf2f2468c901114d542066ac90811ab2457c6ac8f7d1da6463c69c918b20c2471c8bf515f9e56357c2e890f922be3cb46ae90a11ab2357c2e88ef4a10342046ac910919e22dfc6ac8cf1180a33c46ac8e2522c23f346af8ed31ae634e42e890f9241e457a602cfef22062a5c8e38c05123204f47b7873512c2357c2e88db11a8a42bc5b28b6314d6368c6b98a9f15be29c487c82f5033a06a47ab8ccb1c421584885851d22c5301656f8c0496ff418469c8fcca1033cac6af85d121f23fbc7968d5d21422a5c825520f9816310c54b8d1316ae483c0a18919027a3dbc6df8f4b12c217946fd8ccf0faa26ac5ee8db918ce268c81390391b3e1c1c84090bb1a6e348c340870b0a7a25c47488b7f183e2b6460c520f98862b7c58651099aba390c884920f21f62f6c6af85d122bd483e6ae91091886) (ReplayFast.packedGroup 6 0x1444827913f1be62f2c6a28e311f9e3b4c79681f90ba2348c59386e109be427487e8da515d61cb48ef80851c724262593ccc7228642ec3838a5119f6300472c90f1098e41dc87e912f130e15a45934f739a6a37b418e84c322863ddc84351119af636a467591bf1aa639840668bcb1a8a1c1c5288e311f9e33ec6008ed31e5a39640fc90f10ba2348c83b90fd22220c743708e33213a15a473e8e57124a0e0c6ab5111a222450a83bc4bf0d2a391c83b883920f12b068318cc71582418c6608f731a8a2efc8df8aeb1af53dce831858d1ee6369466390551e9e050c56f90009e9f36a46bd8aeb1a82246471c80851e9e2bac66390eb210e45745b74f4fa2860c743708b6f1e9e4272560d0fd01920fdc26f909d22862b045e1803b1ee52b0656f8bd3173238cc6d28ac119ae00ec6bd8da9237e050c6a28fff1c2a3f3c7c4819d1aa63cb46ab86951ec23ea48784e9997a62e245c38cd7007635ec6d491bf0286351470a8fcf1f12354c6478f2d1cc21a5474c800a95832b7c80081431c7236a40428f4f1af53dce6df8bc302863dca593cdbd1e720d1a888cadf0286410c8888d56a39347245578e27164e359c5738c3d16de47247138b271ace2b045738c3d20aa331c690831d0192450c87e90b70b1a43ac5d986db16e12b066db8ac117852c9e5578b271b6e42546d8831d019217445e181f915c247428e4cd451caa47246db8ac1178547266d2913f113e2b9c61e9173237e2efc06483f709be34d46bd909d22861f6c8e44d1d97a63f3c68e8f2c977f43f46d2858d177e44fa5b7cd351b7e050c5864b71923238e440e91391ff92c9e82a8bcb1c623b4c0fc85d11b612d9e7e48d12958336dc6b68dd721722bbc6df889f028630f401d8e2f158237a458c8b0f0f9939be5ff83eb1ab2389c5028d7303f217446d8803b1acd42de6bd8bc31b5236dc0a1906321fa16345d94aaf9a422abc5e94fa9992a3ea472c4d4b95be14a480d4e679cfa395c41a85411aad47b67188bff07d6333c184820d067e354c5ee8fc7188a31448f64d5797622cbc10e4d3d9966406a6f6c337152e211271ece39103a04f46248e3d185e3ff271fd1291c7d34ae6f68d2a97f72fec69e50a39bda428a719cd571c6543c689490f0a23f37b488f4d63a2521a846b190d51b71299e8948a669af735ec69e504fa09e34f2797ce671e5d3b5e8948ed69ecb44a47b24fc99bda3f2272ace551a953b668948ed89dcb44a47724ee9a2523ba2773d1291dcd2ed68948bb49db744a476d4d319cce34c26bcd1291af13c8e8948f229b1744a46c54fcb9cce3f2a6d2cda51a792f2e8948bca97ff44a45ff4b2f97a62a6454f905297632f4c54d8aa120a5410e5459042976730f45739000a03b311432f901d14fa39f2557c2470582414a6c9cb1b1b252db63768dc4a30f3e248c34fb5a2522ffc1f58d5923ba3f0a6a0cdb720c600ec7b94f899a422f4c04180ed20a534766908bd3134e230482951c197a634840b0808301da43048e050639caa2f4c6788e271ace352c8318d1d20f145ee6f68d2122f62f4a894cd3d225235ec69e8f891a8236dc7da91431b4a2db48fd8aaf17662ec459784df216e28147374b2f96da3e248fd8d411b6e3ed489e91429f6b331c69e8d411f1244a46db8b6d23f63ed444f8d7b165e34f46a08f89225235ec5b68b6720f235146d28db71f6a2abc5934b2fa10e34d27c4cf890ba236c46a28b2f16e229bc5b78d1714d5439e3238fd49f133e2478c90e6a1bb32a486e4e299b3638a25e0c0a317813c6669e8ded1a8238946d285e517662ec45b88b6f16da2d9c78c8db915c642b48c686e51b3a453c7da889f15b22c1c077514fa29e469c5378d1714d5453e7da873d1ce142b669e91291af53c665718f191c4642b478c8e23229e357c7da873d23b142b648d8a72a3b32a1c51391d9178d3c6669e91291af6453c7da873d06a63c648568a871ce142b66af8a730e5a21645e34f19940a0d4c7da889f0e7a121456c8e70a29f37b48a78d451e322dc45b78b6d16ce29ac79090110e0e42b48d490c0a29f2dc45978a6f16de345c5354f199caa3c646a58b71165e29bc5b78d1714d53a1e58c8e869e3334f46d28bb317623c646f6914f1f123ed40a18b7116de2db45b38a6b21ce40448068ded16de2dc45359011165e35146d885d11a823c8439c8f8921ce2ba47128fb50e7a17945c88b8f16da2d9c8548b6f16e229ac8088b2f1a8a32547ac8bfd1f6a050c6e750a99c4642a47518db8a01b416c88f4f19a2462b7c78c4c2984be3fda8afd15f1d19367669e8da517662ec46ce4f5996e22dbc79085451daa3d645ce8ca118513d663f686111c01453e69e8ded1b4a2ecc5d88b7116de2db45b3914f22463d648068c431bfe16345359011165e447c7808d449bff37b45b68b67188637fc6a28db10ba23f0488f86951686388a7e0cf891f6a050c7218ae90a52406a6ffcf891f6a050c5978e4315d214a480d500d9caa352c5b88b2f14de2dbc68b8a6a96873ed40a18adf21313d667c490e71eb239547da81431a962ba458650e7a1ce2dc45b7904714d53c066d886951c4617427accb71165e29bc5b78d1714d5453e72a8f8921ce2dc45b78a6b2022411c5978d4b15d23c666228fb502862c327c4cb711f1235145978a6f16de345c53551ef995247ba7c4cd3d1f12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35f47188bcb19ae36fc0a18d6d239247ec6468b151afa38c45e58ef119ae35b46df91ad17fe0fac4088bc3007639546ab91d31aa63ea46ef4b15a12a39bc6a28e5503ee354c34a8e6114a230046ad8e8d18fe373c750883917f93cf667791e31caa00ec5e150779b6235146b38e6f1aae07dc84a8d531ec2204470c51cfa39244ac72a803b178538667d48bdca163020c49b90b0977f47ec5b08d211692341c27c824721613bc66df873d216646b48e48ef121662b7c6638bbe9de339547e78ccb21fe2f0c0c08df6a16746b48e491fb16c234845a48d07150e2acc858cd31208d2efe6df81431ee2335c6b68bb3239247ec5ff83eb1ab22d246838bbf1a8a36c45fe81f70ba2354c0fc8c891ae642c46df873d1bed42c682390b1033a3cbc85988390d2a43048a48bd0977f36fc39e91c91f9e332c6fb90fea29329446008d5b22923a825d9d1ad239247ec5b08bd31766447483190ff177e35148578ef11b7e163470c4ef19a4247248fd8b6117a62efc6a290af15622ecc831911d21fe2ba48d68265150e163477891ad1766418c8e4911d21fe47ec5b08bd3177e3514857858d1c3214447378d3520aa2f2c7188ed303f217448f1912722562ba41328a87239e38e402c8df6a39f36942c68c8d1c4e34e48e78f711be6348c6928d49061241da778cd570a823bc479e8f6f068e2c5480d4e1995d20994543873d028642ac70c4bbf9766418c8e4911d21fe2ba48d68265150e33048fd8bbf24062a946d28c25227e1634821873d0286406c10e8a7717ed2ece5d98db122aa36dc6df81430e7a46b48e491fb16c22f4c897912b1caa16348f691c91b6e36fc897912b1caa16340a18bf31e5d47b687f8a8704ca2ba45fb90012036310c53b8e191f952ece6db8dbf02861cf48d691c923f62d846908e2717a635146b38fcf215e16346658ab31c3243fc1328ae921572fdc53b901aa25747ec5b08d2117a63f3c8578ccb22563cb2897cdb71b7e1cf48d691c923f62d846908bd3225e42ac84a8db71b7e0e340a18d6d239247ec56f858d211e2ecc5fe90c1069a321c7088a511cd230048f68d3ca25f395489751e3a3f62d846908bd31f9e42bc665841721fd364e6db8d6d1bae42e46c9512f9f9e42bc6658ab321fe099480ecdf71cd6355a855cdb71b7e03340a18d6d235a47248fd8b6117fe0fac737842f1caa16345d990c102f23234708870719f642ac2c6842f1b6e36fc06681431ada2ffc1f5901d225e478a855ce191a6243fc574912f239e478a70ccd211562410c70c4e35861235fc5bb8e46a35b2f4c8e491fb16c22ffc1f58d591a42389c8d691c91c6a36dc855803b178542ae8e48e351b6e36fc0a18d4aa35b359c72a90631f9e42bc7378db7199636c455990951b7e43fc2e8873d15c607e476990211f85386654c8a9b0439338e6db8dbf0286352a71ace3523f6447487e90ff19c638d42c690fc99c7338c56f8b611a422f4c6be8dbf22b61cf40a18d45203642bc3bb8ab3198e2fda671cce31b4a2b7c89f81432131338e6a29129a23a43fc8a191fb16c234845e98bb1215e39bc5598d35198e216484e91710e7a1b546d48f511b9a44a46714e359c6a38648d68e191b6e447487f8da515be47ec6908b9b1cde13e449b8d45218244448df913f02f23524646814314a20dfc7348c011f2242ac8478bfd107234f434a8809142e37046398d69196e159c7b9901ea35b246c69a4f7397763d9a855c03b1af5386670c803b178538666be8e190ba207e47698e31179638d448d90951ada36fc0a190ab1afa38642e881f91da638c45e591fb1c6a246c84a8d6d16c234845e98ac11aa61a547b98c4323593dce6df814315be4002855d0ab23f62b7c8478e6f1a8a2ff41a68b611a4232247b991fb15be423c7378d4517fa0d346908247010633bc74c91109ee734c487f84f9126e33bc74c9110a1572b046a94e999fea41de5288aeb9cd2300469e4e6fa3f62d846908bd31f9e42bc6658e6e9a7b20e469e5111a3f62d846908bd3235b3f2c7978e6f8eb243fa560cdbf0286385270cce3523f644045e98db11a8a34845b090af0eb22acc48d90951b7e1cf456f8e189a7b34f47504e19998e142c70c4e3597a647ec8818b6117fe0fac6ac8d211c4e34e48a18fc31b6e07e46df85d1028644046d88d451f9e42bc3ac8659082e42547968df5191a35240bc8a511cd2300471a803b178538d64088adf211e348c41c8e351a7b31cc69e8d68a3932ffc1f58e27198e47246db8dbf1ada227c6eb8ac11cde03241fb9095178646548ee8fb5180607e46d985d10e5a36c4569803b1acd39be8e48db7178647246db8dbf113e331c5728e6f235a2b0457291c91b6e36fc0a18bff07d635647138b1b1f8a3f0c0fc9110a35b286c24251118ba236c484c8d66958347246db8d6d1bae36fc44f8cc7063a137c5e190951cde465450d8ad2a39347248318ac1184e30c46128c45186e310c8888dbf178646b426f90fd15d6050c84c51ad97a6418c5608c432392309c6188c25188a30dc88891471c623b4c0fc85d11b6235147e78f2d1c4e34e46918dbf178635b48938cc72176294460091ad20ee354a8d6d1431636418c5758e6f235944468938b992222163487e80c9097e3a647195111a24e331c7138d3917a62e648889127195a34848558f731b4a331c7138d3917a6) (ReplayFast.packedGroup 6 0x2a1c0c09127192231848578cfb1f22356c5c28ab5083646846a98dcb1cb22354878898721f9468658d8ae51b7e227c8d08de919d20f9430480eea4072c6c6b68dd71b7e227c9018ef9229a3b946cd91d315ca2b046df889f17fe0fac64988d51fd6282c6638a27225612146a2872d22a636c28e9cd5323a647148da4ee5a29a480c6c28ac11ada002c8ac91d31aa623547725159a2e635148ac514d8192480a77cd2031b0a36fc44f8d6d19ae3be466b9203229a36145608d6d1bae36fc44f8c6b17fe0fac5cc8d9b1ae245448e98d53192613247f68feb221e181c5058cc7144e44ac6a28db10ba207e47698ec723f62d845608d6d23a6354c6498b1b15ca375c6df889f175e327c6748e8d07ca001c0778b7321723ed2763cdb31d8e371c7d190b9170a43028a8cd711b36335c9018ac11ada375c6df889f22e635148da90b906c2449c6a98c8b09923fac8878a0b22553be67728d5323a60d846e38a27213945668fd91e3225635248934ee58e3216dc35c8ac1192613246c48e8d0d76327c65191fb1dca2d8425e8a7f972a3a8a8dacdc7144e4272901d14d1b0a2b046b69203170a322c8d4800b0e0e29447c88d5b236a43f453f8cd7139e372c6a94a7fa36a43f43b88ac11ada480c8d4800b1cee2e148a68b1b1b0a2b946eb8dbf113e31ac5cc84851c9a33643968ce914fe2ebc47c8ec71cba0d647d151b5958235b490191a91a02245c0058f9f1cee1c1c5c2914d1b0a474c8da8d5303f217446d88d45177236148a69203170a2b046458d6d2352002c3838a511f22356c8e98d531b96335c58d8ae51b7e227c5ff83eb198e45642428d8d0e5a08946d94dcb9b362b046358b991fd2437c3038f251d8e2ebc64f8e8f1b963a325dccf1f19f62b0463591fb22563b145b081230bfa0c2472c8e5d1d461bac5dc8b94a40736145728d6d1bae2f4c8818dbf113e2ffc1f592032172371c77c91511b2635146c691e3044a36ca77cd173213a351411291e2a29b2a3c560914d15022c6c6c28ae5158236fc44f8d6d1b3631840648225198e030c53f8dc70e5a121466b83611fd6324c6a9514d801646a48a65203a24e37d48da81f89f6b2b046b691272182474c6a28d53225623545fbca0b1d7d453658d8ae5158235b46eb8bd3220636fc5ff83eb1ab2331c8d891271bea43048e9915903f235146a98d731926032446a84c9229a44aa53fcae517fe0fac6d991591b192a065b08b5323f546d65ff83eb1ab246d46b9515197fe0fac6ac8db1218217446c991509de32a1c8bb909ca2b336fc5028b1b113e286c24251dda3ba42525d8cbb11a8a36948ac8a9b1de22d846638d3121fe44fc39e8a8114fe2b8c5fb515997a62ec46a2915917fe0fac6ac8db71b6217440fc8fb51ae6480c84a8bc3236a1b8477c4fb5976235145e991591b6e36c42e881f90192137c5e18fb521293bc677891fb176235145e991591b6e137c18e86e117863be484a4ef1a3f62f4c5d88d4522b236dc6d885d103f22ffc1f58d59178646d47da8d7301924252901cbb11a8a2f4c8ac8db10ba207e418e91b49df32ffc1f58bb11a8a2f4c8ac8db71b6217440fc8ed31b6635646b98d6d1bae369489f889f232a3be28accaa1153645649018b66a2af41a46d88bcb22ad2b065608d7b1de236dc83191c9223a43fc57491ad1636060401d9147113e12148598b0f2035451e8598ef11b6e418c01d91472392447487f8ae9176643f46d291fb1c4e34e4288904f227e37cc5e58d451c62478c8958ed3224e325434a81f90ba2350461b8d230bf22baa859d1ad23923bc46db911d21fe060458d906300762ba45648da5216647ec5b08bd3028604f471c913f010a01646a28485215e2bcc72084ab17ed451e5608ef11b6e418c8e4911d21fe2ba48d681f7228e050c48c8e39209e02146bd8b1b0302158c6d68b6ca28f3bc46db906303ee31148e4911d21fe2ba48004ac19de236dc8318ac1228e2b0466b8ef11b6e33ac5e58e311da607e42e891c9237e35148f191271cde34d48958bb321fa20446469063223a43fc8fd8da902862ba48d68e271a723ea48788f611aae3dc469188390bf245247f9514783ee354a560cef11b6e33ac5e58e311da607e42e891c9237e35148f1912720c6447487f91fb225636a40a18ae9176643f47138d392002311461b8ac11a453bc65d991c923f6389c69c8d7d1b7e35b40a18ef1228e472470c90951cde395456f91c91c3242545df91fb1cde35148608ef11caa42c48888bd114a22ffc1f58d59176636c42e881f9211e35ca8a3d11d20c643f48a3915b21fe38c46a28ae91da6478c89581f9224e17448008c45186e348c560c5f9191a354c34a8aeb95d629447f950b1a3f62d846908b492162341a847cdbf028635b48478bfd0bf22bac34a8ac11aa5386670c8ef11b7e227c8d691c917fe0fac7138ce31ace39546d88fcf0ba2332c0fc90ff1da62b8c5e18b1b030212143968a271b652bae6438aea99c73bc46714e199de22ecc5ff83eb1ab2389c6b981f90ba236c46718d669de335b46df8bb3235a47245ff83eb1ab2389c66b8ef11c32473c76981f90ba236c47138d6700762f0a70ccd7321fa36340fc85d11b6235146b38e6f2256355c0fb90951ec2354c1848e18a39f35f47188bcb1de2335c6b68dbf235a47245ff83eb1c4e473c83b91c91e7a)) (q (ReplayFast.packedGroup 6 0x1f6c6a2913f113e0fdc6e3909c9afb032469a4b8d96c247ec5ff8db7198e2e3450284df21f92e365ff8db7171a43c45cc8d7d1c6636948148bff1b6e2e348788b991afa38cc44f8b87019a2d848fd8db7223a2ec46908b491f12470404d8d451f1e33e487e8e7d1cae0e0c41a8de0970f2e1c8b750298a2244fc6a29187155e318c893902919a2104c67283ad163231547a089a9170f2d848fd8db7158245d489387db14362b4a8b7cb6117a6461c7968d4522de3f22814cac1150240a468091a8971b2e645ff8d7d1c662a046db8da5171a2e1c4d18c671ade3ab489384ad155e1f6c6a68eaf1a8a333c6198ca3227e455c1c68c411d6135f65b0831d23f5447e3f585cb1cf938d65608b9b17323afc71a8e36a40721049014d2b9a422f4c695911ea40705e45aa867321d935be5408ac11346319c6b74bff9ada375c5ff83eb1ab2480c6be917b16c247ec84a917b16c247ec9018c0322f62d848fd831d22f62d848fd920315822f4c8818d6d17fe0fac6ac8fc303f217446d88d45238a354c64991b31a422f4c8bd8aab24062ffc1f58d591f8607e42e88db11a8a414c55f8abb16c247ec5408ac1220636fc44f87ab13fe38246cd90ef230237d467c8fc5140a331c6cc8225221a36cc14785cb198936666df889f1b3146ce429800b235237d468e88412365300e18e8c02a12b42548ca91d503f23b4c7e186e11b6619d48c251d596c247ec5e99103158217446d88d45230e2abc8ba8df4a38b35f46b68dd7238a331c8ea517b9afa480c6b68dd717a6440c5ff83eb1ab245ec8fd8c6122f647ec6be8d6d1bae36fc44f8d2f22f635b46eb8dbf113e440485c91e31a8a36c42e881f916e62ffc1f58d59140a246c6b94b7396e62b946df889f1bd22c64663856296e733a41f28cc715a544066be917b220247ec5608c8b02f238445b9870714a213640b88c011f16246c8f384bd16ee3b9c5d6847f207e236c63f8ea09f172b0464591fb02f238440058f971b3605c426c870717362e6448d8c5d1f16415c82f8feb1702159c71b9173097a47ac7734f8b9582322c8fd81791c2229447c5800b1f2e366c3838b8518d62e6c5cc8c5d20ae417c7f585670c0e38dc7d18bad176a12f45c9510197a6440c6908df5218233bc0fc8d45220242bc5598ed315ca36fc39e8bff07d64082697d0951cde2efc85891951a8a44446d890c11a92174400581f91b3634bc66391dc98c33f0c0fc85d11b62351473791e3225642546fa8d49170a002c3838a511a0231847c88d5b122e331c89e8f9f1cee2b048958c911b9623545dc513d9aa647148ea4d2f95822ffc1f58d5919ae281475f9159941635ca8f3cac1191605e4708800b1b362e6c5cc8d7f061238dc7f58fe903be159c8f351739582322c7088a511f162e4e8f38d7f109a2e4a8bdd20315822f4c5ff83eb1ab22d245a3917b1afa480c6b68dbf113e2ffc1f58d5922e6300c7e181f922b242540648fc5140a34bc6768b19221945ee83c8ed91db63c8c6a28d051a0229546d885d103f23f0c5aa90ef223e45ec8d490c0a21b2b946638225221945662e88db11a8a2b046b68dd717a6440c6df889f232a461c5578c911bea340c0058d9b2312331c66b91dd94362b4a8b9cd7d22e619cc6be8d6d1bae47748ca831d212947765608c9116aa210476480111a0a462466b8dbf113e286c6638ad2a2e745cc18e9095230e35146d885d103f2331c8c25187a30e2f4a8b9cd7d1ada375c8ca831d212935f69018ae5158235b46eb8dbf13fe35f47138d3922e62f2c8a18d451c623b4c0fc85d123ba449c85c91e31a3a2d548ac91731a8a477489391e32406450c5578b612279456683c867323fe099c8618d22a3bb45cc6a29203228647748b98d452406450c6be8bcb223a36fc39e8d6d1a422f4c8ac8ac1191645cc6a28fcf2406450c5e98b55167a2b048b98d451f9e480c5e991751e5a3e245b0913d22852cf683c8cc71a06002c7048d9b063a43bc3708f2d213a3e2459e5159a3f6456487f912b16c2331c38390af19f62bcc5588ab31bee355c60b91451dde43441c18b1921e2439467651dda1fa47748b98d451bb2137c89551dda3f633e483c4dd99c4e34e46be8bcb1c623b4c0fc85d11582322c0bc8e110016366c7f682671a4635b46eb8dbf071a282c6ec8ebf21e2335c46a8d53187631448e2844d1d29480e5728d6d1bae36fc0668ac11a422f4c90191dd22e635147e78ef92362354c66391a1215e414c55e91d3224e45d47968cf921fa273c20e8e6699f32b046458b530d7633e41d3856723ca38428e9cdbf13fe42e455ccc411ff946c677c920323ba45cc6a28ee521fa1dc490191dd1ada2b048b98d451df23b9487e8fcf16362b946eb8dbf113e35f46908bd323622aac8298abb1572474c6b68dd71b7e227c85c8a050ac5474e893917523a63cb40058f8922ca39dc5028b3d1aae1214726909d19b209ac67480931cba3bcc4039152a3632b046498ef9240647748b98d4516362b946b68dd71b7e34845e99079215e2acc8d891271a06002c6cd914d21fa23547aa515389da35e28e9d1a915813b965608c9311aa1aec6c48feb0d2a366c68e800b2352449a8a6cb1b15ca227c5028a1b09093be690191dd22e6351488e8b1b1b0a35b46eb8dbf08ce2b046908bd323f6456487f91e322562d84005870714a2) (ReplayFast.packedGroup 6 0x2f4c5cc91fb158244ac64891bf1a8a2ffc5e18db7171a2e245cd8b8b17322104049822507ee34d45579029224e41e4597817900161c1c8768d9b1cee3e8467d8f1f1702380c8c488cb1c6e396c72c89d916ee2f9c5da8de3207d47ee8fd8e6f21fe2d8471990af198e289c80e90fca25746fc6a28bff178636dc5cc912b230e38cc84e91bf1a8a2ffc6bd8da917a63f3c7969143178636dc5608d1d224e322c69091a90016366c6ab8b9917fe2f0c8df8d45230e38cc5e98fcf1e5a44ac6bd8ceb1b6e2f2c7188ed303f217446d491431582389c69c8cb304ce348c8f18dc9019243f48b28f8e9aaf3fb487e91651aae3fa466b80cd18e220c41e091b8a13b089484e4f8f9aae0df48dc51e397fe2f0c5cc91bf1a8a461c7198225225546e65ff8d7b1b52274c8dc501d9a422acc39e901d228545d65288d5b1d193d6e1e08f5aa32331040c68e509f973cb454c8a9f1f962d847e450df990a437a8a1cb8d17fe450c5e18db69ba711546e94b8d971a2ffc560831d178646fc6db8d351a8a2abc8c39127232245d483c4b8d971a35148dfcbff178635ec6db91be971b2ffc5cc8e6f171a478c5ff8f8f225647ec6a4800b14a234046cd8fa11802245c48d8e3517fe3b745e18db69dbb44ac8fd8d491a0205e448b8edd12363f3c66590ff17fe43f484e8d891a422d845e990af15661cf48b84d899b5235ea7c7d127178636da5c6cbc31c652ffe5ff8d8517192ffe5c68bff1b6e3e3c69a8d89171a2ffc7c78d351b6e331c88e915721fe36948948d45227e1cf444f8bb1123643f26c4c85921392ec63968ae5140a45c456c8484a2532ffc6db8b8d1f1e34d448d912921f9455e5c68bff1f1e0c7469a4b2f9582322c0bc8e10971b331c50d8bff1b6e2e345978d2117a6455c6a290af15662ec28abcbff1b6e450c58d8ae515823e3c69a911d1b4a44fc233889f090a03bc66b8a0506c243f48ab8c930992362435d91fb21fe2a1c8ad4b2f97a62a6454f8b2f1a263f245528d4497632ffc6db914316362b945c6911d1b4a2ec45608d2117a62d24683920517fe36dc8a18b1b15ca2b046d28cad23f645dc2428dfd21fa45f4505912b1a8a44fc233915aa2fb1acc66b8cad17fe3e3c69a8db71b4a2b04690917d1962176c89591271a8a322c8ab84c91b1148168239205090a227c32d89a9010a177c89f8f511e6a3ebc6a28fcf215e2ad420d824b1b02415442086bb1e5a43f42a08e670b96355c41883c113a63e1a82acbb115ca2ffc6db914316362d2488e8d07208e4814242865b1ea226a479a8d21171a2f4c6d2889f227e35148578ab50496360420d90791f9e02147d78f8f1a6a032487e85411cce172c6ab83c113a641547db88311e5948165ff8f8f1a6a36dc50280c921f9456e902915aa2ef32b48fd8aad1762348444f865b1352177c7dd904f1ea23cd47bd8ef722ee2ad46c0824aa0ab2ffc6db9055179638c476981f90ba234845c68bd3215e2ad45a4911d1a0e411c57291431f1e34d45608e271a7232c464880c921fa28146fe865b1352177c7ad8f351efe3e0c66d8e751bda43c489c91cb21860d246918fa7069a099c41c8eb4a2fb47ec5ff8f8f1a6a2e346db8da51582335c359917d1a8a44ac648919ea2fb2b045e9917d22ae3f2c6498bbc9f1f2b045ff8db71f1e2efc89390b122223afc5ff8db71f1e2efc89390b1222247ec6a4870719f636947378d45227e227c066873d1582322c5528d21223a43fc1a58bb11692371c56c8a1b15a645044378e5921e22ef487e8df71cae0e0c6f04dc797fe36dc7c78da51cde351489f889f1a42447487f834b15e2286c2424bbd958223545de4ebf940a3afc50590fc9f1f2b0466a8b8d17fe36dc6d28d2117a62b947c78b8d17fe36dc6d28bd3227e03346e38d2b1b8e2ffc6db8e5d17fe36dc6be90fd0a1e371c8058da5227e227c5608b8d16922d1c3968ad320ea449c8d492031db53976370909c9a5734ac8be8fcb1cba348404d8db7140a1b8488f909c9cbb137c87e4f8f9a8a415483c90af230e2abc55a8c911082449c8c891431d7e19cc0bc8d031636180c876800b0e0e29445c08d9b1cee3e7c7d08c012312380c4658f8f1e3e33ec5ff8db722862e3483c8da517362e646608ce71c6e397472c914d16ee27645f38de3207e37427c7d0fd07ee43cc42788d5213a43c47239141065a158c6bc8fbb12b622e4843c2d51d0546469018ac09db7340476d4d7d89be371a805cdb7140a137c87e4dc79b4a44fc44f8ae517fe36dc8a18b1b0c06371c5ff8db72286180c58d8da5227e227c5728ac12016210475f8d7ca0172b046458da5227e2e345ff8db717a634ac8be8aa51a063f2c0058d9b2016335c50291911fd5402e6db91430c062c6c44f80cd15ca2ec4242900b0e5a43f41fb909c9b8f449c3ed85631b8e281484e83f721f935f650d84849d7f2b0466b8ebf1b36002c8d44b8d97fe36dc6d28bb115822d848fd8b8d22862b9458d8d7d210e180c8148d45227e3e3c066889f0ac641d4893917519f245bc80590fca10f2ffc6db8b8d22862d848fd8da517a633c46908d35198e421c11280c9113e196c84e90fd227e3d4c3968d451aee2aec55f85cb198940a65b091fb1582461c5579175224d35f65b091fb17fe36dc50290fd1afa2ffc6db8b8d16c247ec50290fd19f2449c8a18da5155e))) (q (q (ReplayFast.packedGroup 6 0x2cc45708da51c72207409e8c4923ea2e647128e39103a050c6d4904f123237148368b3121862cdc6618f6f1c7e0fac6ac8d5f0ba236c47f28ae11b4a36ac6a28fcf1ada021454b88d9222e34242418db9185e2e646af85d106122b5c66b8a1b0f9930be79690fb17bd47d677b8ab5156e400c8fa8c23185d2b5e56b8e431e2e43ec8834f179b6234e46b38d23231204246cd87191c012b5e5cc8db11a8a33c48578fcd1a72348c0848e0121961c62836cae1028636a482789191b8a369471c881d1f7241b477b88d9165a35ec6c18b191e2941b60a18da9209e24646e2906d028636a46d28ad71e2e360c6bd506d9af6050c6d28e39103a3e046c18b1920da47d28ded1bd1f993c5e71c881d028636a482789191b8a2b845968f811e2e2c646bd4b2d984e2cb47fe4ad782862ac454c904f1232371489c8c490db60d3c1de8a9315ae30ac5998e3c95af3e0456b813c9fcb2b840a1904f123237146d28e39103a14447c0813d18923f6c6f990c3188231347f28a931ffa2af477b8ab1156a2b5e7a28ad71e2d3bde5cc81431b52413c71f83eb1ab2357c2e88db11a8a44e448c8be3155141b66138f169edf2e640a18da9209e24646e291391c7e0fac6ac8fb90c1638e440e8f6f187e41b477b8c2d165a2cd4802900715a23bfc6af85d11b6235145f18aa915863b3a77bc143209e24646e28ef7181230fc71c881d027a246462491ab23062a4c5988f4515aa3c0a77bcb99028644e46d4904f1c7e0fac6ac8e39103a3ee46fc8ef6a0db2e640a191391b52413c71f83eb1ab23ee446089a71def3bdc8368a6e97c72a7c5f14cc38286330c89ccb991b52413c71f83eb1ab2471c6ae4cc3828636a48278c3d1c72207448c8cc3164a394489c8d7a9987050c6d4904f187a2b9c71c881d1f7224646618a6f1f8e050c6d4904f123246fc89c8d7aa37f330c5378143237e30f45738ac9209e38e440e813d189240148618ab120823d145998e3c9f8f3bdc46c8ffd227235ea8f0cb6b16d24782661c143237e30f45738e39103a330c7e381431b52413c48c91391af53f1e8028ab1153238e440e90c3187a2b240a1904f027a31248208f45166638f2661cb99028636a48278e3f07d635646af85d11b62351461e8ae71c72207448c905311b23ff489c8d7a97c7414c53750e19ada4382592cbaf1b563692889cb23164a444a834cd5320d238fa5cbce25172e34dc5338ceb1ad92d9e54e8aa316cd33fe6e78d229c7b2b8465d8e3c96072a0c5814de5997637927d6c85d110a3eb2849cb23212539365728e4c98bf2b8462f5189992246226f0cbf91bc12a9e5538cfe95272a4c5f1503b96ba40ea85fcb5d217d2d465a88cc2952b2be454a4bc3978617926b6cd6d0bc939967e38e649a9f27146a750f795c243da563c2c1158d47be63691ee9aa319d46a84d0b95ca342a87ac0a321e9426e572909a9a1b1acc686509995be426274ecae51d393b3658f8ecca23314a488c502b91a240aa8cbc3ad232d3f2e6218b0ca1872b8486150e9950643a28d7ca8d235d412e8258fcb14dd3f8e6ae8fe2a1f7357487d4b9597320c2464a84bd16c22da45b58baf10a60aac47686b90b6e1c646bf8ea3172a31948e58ca31d423a3419683431a7e3aa45d18c9b1ed207d2892d12519e135a65ad8b5d1ad12f5e6c58bd70bc946fe2888ce51b492e3656091071b62359a560ca971b62359c67051fd963247f2712ce2517332e645608c6b171a46fc6a2912b223a34d487186730ace0d6483c8e03192e2a04631871b207a40e2871cac12256447442091bf1a8a2e346358b9921c647ec5ff8d7b19d62f0c6db8bcb225644745608841019243f46e48c911c623b4c0fc85d11b52375c7138d39173632cc1338f911a462ddc2cc84bd1af233a411a897302623c3c66b83c92312354c6cd830923353e465c68bff178636dc7c88b2f224e2b8469091bf1a8a2f4c5b090af156647ec6bd8ceb179644ac88e8ac11082032484b90fd192238c476981f90ba236a423389ff1bae450c7138d3904ce348c861908d17fe2f0c6db8f91165e449c6bd8ceb179638c476981f90ba2389c69c8ac104ce348c1de8ae11b5227fc86183a7196644ac88e88410d56063459c8d53179a0c246578f671292391a846cce9175e33b484680211cca354c72c906f23952e6e69091bf1a8a2f4c5b090af156a2acc5588b8d23f62ffc6bd8ceb178636dc5e5912b223a2b0442080c9212e43f46488da90546119c8a18b9b1c0647fc1c58d9b16f6350c7b18853239643c48468e7319da354c5d783091fe22dd472350e3a0f2325c5408c631d9247fc8718a550c0e40f269acac12256447442091fb19222ffc6bd8ceb178636dc5e58e311da607e42e88da9071a46fc6a28b8d1c4e34e469a8aaf2052449c83c9057165e348c0058a511b363e7c600918919ce335c77290f3109e354c8788e4718763144466832d1cfe1e2c6bc503d857a40f47924b7596ea17a27c8cd21237e35145e98b61215e2acc5c691fb17fe35ec6758bc31b6e2f2c895911d15822104064909721fa32446d4846722862e6c5cc800b14a20dfc6cd8fa118023e446ad8e032312472c13383a71c6e43c47b38309211a0cb474b8ced18fe2ebc70b8e5ea23b47ec5ff8d7b1b521cf45e18db7223a450c77890fea3f72ffc5e18db7223a46fc6a28d7b1b52) (ReplayFast.packedGroup 6 0x36e43ff8f7b0bbe1a745fd8dcd1a9e1b527bdcb9923ee2b8484f83eb1ab2357c2e88db11a8a3dec7c18e79222e2a145ed5047975632a47e84e1d9732427c1f58d591abe17446d88d451f9e42947968cc29a4f41b469351a397322f2484f83eb1ab2379c6b98fc31abe17446d88d451f9e332c53790df23462d945b18aab16c243ec70e8a6b1daa2f6c8858137103a34e47a58fab09be348c82391f7234a282c8678f2c9c3b2e646d48da51af6360c87d8cf11f9a34e484f83eb1ab2357c2e88db11a8a2aac5ed88d916ca2d8c790871b15c2430c7fe8d23187a437c77b51a39732427c1f58d5917923f0c8b08de71ae629bc86f8d5f0ba236c46a291a316d62da45568cc31daa2f6c6788fcd09be34e45db8d23186a0ef4861831709ae2e647128e1d150a47dc5e4909f07d635646f38d7315c231247e18da91abe17446d88d451a123f3c6658d6d1b4a44e42888eb70fea164c6f08c17181e301c72091f9160a2cdc69b8e0f19c9468e5cc910b1a72468c5e4909f07d635646f38d7314de3f0c7698da91abe17446d88d451b4a14448708bab0c8e3f446198c79194232a455e8feb200e37ca8d2ca6f1b523fac63c8e2b21c1383e6528e2aa347427c1f58d5917923f0c6f38d7309be3da48fb8b99213e0fac6ac8bc91f86379c6b98a6f09be3da456890df1da6357c2e891a3150a2a5c6708d391a4646ac18b8e1d1c1d468e5cc909f07d635645e48fc31bce35cc26f8f691b52357c2e88db11a8a34245ed8d7b17322b8446c8da51b06400c18b8e1d026e3d2450d909f07d635646af85d11b6235147e78ccb2272046c8d191a51bc22b341e081d895872e64561510b9f9a429c67890faa3ef2e6484f83eb1ab2357c2e88db11a8a120c20b8bda9ed32e64568909f07d635646af85d11b6235147218e2923ea2d947b44a6f9b522b1e01290e09bcf2e64570909f07d635646d48d5f0ba236c46a28de7158e2edc5378bdb090647dc18b8e1d22160d4c6bd51f78906458488b4a6f9732427c1f58d591abe17446d88d451a12379c5638bb715c22a1420b8a6f23ee3cec5108cc71ce147de5cc8da9213e0fac6ac8d5f0ba2379c5638bb7082e36c46a28d0915c229bc5428fcf1996369489c8de10b263adc8fb8d831af53cee6078417150a369479d8c1b239a3cfc8fb8b31220a403a8fbca210daa2b84624904f200a400c88a91f694df2e6418b8e1d09ae2a1484f83eb1ab2357c2e88db11a8a3f3c6659139239a3adc2c98de0a2c336a46d28d831af52ede5cc909f07d635646af85d11b6235147e78ccb1c8638a48fa913796d6411c5354ac79c4a427c1f58d5917923f0c6d48d6d1af62b1c18e8db8958f2e645028da51b062b8484f83eb1ab2357c2e88db11a8a413c2878ad50cb626a42ef8fbb1f060b54563919917b6091c0599136958f2e647c18da51b062b8484f83eb1ab2357c2e88db11a8a413c5638bdb17ea091c6138c25200639240818ad9176d466616091169a330c0c7054bc997322f2468c91612331379e6d48d7b1732427c1f58d591abe17446d88d4515562f6c5b28a6b16c63f3c6658da51b06379c6d28d8314de2e647128cc7213e0fac6ac8da91b863f0c7698d5f0ba236c46a28aab17b62d945358b631f9e332c6b69139026e0c5c7a88f531c3a37346999047063a1b847818db894df2e6484f83eb1ab2370c7e18b571abe17446d88d4515562f6c46c8b6516c63c8438d8f9300222b847e78ffd1bf230f459990ef1ded379e82384831bce0d4c6994ad594362b4a781cd511b6534ce5cc909f07d635646af85d11b6235145558bdb0236120c6994ac396ca2d8c7b44ad197322dac5b48f68a00f2f7450582cb21492af65cc85111b4a37cc84f83eb1ab2357c2e88db120da3f6c6208e151c9e3bdc27090df1f06430c6914e3d8fea3eb4784509f9b52413c71f510790ae3fd277bcd671f9a33c477b90fb220d412e7e78f2d1e56412c8f0909e96672f7c617cf2d21f5342654c8a9f17b535865cc8e55218e2e3471f8d610ba1299e37790e1175e375c6748da9113e2c6c66b8cc71c9933ae6758afd14cd3f965cc8d5e9c5344947214acf9af62f0c6758d8aa3eb2da45b18d479a8e449278ecb991b46440c82250e1a1c238927c0cb2b1ba2369277bcd6715823f345b58b6919e246625edd05321f62f6c6bb8cc396d62da48cc4d2da0a6478487d8d2ca0db050c6d48da520da360c6bd506d9c4a2e640a185111b5236948368e39103a46446f9810315c2413c71f83eb1ab2357c2e88db1198635b40428e51200630c461f8ef717322b8483681031c7220748018e51187e30c40a18da91b4a2cac6e88511232237cc64f904f1c7e0fac6ac8d5f0ba236c4661808512323d247c08a97155a2afc55d84831af60f9478e8cdb23ea335c3e68acf1626076277bcef7048e105c6dc8e2919ae35ec1f287cd16362c5c69b8a3317c2359c6878fcd1b4633c47e1831d1c8538a65cc8e25028636a46d2906d165637446b68ef7048e36e420b8c9f209e38fc1f58d591abe17446d88d451f9e330c7148b6b16d23f94796901114d53f965cc8b6916d60c247468c590e3138a65558ac1224a429472183091c5246228facd451f9e3a3c38c8d9b23ea3dbc6898b8d2312390a7b7cb99219547d66a28fcf1e5a43ec5ef506d828636a46bd8143209e24646e2906d166e)) (q (ReplayFast.packedGroup 6 0x3dc7408f45152a40d45278eb2963b2f7458e8e251732427c1f58d5917923f0c5d58c6d210238945cc8da9213e0fac6ac8d5f0ba236c46a28d0923ae422470e8e2d1a063ee448e813d1e7224647a68c43159235b468c8db90a2236947508ce518962f247e18ed3208e2eac86e8bdd181a315440780f721263a047a28cbd152a40d47ec819f194239fc6f950479b524382840c00b1b52357c2e891d7211238747168d031f72247448c908116aa35b468c8db90a2236947508ce5170a01bc65490471fa62b447b5910b169e34e45f48ee1191e320c6f98d23145e3d2a58ecd371af6314c58e8c19010a3cc462583ad0ac61f347a0850f05d2203c7858a75202534665cc9089213e0fac6ac8bc91f86357c2e88db11a322e648868da91b4a3a846e8850723ae422470e8b851a4e427c1f58d5917923f0c6af85d11b6235148278c8b1bd6002c3838d9b21b63fa489290e10c0e40447ba4d199dee0c74840501196aa4832886d10d173236a46d28ea10a22339471691d72112387484f83eb1ab22f246af85d11b6238e47d98d031dee42445378df31ae6311c626841d20223ac2886c085173236a46d28ea11ba2141c2888ce51c5a475c8448e1d1a4e427c1f58d5917923f0c7698d5f0ba236c46a2904f221a422484f83eb1ab22f247e1831d2101443677b8c8b1bd61c1c86d91251af63dd458c910ca0231bb46bd4ea19732389471691d72112387484f83eb1ab22f247e18da91abe17446d88d6d164a3a8477b8adf2102340c71c8fb9010a24748088b991c4a36a484f83eb1ab2357c2e88db123ae422470e8e2d1d423bdc6818fb9123a2c946b68da50a22323c6f98d191732427c1f58d5917923f0c8448d5f0ba236c47508ef7063a420268ccdb9010e257c68c5011a02234ec18e8db8a0232e647128da9213e0fac6ac8d5f0ba236c48eb90891c3a38b47508ef71a0638e4042891915be2f247e18bad164a35b46d2904f0a22404469b8e610e0e35ec1f28b170f9a45743048db923d637ca69dcda91a7635ec1f28b171fad34ee7128da91ada36942888d370b5234ec84f83eb1ab236a46d286ef23be35ea69dcdf312be34ea7ebc5190f9934ee0438d3a9a07310c56f9000a0232e6484f83eb1ab22f247e190891abe17446d88ea11dee42045aa8bad23ae2e146a28c6d194a40445c28b691a3e340a808d12516fa3b848088a6b169e3f5c12f8deaa3bf35cc28791de9dc331b45c28d591f862d645ae8ee1241a144c7084b7d98da2df2840cb9923ae3874693909f07d635645e48fc31abe17446d88d451a123f3c6659139209e2edc8408aad17b629948c98de09d432e6484f83eb1ab22f247e18bad23ae422470e8b851a4e36a46af85d11b6235148278c6b19163a848708ca51ca636a45e491d721123874716909f07d635645928da50a2242445378d7b1be635cc1818609083a382c48e8fbb198e2b52729cfe921be3fac3038fd716962d547298b9916d2436c76a89db1c5631727ebd20d1dbe3f5c85f806f1fbe3b82750cb99191631ac84f83eb1ab22f247e18bad23ae422470e8b851a4e357c2e88db11a8a413c38d8d9b21b6002c8928f7516aa3c942898ff69c5b427c1f58d5917923f0c6d48da51c5a2e6466b8bc91b52427c1f58d591abe17446d88da50a223a8477b8c8b1af628143598d731be6433438390e721c138b66e88e2d194a4382716cda921c22e6484f83eb1ab22f247e18bad19ae475c8448e1d1a4e36a46af85d11b6235148278d7b140a35cc3238fd115a2137c7294ea19b5200ec6bd4e53a24a3dd2873cbab1942439a848cda9146643825bec7071a3e37165ac8b5d1e4d3d2e7a58c3b209e00cc2268e95183e31347318dc4a1132f445cc8da91a92442c69c8c8d170a475c5e4909f07d63564005870714a20dfc6cd8f97180242245a58b7d21223d945ac8b5b16ba3c9c7298ea1199e20246b98e2d21c22e64619909f07d635646af85d11b5236942888ca1194a2e846f98ce521be0f24691844d187639fc48e8fbb23fa35ea844c00b0e0e32345c2909f07d635645e48fc321122d645ae91a316a231b45d58f27174a3e725a8cda921c13e5658b8c4f0f9a3a547d980849f3b3e747ca82070c5e2d428d1ce251792427c1f58d5921122d645ae8da923ae3f0c6b691a30e0e3c7c6468b8518da47bc7938ca5060240228d1cd371b522bfc87050899732002c6d48b85213e0fac6ac8bc91f8631645a7920d21c135265cc90db0e0e35228ebcb991a4e427c1f58d5921f6432c83d800b23ae2e64844909f07d635646af85d11b62468c77b8b61221634e469390fb20f62f247e18ed31a8a3f3c89c917f1e5942267128b99213e0fac6ac8d5f0ba236c48d18ef71a4e43ec83d8b61221634e45b28b631f260044865800b10a6184c6a28aab17b62f247e18b571da634247e78ccb2272413c6b9908917322d945b18be90d16432c00591d718b5422684490811e5a1b84764920f21762de46d98cab1bc2348c48c8925148606a47ab508996c2323463190bb2111468e5cc909f07d6356469390fb20f6432c0058c8b1be1349e5cc909f07d635646af85d11b62349c77b91a30e3645845b28b631e4145868b0909f07d635645e48fc31bce137c6b95161976e38948fb909f07d635645e48fc31b5245846f38d731da635b489c904f198e142c48d8d7b1b66) (q (ReplayFast.packedGroup 6 0x3d4418488391d722eda7a8cf511e5a35cc0648e429c8f3f346788cc29d73436c0b98eb90632391a75cc6c31d71338620b89a715562a5c6d28511188230f46f98ce11b522b846938b251af62c6c1f28cc701dd33866e88fab1f9a33846788cc29f57427c1f58d591abe17446d88d451a72359c691909102123eac38c8d9b1f2a38a48c490a49f57427c1f58d591abe17446d88d451c020c248254f9596d22dac62c87189d9b2b846d28d270a2240148018ecd02062c9467252019a4e413c4f1824724012b566d28d270ee228146c18ad49553324c8644f4b991e4332767c3c91a4e36a46bd8b1b20ba02147d98ecf1a192f966fa8d14a0bb2b9482e4ecf9b5235b432f8db91f020f246608ae51d9e31146208be51e993d6e41a8f5a9d9f36a48008d7a985f427c1f58d5920c241ec6174c4f969e2d2c7d14f519982427c1f58d591abe3cac68a8fcd1ea237d26f2cca7117a40fa800cda9164a349c84f83eb1ab2357c2e88db11ada36942888b1b07ca40046f28dcd1be618243e680851f662cfc6dc8c4f1d9e36a459285111b4a37346f98f4b1ada2cfc6dc8d2716360f9430487cd010a3ecc6f2909f07d635646af85d115522a5c1818f951d2a34dc6288ba917ba22f47d590611a463a54619903f0e0e42ea7d5cd391f9a33846788cc295532c942888da51b9a37cc59f8d2716360f9430487cd0cb6427c1f58d591abe17446d88d452272413c5f18aa9137e0c0c7d54ecf9da62f22627cd0d1dee2f9684f83eb1ab22b145f28d2716362c941f286090f9a26a484f83eb1ab2313c6b98bc897cb418469c8be4989f349c6d4909f07d635b42488bdd194e22f46278d37175240fc38391a8989f313c0d88c18958b3b4c78e4f4b9a4e2c6c1f286090f9a02147d98f4b0cb53eae6608b250c12349c58d87cd010a3ecc7d88fab1f76382c74a8e4b1e3631442068ac5157e3b3c75d4b3f9a4e2c6c59283e50a2236946e68df30c121f3432d909f07d635646af85d11b62351489c904f167e349c3018b250a2236946e68df30c122c6c1f287cd010a3ecc6158fbb05aa26a432d8de52002427c1f58d591abe17446d88af3151a278c8f08d391ace343c8308da319163b4c5588f3f0606343417b865f1c0e35cc65c8a6f1e8a1c1c70851e1952e3f346708cf123c12cfe5f18aa9137e19441818e069563392c5588b3f1bdd30ae61583031d2937368008b251a4e2c6c6f28eb1193e427c1f58d591abe17446d88d451f9e332c89c8dcd20022c946938b1b1bca38b464f8b251c4a324c7dc8e8d210e3b4c78e4dcd9e9a42446e68e8d1d1e333c3ec8e571e3a34247698d731bc239143b884ed1c9a3a8473e4b1da272413c0768b1c9caf327c8488dcd1d1a333c5928d271636427c1f58d59179235cc3b885411c9a02147d78e569b9b001c6dd909f07d635645f28d39235241827a6d09f07d635646af85d11b623bda758d09f07d635646478c9320c22f8258ec08315513ee6649909f07d6356438c80071b3636ec5f28d3920c2476c1d38ff6a10f349c58d909f07d636a46b68ccf099216943648db917ba391428c86031a16131c0728fbb210d389684f83eb1ab2357c2e88db11ded38b66d48e2c9733325464f8e8d000e36ec5e84de5820637927bacb991ee9471e5cc91c6a33b2e648ce507b973241ea830cb9920c1481e5cc9206a1b72e6486d4cc997322d7c66450cb9732432a6eecddd1c493e4e5cc8f9297d32e645f44a73973229ca6dccdb91c49357e5cc8d5e9dc72e647714f2997323ca27d2cb991f492e765cc8b9c9dab2e6476a4d379a6e389262ccb9918b1388e5cc8e229e432e647904da39732368a70dcb991c353686693909f07d61a540968da0a003349c58d8b2507ca40046638484985f34e4661910aa003021471c90009c3b30bc70e4d03975a40fa844c1791fe93c9e81d8f269c5b1bbc8704d19987a38ba7a8cb99213e0fac6ac8d5f0ba236c46b38d191ea13a867bb8052952726547ea51bda37a3caa7fdcbad0c8e3fea7a2ce251b522c9484f83eb1ada3d146198c51189e2f7469b899517523f527a2cf451d2a277c5494d199732427c1f58d591abe17446d88d391ace343c2c68d731b453d468368c3d2001475e3598df29a4f2e6484f83eb1ab2349c8eb8f51173238946d48d6d1a3236e42888da51d42339471691d72112387484f83eb1ab2357c2e88db11a0638947dc8da91ada34646dc8da51d4237442888ce51c5a475c8448e1d213e0fac6ac8bc91f86322c8488b1d1be6311c51780871d623ecc7a68d7a9a073bdc6818e391e9a35ea7a8d06120f634e4625ccc3214d3ee65cc85111b4a3a846728dd1213e0fac6ac8bc91f86357c2e88db11f723bdc6458b1d1896196c4d48b991c4a14446d48da51d4233946b68d191b72427c1f58d5917923f0c6af85d11b6235ec89c8f511b9a3d4c1d68b1923ae422470e8d271da635148278f4101662f6c8578aad1aa23dd43708db2989738942888da91b4a3a846728d6d1a3236e46bd83ad16322b947168a1b0f992c767128b851b5235b46198c531a6e2eac5be90cc9e9b0eb458c8ae5010a286c3e64fb9973238946d48d6d1a3236e42888da51d42339471691d72112387484f83eb1ab22f247698d5f0ba236c46a28d0915922b7c6818919027a38e47dc8f4d163a31543058f3918862b246258c0d101e) (ReplayFast.packedGroup 6 0x30bc88582f51a7207640ce8a7b14fa290c77b8f071a462c743c1905720962fb48ac4eff9a4e180c58d904f1dfe3d1c6858fbb05aa177c2888da519ca3cd47998f3115ca2f8c89c8afd15763d0c54691af1a4e44e45f1904f15763d0c5468aab15e6180c58d8eff1e8e342c2ef85111b4a33945728d830106304456d913917c6413c55d8f431a4e2a343018b1b1dfe3d1c685865b07ca3cd47998ac9176e2c443e1810f1c0d2ede6c08d8504952b2689c8be3209e2aec7a180831a4e180c58d8eff1e8e342c7dd865b1ea62b941f28cfd0bbe14446d28ce51e66360c5648d810f8633142c48f1b0606188458490011c763b0a564cd271636180c79a913917c6413c55d8f43151a36141254adb95b62b246118bb723ae2cfa8d7d1af1c9237bc6128c0f0f862cfc6c08a05202a13ea55dcd270c062c6c8278eff1e8e342c7dd82d50cb63d4c7a483e51e6a3ccc5729139137e19446f78f1b15762c4c5888cc503b236046c28acd04953bfe693860315ca2c6c50d80ef1f760b5477f8dd5199e349c3018b1b15ca3d0450d80ef1f760b542888da5189a37cc6198b291ba2360c84f8dd51b420d6c78e8c2f1da633d47224da19a4e180c58d8ae51e82314c50d80ef1f760b540428fb10cb631546268f33227236846ea8f5317c62f0415d832b1bde2c7475e4da19b0236146d04eff95ca349c58d8f41184e413c3018a1b19fa3bfc693860316362b947a08c53143603bc7dd82d50cb63d4c7bb8da91ada34dc2888da5189a37cc62a8c33185a2ca47998d8317c6427c1f59139209e335c01d8a0516163ac466a8f4321ea36046d08bab1baa333c74687190a8a46f47ec4eff9c5e03bc7bb85111b4a31346f98c2d1b062f8c89c8f4315562a3477f808318222eda55fce2d212235cc5f08da31a1d2ede84f83eb1ab2357c2e88db11a8a412c6178ef7176e42448d48cf7231138be2948e2e9bab375455f8e829b433cd4798824b20b22a2c80a4cd59d6236a46b68d3719aa3cd4799909f07d6349c89c8aab151a3bfc0418da11b0233ec1f58ccf1d0622e473286c9128242d267dce8d0e32001c2a28dbb19f63c7c68a909f07d635646af8d2721ba3f9c20d8cbd1d4e31946f88be49a2b2f747698bc89b4336a46b68d371e6a3cc484f83eb1ab2357c693824b09f62eac65e90151fb2002c38c8e8d1b4234547308df49ccb399472285a51b19360e6d48da51a4e2b846c1910515aa0c5c7dd8d7b143647ca56acda51b06441456a8be32272413c8cc92011e8546f6873806f2169360e6d48d6d1b7235ec6d28d832379387684f83eb1ab2357c2e88db11dee467470e4ed19e3a3b4c84f83eb1ab2357c2e88db11a8a349c66783090e52412c5ee8c0d1ba536f686582bd20592f8e84f83eb1ab2357c2e88db11a8a2a645f14f379e6e3ce46de8515152a3b428decad515c2427c1f58d591abe17446d88d451b4a349c89c904f0a222c6c8de85df1f763e0c7ed8ae120da427c1f58d591abe17446d88c491b223bda7edcdf31fb6464446c8f47189a3c543138be31e8531268de85df1f06349c58d8ad515c2312478b8c1715163904670818123ee391c7bd4ce19a4e2a2c5e48ed32122427c1f58d5919c235cc2a0919d1c3a302c7c24f1797923b4c8488c931a4e2c6c56a8ae1213e0fac6ac8d5f0ba236c46a28da50a223c5c6708d73140a3da45e4909f07d6356456a8d2716363b4c8488f1719c235cc5028cb5237a177c7c190c315c2357c2e88db11a8a36945948dd1165a36945948dd117923b4c84f83eb1ab2357c2e88db11a8a34248488cb521862b547e78d272272413c31384551e862f746fc872915ae2cca596cf41184e2cb48db8cb911b234b455589a71ea23eac8534f6999ca373461f8f692095391e2c490029c3b427c1f58d591abe17446d88d451f9e38728ced09119263da65608719000e366c8c48f68a37b349c58d8ae11436331c0774ce19d9a33826c8cc3d0076406278bd139213e0fac6ac8d5f0ba236c46a28fcf199634246f08ae11b4a349c543818123ee164c78b8b1b1b213c5e39a8e789d9b427c1f58da51a4e14446198ca3193e2f7467284551e81338664984c91d1a1c640038d9b1ed21aec7f54ad595c236a46d28d27135235ec58d8d8315aa335c50d87cc95ab135c6d48da51af6360c86189a915aa3384766909f07d635646af85d11b6235147e78d6d1e2e2ab46fc9199222e120c8de8db91666427c1f58d5915821c647b7919d1ae6427c1f58d591abe17446d88d45019238a278bd09f07d635646af85d11b6235147668d2c95830c246d48e8d19424382670d09f07d635646af85d11b62351476684d715c23f6c46c8d2ca37b427c1f58d591abe174464a8c8923793f6e6d285111be63f6c55c4ecd9b5236947668d831af53b3655589a909ae2b848368da9213e0fac6ac8d5f0ba236c46a28d6d1b4a144486192011b723b344d3841719c23ff47288cb9164a36ac6728ac115c236a46d285111ea237cc8fe8d7a9583429c71490a5158236a48fe8d7a958337cc1848ac1213e0fac6ac8d5f0ba232d48488f1695832c345604f51934e427c1f58d591abe17447a88d391a46391c8488109213e0fac6ac8d5f0ba236c46a28f951c020c248254f519f9a33c46614e47897a105c4d38aab1976427c1f58d591abe17446d88d451f9e391c69c8d0f1b46))))) (q (q (q (ReplayFast.packedGroup 6 0x48245e485111b4a1acc6f98a050076349c58d8ed31d9a2afa827cb3115ca349c58d904f1e6a3d1c1f287cd010a38e46a58faf0a2236a46d28f35209e3d1c70d8df31ada3bfc6dc8e1d1f01482622a92089c3b2a2c70e4faf9662349c58d8ae5209e36a479a8f4707ca1f340428faf1c7214446d28ce51c3637cc6b68eff1b723e046d590911a963d3279acf810a2236a46d28e1b1be6323c6b68eff1b722cc479a8f331e722b946938b1b22722ca46e88f41184e30cc62a8b3518a634dc50d87cd0cb6021471c8faf1c5e2afc3b88a8d1eb62eac76884fb1b02172c5e24f5b9b4a2ca46e88d271eb6106a7a0cda91b4a2ca46e885111c3637cc6b68eff1b723e045988d271636427c1f58f4119a211548008c1903623c7485a8ed31e963b345dd5001a002021471c865b1b5236945948dd11f02144470d8df3191e35b477f8db91e72286c6638be320363d6c6d48d6d1dfe36e42888da51c3637cc0428e3920362a347d78f351e66349c58d91391b0a17846c085cb17892f8e2888da91b4a386c6f98d6d1a6e32846938b1b16623d0422a8cd1165237447c08c8f1dfe36e484f83eb216a2eec8664abf991e427c1f590b5157e3a3482c8006a03714a480d4bbb991e29446808d5b122e397c5dd8ea2a0032cc45728d271636286c3e64e1b9662349c58d909b1b5235b477f8db91f022e145988ae51a4e2c6c84f83eb1b4a144470d8da91ada3bfc6dc8f8115ca427c1f58d591abe17446d88da50a2240046688be31b4a349c89c904f165211543138dd11e86299c0428fb31b5235b477f8db91662427c1f58f53199e382c5628bdd04a602bc722500199ca40046138c451dee33446938b1b213e0fac6d48d6d23521c1c5628cc5207e37946528bdd1a6e0acc60c4e1b9c3633948008c27186230947dc91a90e0e2b146628de517ba3cdc5298be11a6d3ee684f83eb1ab2357c2e88db1188a3bda5f0cca516f9386e6268f40998b36a45d490e09ea7427c1f58d591abe17446d88ef70cb63d4c6d48d6d1dfe36e47c0909f07d646a468089171d46334c47c8201198e286c5628e451b660cac6624a67810a38e470a4f819b0630ba6aad09f07d6356466b8a051aaa3a326e6cae51b0630c4758803b1b992cc66d48d6d1dfe36e46c1909f07d635646d2851116623e043048df3193e299c66b803b140a3ac456090611c362f846b984c91f723a32533c5111b52369459886091be62cec7c08d6d1dfe36e45728d271636299c3b88485010a38e47d78fb71b56424471d8f4c94cf2cc47c08ae5200214446d48da50c1237cc6b68eff1b72360c5334ac19b063ac464f909f07d635645458e8d099235cc78e50919a4e1dc457290011862327c84f83eb1ab2357c2e88db11a8a42445608e8d0e523c748258ed322962f726d5cf8115ca40046188daa9f6f360c6174e1d957e3e0457290011862327c84f83eb1ab23a342648d731e392a2e0038dbb2141299e618909f07d635645338d731e39299e64f8d2714ce13247468c2f1b57001c6dd8e6096632cc48278da91e8e36946d58d6d1dfe36e46c18afd1a6e2a2c01d8da91b4a36ac6b68eff1b72360c8278f4716622bf469b8a8b14362b946938b1b1d3a38e40428cc7090941666dd8f4a951714446d286ed1be632847588abf213e0fac6ac8f1d185e35cc7a584c922e92afe84f83eb1ab22afa85ac4c90e5242d2598c5111b5236948278f470dda37cc5988dab1ada3bfc6dc8ae51a4e360c3b88a05143637f432d80851c723ebc5458ae51a4e286c6fe80851c72196c50287711dfe4164294901aa0b330c47d785111b5236946f98d6d20b236e2545ce2f1d624162662c0a319893b46650909f07d635646af85d11b6232f47688ef72122457a546cbe3213e0fac6ac8d5f0ba236c46a28fcf1996349c89c904f151a2a2c5438f431bc238740d482f5106a0f047db50599e6a3ccc79c8d27227236147ad90591b02172c5e24f5b9b062f8c6d4909f07d635646af85d11b6235147e78ccb1ada349c89c81b10a8234dc6f08ed1194230bc77b8f5b1e96424466d8a511ab63aaa77fd04f1dfe14641d68f469dff349c3018ae516362f8c6d29139209e144477f869113c633947a38f431a160f944df86510bbe3eec67e8f1b05aa3ec45029001159a3b3c6c186211c763b0a7d8cae51a4e180c77f904f0d223d1c89c8be313c63d0c1f28b1b1a1619447dd89bf1e360b542888da519ca3ec40768e8b161244e45f1904f1a4e278c7a180ed15ca180c3488f4707ca2c6c685865b010a3ebc7a48c2318421ac472087f51e0d2c265848b3e9f632b94693860322722f8c8278eff13c63d0c58d86911e8e342c2ef83e50cb602147d78f490ca23eec4df8f1b19b60b547d885111b4a33942638d83213e0fac6ac8d5f0ba236c46a28fcf17923b4c6b98bdd194e30bc5998c8d12022ab48008c231842390468885111b4a349c77f869119ca413c7a386031636342c263909f07d62f746c18c2f010a3ecc3c18ebd120238b45cc4ebd9a1a37ca688c7f51a4e180c5728d111d16051475e86b313864002688c0c103a2344280dca0515ca406a566c0ed13563a2a556cd83213e0fac6ac8d5f0ba236c46d2851119ae00ec3598ef71be63ee47554f499e9226fc5568d8317c6427c1f58d591abe17446d88d451f9e332c6939139159a2a2c2438f1d1bc2) (ReplayFast.packedGroup 6 0x33746698da50042313259dcc9d0ac62cec2424e898dde439a581cfa118a212441e48e7ea25b44b46d44ed39da64112541d0650fb635ea5aec03b1af535b65ae8d6ca2db19647b78da915c645b46058a83182e311c5818e8905963ef47845045a08a368c8814c0fa05e36a46078a891dde305c57987591df62b8c7388e3d1d6d3fe657e8d369903354c6b65053953a2a8c8294bd99b522f647e14e6b9cd636a25aecb5b1bad421664e90849e1f36a450d8a051e1d2d6e6d28ce89993002c0bc8ff6a18f362c6d88d45218d3d965b28b631e413d7e3f68beea067327c7464fe19f9a36c46b34b5996b23f845b28f209d97327c7474fa1871a36a264ec89f1b513e6e4c68da89f3318f46d44cd1854636a283fc7ab1b512f462338da8a0e303346d44ec593fe36a270fc6ab1b5135860a18da89edf08a46d4502f8e7a36a268fcc8f1cc147c66cd800b1cc1383661e8ae716193eb66cd91da9e132bcc571873d1ce23adc77d87f51e123eb47064fbf95da3efa609cc13150647c25a6cc8d1cc1409e5ab90269d933b245ac8e969d93382462c8b4b96962d3476450499a46418420b91aa9fbb2ea47d24d6b9ada36e281fc3eb1ab24182669cda913fe375c6a9919119d131f66af85d09b4b2ebc6764bf197e2369283ecda5186241f2891d1231b4945068a08da49b5f36bc6d25067a0ce36928b5c08322d5320e64f8bad08fe40b2614cc83185131363138c4d18f947a641a83c11e1d46ee7a58c8f14a2356c7464edf98d63b7a7fac06f1fa935fe64a812d1d19312e7108a6a99e3104c6814fcd9f9a33c487d8c4aa2d3097c8b44d9f973e2df26d6ca8704ca37da6fccda913fe37e286bcd8b1b1e435c6d68ce8983f32240848e8e9f9736a40a18adf1f95398e181838d0d5600cc61d8e63183e3a525f4cb6b16d22fa26fecb6b16d2316284fca1b15ca427c44f8dfc969f2d3c5a58f249d4735641f590d91d4641a46478ceb19422e147308a511ab63a345cf8b7ca0d341a46d24ea39ab20fac75190d91b3e444c1008d7f09b236ec7fa4d9f9ab20fac7518d9f213e227c3d58cc7144e03245e38acf121247f43598ae5090a2f5c58d8af7153a2a8c57d8a73237647a25f8ccdd153a2a8c5f88fc905962f7a7fac5071fe947a62e891e91c853a8e6cf8d5907d633ac86c8ba91d4635641f58d9f0b320f445e383bf19a633ac5d48ca516522ebc5c28c6d213e227c3d58143207e40b46b58707198e246c06491a91fea2b3c70a85131b5a39547d18ce91fba363c5b18afb23764122751cea31a3e40bc23f82bd19d62ea46528f6f1ac22b3a817ca27178d3a8e6ac83eb19d62ea4652903f0e723a8a68fcb8516d2347c8444b239916476c1d38ff69ac3427c0a18e15175e227c6b08b8d1bae17446748a7311c236b27b7cc8b1edd367e6ac83eb19d643646cf8b23194a2ea415e903f205e1c5439c8ea307a2387c5ab8b531d892c8e6cf8b2321b235641f5911317ae080483880e91d4613642838dbb1fe941c66ba8bd120e1367e59190d91ab20fac6cf8d7520fe367c6ba8d5907d633ac86c909f028632945d48cd119d62ea46528baf19ba2e146368b011f323e6c64e8ceb175232947d08c8b1edd3e8666e8fa116023b2a64ecfd11fb236ec64e847f1dfe40cc818866310be3d7c7b28cc916b22d6c5ae8c8119063fe474f8e9b07a232fa668c00b205a4224668847f1c2a39846468c8b1caa2e3485285d1181a39ca83fd11317ae08045e8907195462a7466e8da517e212441658e2320e241fa7b7cb8516fa3982739d09f0546388c7398a729b3f35641f58ceb18da43646548d9f164643646ac83eb213e227c5d7820117ae33b46bd8f6f1ab20fac8838d01122e35fa7b7cae514363dbc6a28f1f1b613dbe5518a9d17b5367e8898ba9117a40bc81690332062367c6dd8b8521123dbc63b8ea516be313a7b2cb852112313e6278f649edf36ec7304f1f8ba237f67118dfd14e5441e84f8143220e431c70a8e5519164332591cd5907d6427c44f8b231b1647f45e14bd197a2002c3838d011e3e245c7b78d7f14fd43666ac83eb1b4a427c667833f109a094c6ba8bf11c7e354c86c9037159d43666ba8d5907d6333c6d28bf11b16435c84f838d22262ca45678da517e238fc6c78d531a1a33a25f8cbf1181a4362672d09f1c7e2f5c81b8d529dff329423f903e9fa32ea40fa902f1fa211fc77f51218a1e146456951139b4a444c71f8bd72242375a675cceb21c1349e3778ceb21c146ae6d489ff23553efe61a81e71f7d36a66d48d271af533de64590cd19ee432277fc8bd1939349e6d28d270a222c6c77f89a919ca2c946f98d2719ca2c9458d8eff135237346638e4c9be737cc359905c9b9b33946e68c9f1b522c946b68a8b0a3236e46c18d5517912a2e6728b2507ca3bfc4d48ae51a4e2c6c66380ee9b07360c5458c2e99cb3bfc4d48ae51a4e36a46b68da50a22339456086ed0d662cc2560cdf315822f248278da51ba23bfc4d48ae51a4e2c6c6c1909f07d635647698d73198e289c6d9872d090a00ec7588f81000e41646174ac19b72180c50d8e129f0336a47c08d54a09f349c77f89a915ca2c6c3b88a05143612127c0cca121c12cc677f89a915ca349c58d8a1b0f993bfe6938b1b1b5235b46d285111dfe36e45988f81209e335c01d8a050d6637cc5608dd119ca)) (q (ReplayFast.packedGroup 6 0xfac54e8e3f18fe33b43138bf91556428c5678b211d0e391263fcefb1ab20fac5fc8aab18fe428a816cc3f134e39b263fc47f18fe37f48168ca519d53bee7ec8cca9d8b332c7628efb134e3cbc55a8bf91556428c6658a9d1c7e362c7e78d451b62174453990c51656444c6698c7f193e2fa456550c59bae32ec6b68ce9218a077456750c5a18a2f645688007159e2c647438f1320d230cc1848d489d8b0fac6ac8fcf1a8a36c46af85d09fb3357c2e88db11a8a3f3a6a4c1091cbd3bee5fc8aab2146332c54e8efb1a9235641f58d8b1f9e35146d885d11fb229cc71f8ec51656444c6fe8c829fb335b40ee8ace9a93332c7e78d451b62357c2e84efb95c22fe455590a319962a748c1900520063cbc62081031c8a0fac6ac8fcf1a8a36c47f285d09c8b38fc8348dd719d237f45ca4bf9953a2fe472283eb1c7e362c6b1824720ca2b8477d4e4599963f3c6a28db10ba235646af4efba00a400c6138c25020635b40598efb15b23c4a5bec1091d692fe66658bf916fa2aac8518ccb1c8a35641f58d631f9e35146d885d114e645ac6a48f2e9c8b332c6af8e4497f343046a28fce96fb332c5be90c11b6217445fc8db10ba22bfc6af8d5919d60faa5fccbf91556428c6658b9719d6358c7e78bab1b7a388c3238fd916d22dac54e8e151caa2b3c8158bd7194a38ac76a4fd9a0d2323c6508d271fb233225fcc3eb1ab2357a5becd451f9d31f663e8d449c5732747158b9c9a7334e47e64c7d98fa36c27b7ca4f1d65387e28c8e1e9a17180c5728a1b1c262c6c3018d0aa04f1f1c8134e139c2635b2751cb1b20ba35b26e9cb1b14e544ee5728a1b227544866c58acf2242358a5c1cc6d17562e0a57cca831b7235845e14ccd90be15147468e8f0fb236d2625d1fd17ad38a67148b6b16d2312a714ce2916ca2d8c6254e8395fe33aa672cdfb17c2339280cd04d203239526decacf1b7a2bdc57a8e83199a36f48298acf1a8a36c42e88d5f15f22bdc6e98ea320d13a0e6b18dd31d0529e68658dfd16cd3a0e74190689b7b2b3c5028d8b19d636f453c8a1b15ca28145c28c8f21423dbc6638d9494f341a48fe8d6d21ae4174686860906062b647258a789b7b286c5028b851b7a41a46478ca12142002c5288b7d18b2356c5cf91e919b63a3a6decd8b2242358c50d8a0523fa2f5c6b68c7f194a36f418191e918b2016c5fc800b21123b5a666cacf199a3e848508c8f15ca28145c28ceb14363dbc6638d949edf2b746fd5121940a143c5e88b191ada16a48904bd195ca342c68c8e1f875a35b27d0cfe320d1450628791411a313f8e6c58a0523fa286c6b690d720ba3434304830315b20ecc8f48e4b1dde3f8a666caf715f22bd46e99069199a36c42e88d5f1d063a8c6b14ccd9a8a2e9a751cd591d46359400e80af02a23332741c50f1d05374e6e98ceb1f42323c6608b851c3d374e2e88db11a8a2e9a7d0cc8f1cc13a0e32f91411d05387e6fd8bab213d37ee6508b7c988f302c623841d1bf539167e78f6d8ba245d66d88d44a333366c38c8e8d194233aa551caa31c7e41948cc4d1fa2ea347a549cca9152532760128cea9b5332646358c93193e3c9a62cc05b17f23162762d06919a600846d24d6183ba21946b64bd9a182430c5fe4bd584022f52822cbd9208938366b08e0c9f7f3b147df4c13982636a289dcc9d227540be8178f6c95733b1455c51e9a3d236a26d6d02f1b5929e653c8da8a2d745ac6d45179a05e45e2890cc9d2241398e7318da8a0bb327482e50d7993a435a861cec5218533fe6b08cfe9da739147694e879d0e36a26a5cd611a9546467629190a3333b148cc5133a26636a281bd0371b5147ce64e91f298af315c6d44f799d8a3de2748ce1f1d2134367d08d0c99a333446e94cf397a233ca788cda90a7a30e411486ab1e223074748507d9d8a41f28fecc9d23f9416e6b0905aa2cf40bc64e916698bf3b1462f50999ac24262742cec51d0940968179024a23740bc88d50e9a1d236a287bd0f71b513a766b08e9c9bef40bc6fb4eeb9dd636a288ccd61223145968b28da89a17327468550c59d8a4312815d02b1b51445e7629116a32f465c6d451639ede458a8c1cec5230544d689a8da89b9f35846e74eef9dde36a277dcefb1b51365e6cb8ed297bb2f747694e519d8a3942736cec51cd93f0e7e190449b4f369c8224e159ac238526b9cd732089426e64e909a9bf73dbc6fd4f0d9e1a36a2789cf131b51346e8178d1a961b35845864e4f9f42393a725cfa11c952f3e7628bce9c2732747094ccd9f32333280ccd6120312fd67628bf4a00b3b1480250039d8a400a759cf6f1d653ff67628ffc9d2b3e8474a4e839f363a0a73fcfa11cfd41c68388e7c9cf741c473d4fbd993a03ba68ccc9d0ac537be7cd8dee9ce340bc7384bc5a0e22f12569cc9d15a5414664e87cc9b2b32742424e79a05e39e283fca050b961fac64e907f090a2c645eb8af715f63652717cd6115ca00ec7174fe19ac22b947f08d6115ca2c645eb9051209a0f0472a803b1a313f867f081dd17ae413472a803b187a40627f0cd6115ca3f8401d8c3d1c5d3f867f085d11abe29cc5728fbd0e5a21645e34fbd993a331c0774ab79d8a36a455b8ab5200640140878eea98ff2ea46754ba7a0a62a9a74bc8530e323a5c63f8ba69fbb07745eb4be180163f745f04c4d9b52) (ReplayFast.packedGroup 6 0x369c7028a730ba236c46b38c9d1a1e37d46758c6d16322b746508c931e422b3c7e88b1b14e617446d88d45174d3c866c58bd71ac232648618d2321be1c6c5a78dc51e412ae683486b301fa2ae46208dd319a6430c65c871b0716341471f8d231526376c83e826719b5374e7e68acf1ba61acc70a91fd1ace437c7aa8ba72146362c7518a729fa334e46878e831fa238145678ae51d0644cc2e88cef1c463ff48348d2718b2286c8f98e551ac63cac57a8afb20a633cc0648e429e57362c6b08cc71f793f466d38a730ba237d46d88d451fa23f3469c8ffd20d238146d88d67192632746a28acf1ac2430c69190df1e56358c7bc90d50d2a412a86acffd20d2327464990df1b361c6486a90bc9fa32e9c6c550bda17a32847464f2b899246627fecacf0d663ff2899cfcd1c0a36c46b38d451a5a2b3c8998d3919d62b3c6878e83146631646fa8e231f9e332c5678ae5174e362c6858d631e56282c35d8bf91e5944ce83486b3198e44ea5fcce2903022a1c7388d1b17f1417656786b320ba44cc6b64f2b993a324c2648f2a9c0b3a745674dbb9b7634a47028c8b1d25381669c8acf1a1e31646fa4b239b7634a45915133a3fa2b3a7aacbf71e59428e69c8d0f0ba237d46d88d231bf235148d5909b934e2f6a73cc5931cf1316662c8ceb1d062c6c8f98d63213641a46508c9321463d548998d29233213246b98fd11c0944ce69c8d8b23e6358c74190df143644cc6498feb09922fdc74687190a8a29b48658b591a6236a47ee8d5ca26735cc7118d750ba244cc6918d6d10ca430a8afcca11756191c264915e9c0b35d48998bd69eab324c6508e8315ea2bec5d38d451b62174471184c91d1a466438c854514f2439c6798f551c85428e6498ceb194231648f98d631d06428c70287291d1a437c50d87191fd629b48658dfd1a6235740ee88651ada362c8638af515f62d9c2e88cf31c461aec7214d5d9a722c6c74190c317b23ef46918d450302174471486bb1c4547ce58d86030fb647cc5838d18a147428c6b187db143647ca84dc0fd213544ce0ee913297f319645ed4c5995ca2b3a534cd0f1a712a666968d5f0ba134b654f8db11a892a7e54f8a991a5929b65368a6918b134c65fc8d3095372a6c6d88d44a38f471c6ae4cd399a63ff458c8da499b7336c6ba8c511d29374e3598db1218217446e98ffc9feb31147174ca999523fd2684cfcf1996342454d8de122d634b407691629e5746647f54f2d9f9e2ccc7968f2b152e330c6bb4e839d062b3a54dca9b154234b284cc8351cf741c42388e7a9d07421474190989ffb2b9462080fd1ffa062c8284f5f8dce307c64486d718ea3d7a66dcd6919b602bc5f78eb51aca31bc2c78b4f1eca3b62581c44d1605426669c909919d636f46608d0f159e286c8908e51159e286c5029089186a42645679121211230947ea8d5f0ba236c46a28baf19d62eac5cb8cbd188203f47274cbda0d2324c6508a33174e38fc5eb8da519792ebe50d8ae5172e33ac6498a331c0a2ebc83f88591b2d30d683480fd198e2b4a728ca730ba237d46d88c251a8a394450280fd198e2b4a728d069194228cc5d38d8b17ae35b47e88e511a5230d486f8d22975f28cc6498ca117562ebc65ecc831dfe33346cd90de9fab2b3c6758bab2242281484c8d591faa2b3c8448a1b140a03f46638ad29fab41a46508c9314663f547028cbd1aea2f540a881871cf5393e62884911c9d422669c9121159e42646de9061218235646a28fcf2112362c5a28d75206e34e46de906121322b3c8908d59218235147e79089168a35d46758bab1942324c5198fd5197a2f545028151030e39ea81bd069206e12446868d6c97ab359442691991d1a3fa42a281b5074e232c77f911311c62f527eaca33192632846ac915f1faa436438d85451aca3fa474781511966336c7874b4599d6157c0378b4519d632a46c58a1b140a3f8c8fe8d6d21ae41741818d0d0c120ecc56c91e91c96107400e8eef18b23cb46b288ed18ca470a5a2d069192628cc70250899b7a43046a2904ca24336f46b19121211243045a28d45154d42666de90992182446472a9083159e2ca45d78c311b7a42648608ae1140a394467490191b1d420e5d38bd7159e30965708a0514363bea728c8651ca130c66de90992182446472a8ae1186230946208c35187e41a45fe8acf2112281450d8d632106286c6758ca11b7a43046d885d114e62eac6af8ae106123f845d18eff222641fc08486d7178e397c44388f91ab63bb25d1c30919d632845d585451cbe3a3408482df1746444c23f8c8320623e347ce8d75151e0e0c7774fe1943628146758ca11b6217445398bab1b7a43047f08eff1906151462c8e5f19b647a2841d0831b163bec6b68865198e2b4a77dc1dd1632414284ccfcd2132359a88ccc3d22313b160818d6ca1132b3c5418a051436143c56950a38e5246626cfc31d1f852e865d08d9e97f3332c7e78bf91a8a430455590a321b61c1c8444bf997f22aac8518a9d1d8a3bec6ac83eb1c7e31348348dfd18fe2ca47439113172a3cba63fcaab214637f438c8efb1ab20fac7628a9d1c7e31fc626906915c2332c7e78d451b6217446c58bf917ae35b48168f2f192a0c248198d27213e2b3a63fcefb1ab20fac54e8e3f1d8a31fc6768e8716423cba743c9a722692c867628efb1ab2))) (q (q (ReplayFast.packedGroup 6 0x35fc7748967146642947304ee996aa323c5c28c651e963ba47fb4d7f9ab231ac6478bf91c5e35cc6bf8a331a6e2f0c6ac8a99238e47c46988d5f0ba2351c721835315e2323c5c28a1b1b2a2b6456e90a11bee1c1c6f08f231826328a822cfc3208a235451990d31ae541166988c8f17be2c8c8d48d591532471c6b98fc300161c1c5288d9b1ab62aa48c48f2d208a37847d28acf194238047478ccf0fb239ec2768ed2a1a734dc5acd08517852c8e5ef8c8f0d763fac6cd800b23512f7e6ac8a99238e323c8b48fc318d634c46af85d117f243e46a38b851c862f7c6479169170a2c8c00391a918d6002c3838d9b15522fdc7d28e01194216945ac8f2697bf35cc5ef8dad1bc142967d2800a9e5b35646af85d1214a3cb2774cc6b074e144c77490d298cb002c6fd8d9b15523e92651cca317b92f7e8f88c1322ca39ac5ee8c6517bd35fe6bf8c8f170a366c8698aa9074e3fdc6fd8fa49aff002c8d44ee98e3634147928bad1dd137ee5d58dfa98cb328c6328d7f1e4e1512717ce2f11aa366c5548e89235138be00591a89cab35646af85d11eea42966d88d449d13002c3838e891f49327e6518d7e9c033a347008c9f19422ed42c08fa49eeb35648f88d5f0ba2351c7ba90a49533356454c51c7a38e35666ac91f1959e0faa678c6ed0c1235b2567cacf19e247c472a8acf174e38ba8f8d1f11fea41a2717ce2f23e238fc66990c11b1636c42e88d5f20d21acc8268ceb175647f45eb8d6d0c12398c6868bfd18521c1c77f8d031ac6195c4668d749c5f3f348f8906919e2359c6228e2ea3e33f348f88e8319e243046b38e9d159d3a0e5678fcd19e23a0c8738e230ba236c474e8d66a1cf439c6938afd172e33ac6508ccca1cf349c82690e719d533363838c8f18523d2c66651f1959e47c46754bd99bf2426c8c151f19f9a3a0c67891f10076359c6d885d11c46395466b8cbb209a2e9c6c58d6117b232248af91f119e200ec72a8ba71b1635846b18aa317ea2f6a8f8ccf123e239546878ba71b15343e50d8d61198e2b4a677c48319dd47c661e8e2e99e334e45678e8319e2388c2e88db11a8a47c46878df5174e38fc5e7911319a52f3e69c8e8319e2388c2e891f11a1e37d45678db11a8a2e9c6c58d612186348c6428e3f179e4134696871b0716366c69490db1bb63d7466982672332320c184884d1dce408c36b8b7c9a5b34e47418cf11c4617448f88d0f1bea2b3c6d88d45174e362c6b090c321be348a677c41717b53f3e2b08bda98bf18247314cf1979e246c8264cd3a0d21acc6694bcf9d062f3c7118cf11a7247c462f90c11a8a3f3c6658cef1a5a2a6c7418bcf1c4632746b18e29181e2b8c8f88c5f218235145d38d8b1d062f3c7118c9d1ac6413486f871b159e1b945e88e1e981f348c6078f5515c647c462f90c11a8a2e9c6c58e83179e388c64e8d630e362b3c3728fbd1c3d303e7e78ccb126e3c446f09025181e2f6a788cae322f2290c7888bda9f7b41345e8cb1917ae3fec6754e1f9c3e2f445838fbc98bf3a0c5e78e23193a358c8268ae11546317c8328d4517fa437c38d8a83159e3d9486d8fc91a26436c7b28b671c262bd457b86e509f237ba709c4df1c85344e6c58bf51a26137c72186e509f2400c0c581031c2541966b18aa315062b3c5d38d8b17ea2f6a5e7cd391ac647c468785d11bea36c45518d45179e38fc6c5906517b62b3c5facae117ea091c6139003232e3b125e7c5d11b6235145d34c9d9a72358c8f88d0f1d0632748898e2320d217446fa8bcf1b622a8c6a28bda99e3137c8264bf9a1b61c1c7304a9f953e3f3c6658bf89e473d9479151f1991647c4678911319162e148268fe919d60e9c5d58dfb1fed3c8e5a78dc51e45444e5198cea99e333c457f8cea99e333ac8348c8b170a33c45d08e609a0732946814cf1a09a33ac5d58c8b170a31ac7418cf119d6413456791fd2226002c38390cb1bfa3fec5eb8da720e5444e6758c8b209a3fdc86683a722263fa47fd871a99e3388c2e88db11a8a33c48268ceb17562e5c6458b85174e33945674cf19fee43341d3817922263fa4652871b1a0a37145a78cf11db1369e6d38d9b21ba432c6fe8bf717e235d26d3c00b235141367418acf209a388c6d385d1163636c46a2905d1f9a34e47e88e051d06413471185d11b62359c6458c6b1a8a35cc6ac8da7170a36ec57f8cea9b772e5c6758ca1146645a46dd8d2300c6001c7468e8f199e1f646da8d651e96002c3838d9b1e4e3fac7b290db182a12648528c391edd4176834905d174e362a826d04d15fe33aa826cfd1209a2c8c0038063227641a46478d2722d231ac5c28b9719d632847468e8f0d2a1b242d28db51e96002c3838a51219631a4793504d9f9a41346c58e051ace36c42e88a731fa244ec8348c8f1a4e2b3c6758ca11a16347c2648d62a09b381472a904ca2773f347028acf0d6644ec7e88acf191632748648d451b6217445398b1b20ba362c57a8afb19e63fb46cd800b1cc13fb66458fed1fd60e9c35d8ff71c8629e400550c9993a3f446458b85159e43247e88c8b1b36002c73050c9a1923fb467583a7174e3fdc5f08c4aa277359c6d885d114e6331c89d4fd19f9a34e47028acf15ca343c7418fd115ba2c6c6758da71f8629cc6368d590ba237d46d88d451ace327455c8d391f9a3a0c5678fd11636) (ReplayFast.packedGroup 6 0x43347734f759fd62fdc35d8f7498bf34dc7d68d23178634dc8fe8c8e9f5b30a41338fad001547f635991fd18be35b2647cc8f1c1a34e2647cc8f20c1341670188411b3634146c3885300222d2a69ccc8f1abe29a46ca8df51a7232046a98d5f191e29a46fa91351926335c46a8a331ae63fe46eb8aef16361dc468c8b3b2109324e6af85d1226a36c46a28c93191e29a46fa91831abe17446d88d451bae324c8c4871b0716366c86d8ddb0e323ca46cd87190e36436c6af85d11b6235146508e8d15c22bb477e8f2d0d2a0c245ac8db895c32b848d58e711a46307c6744f299e523d7c5768efd1e5a210464f8e9706122f7434a8ddd18ae35ca7afcae1235639c46918f5f19d146266af85d11b6235148c48da515da3cb28c1d1831e5a21048c48d9b1a0a361c42980111695354e6a9909b19ae2b1c54e509b9abe17446d88d451b2a426c86f8d9b1a0a361c429801123063cb464888411695437e6ca918923063cb2640cd391abe323c5348df51b2a17447e18b551902354c6d88d4521be28cc9038a550e3643bc6d28ff8a1bf357c2e88db11a8a437c69190c32356309c6b08bc2990334e46af8c8f14d237d46ca8c811abe29a46fa85d11df636c46a24efb9b2a3bec51990e09df736547e18efb15da3cb48c4871b21b63bf418e8d6a9df736546af85d12356437c6914c819902335c6bd8a1b15c23bec8338865198e2b4a640cd5f0ba236c46a28c81191e29a46fa8c27163235ea84dcd5f0ba236c46a2909b1e5a324442091891b3634146c3885300222d2a84dcaef187e426c73690732009426e460909a96972d2c8358ed4a3072bb48c1508583ba2d6a89ad1351466438289acd5f191e29a46fa9135210a1c6c5808f28a10b2b848f99084a26b324c7f586bb2109460e5d38ae1187e37e48c18e6d17b644d48b587611e8e17ba7fccbc31ff143be57690ef1e5936966eb8ae11abe17448d58e711a4633a41338da51c0607748c18f2c984f3f0c5768f2d23121c6c86d8efd063a36e258ccae11ce2419c0ee8b19200a445c6138bdb156e3c4a576cdf9213534e66af8c8f14d237d42e891f51a72354c6d88d451af633bc5768e7120ce2ca40ee8daf222e2a145ed4daf9b5e41a458c90052006043c7754e71820621948014d399a72365268dcaed04ca346c1328aed1ce1346e68d8bdaa3eb34c46af85d11c86351c8fa91369ce3105c7384d39991e34e46988d5f14d237d42e88db11a8a2a64663902e9a732bf46988d5f191e29a46fa85d11b62351454c8d3921be335c46a8a331ae634dc5e18a1b1ac20d4c569502f950e2b848178bdb225a105c73c91c6a10b35cc8428d7aa3e732846498d9b0e3235ec74691f3099235aa86fcfc3192631ac86f871b0716366c6ed871919323ca43f68f5f1d95326686d8ca11756307c7918c99176934e66af8a691bea174454c8d231a723efc5ed4ecb9d962ed25accb591ae52a766bd8d7316361dc45778b3b1a3241ce0ee9066991f323c8398a9d215e330a647cc8f1aa6448c5ae8d4b2245323e8918d4b191e367c8918ec91e5a310c56f8b0c991f16346b94d9fa246352c6cf91231abe17446478bf91a8e390c6a58cd720b63cb434a8cff1852002c3838a511ab638026cfc58d1ae53b266478b4d06661a540058a5118023b226accd591b3d3f666ac8fd8a15f356463e90ae95332a647144d399a72356482450699a7236bc83481dd207d3f966ac8fe499ff33fc69c507b9ab241ea830cd5920c234e2898d1311a712f768f88bdc9f8735647e14e21953238826afcd591abd359e6b38fcca0e735648394d739ab235ca8e3d1c715323782691cd231a7139ae735911b17b536566ac8fcd1abe17446d88d66a2473f346ac8d5f0ba2448c6ca91231ab2323c6af85d117f22e3457e8e2e9b2b36c46b38d531b2a2bfc8704d959ab2354c66b8d951ae628146bd4e2f9ab2335c7178bdf164635cc67b8ccd1ab231ac6478bf9170a357c2e88ca115523c8c5d48bb522ea3d2a666cbc31a6d2f7e7178cd717be33345e18d3699ef356467b8c8f170a31947304cf79f8633dc8f88c8f22d231ac5fc8b8519422aa47918f27175230545da8bc31af646ec6dc8ced199e1ca46688bdc99ef2f0c69b4ccd98d6323c5fc8b8519422eac7918aa89c5f356466b8e2f164628146b94e2f9ab2335c5ef8e2f140a35ca554c71b155233327a5cd59191e2e147a58cf700161c1c5288fa51b36356c6fd91891c023f0c7968ccf22ca3422591c4df1645448e7e68d591abe17448918d591abe17446478bf9171a41146bf89671dd246a26bfd04515fe35fc8d451239aa636c46b3912315fe4382891d123191632045c28d37174246a2891cafd1ab234c46af85d119162fe46a38c6b19022e1469b8d95224635646b98c811a6e322c8b48d53170a002c3838d9b1f2e40ec7f48feb18ba47bc5aa8607241947be7e190851af531768f88a99238e35646b98b851c8631748f78bdd1826378441a8cc71789448e8668ff7224632945d48f230e360e9c7f44bc5978a1ee48384d95990234dc6458bf918d62e146ca8d591abe17446458bf91a8e36c46a28d531976002c6cd8bf71fd63d5435d8d7b1c862bc454f8e551f8536568668ff7224632945d48f230e360e9c7f44d259ab234e46af85d11a493ba657f90a49aff002c6cd8aa91f4941166ac9045191e)) (q (ReplayFast.packedGroup 5 0x2d8c5b28afd15563d9438d8f931daa29ac7f28d7317ee06440128b9c9ae735cc7e18b6521f629ac7f28a871c42346a7e1cfc3204e2f6c87d848315f2445a5edcd5f1eda2f6a710cd5f1ed93f965b18fe51c42174487c8ccaa04f2bf4631902695f32be487dcafd21f63f2c865800b191a38445348dcf1a493f2e5558a691abe174487c8fcb166543ee57e907b21f529a66af8a691b2a37d45b18b65192e2bf46458f650e363e4c76a8ac32196357c2e890f919962c045c18b571f86323c8ed8fe91ae636c47718d45173e36b476f8b531531323e645800b074e38425c1cafd1916432c00585131c212d5e57e8c9716ae2e0c7714aab95562bf25b1cb6315f9325e64b8afc96cb2d9457ecafd1c2a323a57ecafd23ea357c2e88db11acd47d68fa8c8f2322430c07e802116b635ea861cd5f0ba2430c6918db1190a099c6a28bd91a0a3cb28facc8f23ea31046af85d11d0a36c46a24e859d0a2f6c6778a8521ed2bf657e8ba696b72d6c6eb4ba79abe29a46ca8df5174e34c46af85d11b6235145728d731b5a47d45a691651e592d366458b4d1082002c5288d011c1230045a55165991e0f246989165083a42648e34dad9b5a2b8c73591c695cb2b947e78d370d76322c0128feb1b36002c7304d37978634da7e7cae523ea3f3c5718d311abe17446d88d451f5a348c7aa90251e22471a7e7cbc31a6d3c4678891791f9d2b966af85d11b6235145728d37191e3eb48fe8d2295cb00945728c8b17f22e146358e931eaa2a7c35d8feb1b36002c8668bb5175232947914f55804a3d546cd800b23514096647902521d245b45ed4ba79abe29a46fa8ba71ae630a469b8bc31ae630a469b8fc3170a322c6358c8f1a8e1c6c6cd800b219a3fdc2898bb5175a3c945aa916723e9351e6148d37191e273c5728d311abe17446458bf91a8e337463a8c8f139e2b946148d371abe17446458bf91a8e3f0c5c28cdd1c86273c1a98cf09c87390c5aa91a9182e2b748a08d591bb9305e60b8d5f0ba236c46a28c6b191e002c3838a51214a3e8c5a78f231cd23e4c4ab8513186635a47018d231e5a30ec6058c47083a3acc5ed8e7f0caa2bcc7864c75a38e459c72191a918ea2b748a08d591bb931d66af85d11b6235145c28c8b18d6323c383837f214a3c8c4ab8c751c0644c47968c3b148610741be8eb3183a30247488bdaa2cf273c1a98cf199e2459a614cc8b170a323c6af85d11852348c5d58ba123512eae61d8fc317563a4c6548b0317b93a4e645871b0e0e3a4a614cb85191630a45d09168974f357c5348df519162fe42e88db11a8a2e9c62f8fc3191600947ba8fc30e36366c6948ffb0016) (q (ReplayFast.packedGroup 1 0x37e45558bda95fb2bf47b2871b2196214c3098c911c062104133908a96cb36545b28aab21f6357c2e88b6314d63f647f28db11666351461f8e8496c7) (ReplayFast.packedGroup 0 0x30f45b28b0d16ca2b9c87d4c3d96ca30f487d4b6596ca365487d8afd1e5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10005040000020000040180050000004000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10005040000020000040180050000004000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  exact peel_all [8,34,47,58,66,103,106,114,134,160,162,175,176,186,209,234,240,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b80,b81,b87,b88,b93,b104,b117,b120,b121,b128]) rfl
