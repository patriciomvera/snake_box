import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 136904298930391)) (leaf 434515632827)) (.fork (.fork (leaf 53565813) (leaf 140204577906811)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4489629) (leaf 457335431929)) (leaf 66526426882133)) (.fork (leaf 4506093) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 136904835670185)) (leaf 105015105675311)) (.fork (leaf 99509896388629) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4465183)) (leaf 4260129)) (.fork (leaf 4424105) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 47830836387863)) (leaf 99509627953173)) (.fork (leaf 851768033450251791294590943256) (leaf 681))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 53332287234073)) (leaf 452368769771)) (.fork (leaf 62127843385361) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 72019286745091)) (leaf 45631544647683)) (.fork (leaf 4374789) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4571561) (leaf 132507057823917)) (leaf 4391281)) (.fork (leaf 135801968320663) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 55974555)) (leaf 135804250415255)) (.fork (leaf 4276601) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 1247920940039705221737177874552)) (leaf 30238650343447)) (.fork (leaf 437334549187) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 140202833862863)) (leaf 1005271996146377638875499642902)) (.fork (leaf 95115071037453) (leaf 4227345))) (.fork (.fork (.fork (leaf 4407775) (leaf 62129454243913)) (leaf 792339655980340863884071403552)) (.fork (leaf 70926889525345) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 50064736314)) (leaf 57731273482279)) (.fork (leaf 4276505) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4268551)) (leaf 671)) (.fork (leaf 112711552868493) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 53332287299657)) (leaf 822024830477183337389646970892)) (.fork (leaf 4489725) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4587999)) (leaf 476799378221)) (.fork (leaf 4309265) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4456951)) (leaf 124801482793059)) (.fork (leaf 130307497500845) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 673) (leaf 34636696870927)) (leaf 111610833232003)) (.fork (leaf 130303739076653) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4489645)) (leaf 1143928535060736335292688089166)) (.fork (leaf 990414902064898750246514917392) (leaf 4276487))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 125909316690019)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4506001) (leaf 4538781))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 26)) (leaf 48934106603603)) (.fork (leaf 106115691372719) (leaf 55777923))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 4366867)) (leaf 4489727)) (.fork (leaf 70926621089897) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 625)) (leaf 51944013910)) (.fork (leaf 69823216672815) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4538769) (leaf 1262776220732490710621275799678)) (leaf 812149115899509319876720771140)) (.fork (leaf 123709622493385) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 861672761804897222335639683100)) (leaf 4505993)) (.fork (leaf 4473317) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4243781)) (leaf 841863303177095435342177665044)) (.fork (leaf 18143888236565) (leaf 4456937)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4211019)) (leaf 4342049)) (.fork (leaf 1079557465668652625655670014100) (leaf 478410187567))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4309255)) (leaf 1119161876109595754168954421316)) (.fork (leaf 35738356211759) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 911196409186092210183895384112)) (leaf 139103322218701)) (.fork (leaf 53795217) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4407727) (leaf 66524279119897)) (leaf 4473301)) (.fork (leaf 4210975) (leaf 128105521160329)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 1242968575382764907675556167798)) (leaf 140200686117039)) (.fork (leaf 439213826761) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4424109) (leaf 138003542139035)) (leaf 43488321625)) (.fork (leaf 940910596906454227163330347068) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 673482904471784551806394269704)) (leaf 68726792233005)) (.fork (.fork (leaf 123709622493337) (leaf 58384767)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 85221748859011)) (leaf 136905372803301)) (.fork (leaf 4325697) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 443375084243)) (leaf 56171187)) (.fork (leaf 140203907735727) (leaf 53401953))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 464584073995)) (leaf 67626341195803)) (.fork (leaf 140204713140347) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 451026428647)) (leaf 4587977)) (.fork (leaf 812149115309177476872504115208) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4227393) (leaf 128107668906183)) (leaf 911196409186092209084383756336)) (.fork (leaf 53332287348809) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 43435608825863)) (leaf 58384685)) (.fork (leaf 68727060930605) (leaf 442032743119))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 1188490447982663666200514658400)) (leaf 1064700371882249584611865968782)) (.fork (leaf 437603017411) (leaf 53614971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 95118293082253)) (leaf 4407703)) (.fork (leaf 4243837) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 455724622579) (leaf 68727732084829)) (leaf 4456953)) (.fork (leaf 4210951) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 67626072694811)) (leaf 639)) (.fork (leaf 50601672770) (leaf 54483429))) (.fork (.fork (.fork (leaf 4571523) (leaf 713101823203226734181224775704)) (leaf 4301323)) (.fork (leaf 458812007165) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 40266702889)) (leaf 55253571)) (.fork (leaf 4522423) (leaf 4473289))) (.fork (.fork (.fork (leaf 435992208065) (leaf 66528037642313)) (leaf 473980461859)) (.fork (leaf 473577759523) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 673482905652448238364382052364)) (leaf 4358529)) (.fork (leaf 53823291506) (leaf 58384765))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 473711993635)) (leaf 4325657)) (.fork (leaf 54532587) (leaf 48930482233367))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 70927023743041)) (leaf 70926621122649)) (.fork (leaf 7194383321030331514884) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 1109271653573455062323789299776)) (leaf 99513654485013)) (.fork (leaf 56630687948871) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 55630449)) (leaf 4440573)) (.fork (leaf 1049843277800734667185862017064) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 58384705)) (leaf 463241732871)) (.fork (leaf 105015105871919) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4358523)) (leaf 98)) (.fork (leaf 100617059377319) (leaf 53746059))) (.fork (.fork (.fork (leaf 51809779796) (leaf 66528440164409)) (leaf 132506789159081)) (.fork (leaf 136901614297269) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 822053844696854088489839919116)) (leaf 629)) (.fork (leaf 136905775308983) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 4374815) (leaf 458677773053)) (leaf 5218911)) (.fork (leaf 4391241) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 708149458509379421723259224078)) (leaf 827006209981051255601953816590)) (.fork (leaf 623) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 470893077275) (leaf 5021876)) (leaf 61029942616163)) (.fork (leaf 53331750035473) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 127008827564131)) (leaf 136904298930377)) (.fork (leaf 53330676293663) (leaf 4407751))) (.fork (.fork (.fork (leaf 4424185) (leaf 51129505521691)) (leaf 55433817)) (.fork (leaf 4424149) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 131403384938543)) (leaf 51132458639373)) (.fork (leaf 136905641205941) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 69827109511223)) (leaf 1084509830362490931463398277174)) (.fork (leaf 46734143692805) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 140204578889967)) (leaf 62128917192777)) (.fork (leaf 99509359501333) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 55614063) (leaf 4489665)) (leaf 136905641074869)) (.fork (leaf 69825364418591) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4227401)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4424177) (leaf 4555257)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 649)) (leaf 70927023743073)) (.fork (leaf 464449839883) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 45099130993)) (leaf 123710025179351)) (.fork (leaf 34636696870935) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4587983) (leaf 4506057)) (leaf 4456945)) (.fork (leaf 130) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 881482221023039860632889884708)) (leaf 4497955)) (.fork (leaf 4227457) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4243787) (leaf 4473303)) (leaf 123709890928845)) (.fork (leaf 58399683) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4358445)) (leaf 4260161)) (.fork (leaf 66526426865689) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 56515293)) (leaf 57269049)) (.fork (leaf 35737953558581) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 70925010280481)) (leaf 4227353)) (.fork (leaf 130303739125805) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 58384737)) (leaf 42336097181701)) (.fork (leaf 1228113899115946189564484649072) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1138976170440675999679115264076)) (leaf 1084509830362490931464203714614)) (.fork (leaf 117111747322053) (leaf 133))) (.fork (.fork (.fork (leaf 53926305) (leaf 110512261243017)) (leaf 4571535)) (.fork (leaf 48933703852101) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 85222151577731)) (leaf 134705812644067)) (.fork (leaf 4473239) (leaf 4440451))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 135804250415303)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4211023) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4424089)) (leaf 4456879)) (.fork (leaf 4211071) (leaf 4522489))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 30239724199943)) (leaf 61027123585039)) (.fork (leaf 792339658304644129070137081888) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 48934106603545)) (leaf 54303183)) (.fork (leaf 56548065) (leaf 172))) (.fork (.fork (.fork (leaf 54139323) (leaf 70926084202601)) (leaf 134705544077493)) (.fork (leaf 70927023825015) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 950815326183454880137596371008) (leaf 4522453)) (leaf 58006419)) (.fork (leaf 4243795) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 137997098901595)) (leaf 139104127393965)) (.fork (leaf 138003407855771) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 139105067032699)) (leaf 128104447402121)) (.fork (leaf 44535388905489) (leaf 70925010329681))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 113810124972175)) (leaf 70926889394241)) (.fork (leaf 132506789388457) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 53221707)) (leaf 454248047345)) (.fork (leaf 1143928535577249675705230868558) (leaf 4456897))) (.fork (.fork (.fork (leaf 40132468775) (leaf 85218258296859)) (leaf 56351433)) (.fork (leaf 1129071441495703231432567619656) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨(monoC true 21 8 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 762606125262424593148619816980)) (leaf 4506061)) (.fork (leaf 42334217707533) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4440501)) (leaf 47832446984199)) (.fork (leaf 4260169) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 87421577420827)) (leaf 4530727)) (.fork (leaf 139103322218653) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4276569)) (leaf 56630151028807)) (.fork (leaf 473846227747) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 57072417)) (leaf 35736342749201)) (.fork (leaf 4587981) (leaf 58384695))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 53762445)) (leaf 455590388467)) (.fork (leaf 30238247673863) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 58219437)) (leaf 985462536780692576485103419406)) (.fork (leaf 4588017) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 56924943)) (leaf 69826975162423)) (.fork (leaf 24740152582149) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 931005867666333557035696324664)) (leaf 1010224360840251973481320841240)) (.fork (leaf 1129066605497276867736515969096) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 460020114175) (leaf 577)) (leaf 101717107974313)) (.fork (leaf 136905641238745) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 140204444672215)) (leaf 69823350956063)) (.fork (leaf 99515801968661) (leaf 4243789))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 47380054034)) (leaf 136903762026697)) (.fork (leaf 47830836371463) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1049828770395719859609753681960)) (leaf 46732801122309)) (.fork (leaf 461496689413) (leaf 4235779))) (.fork (.fork (.fork (leaf 54696447) (leaf 1208304440598833875863278780520)) (leaf 96218475782191)) (.fork (leaf 85214097530891) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 454113813233)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4325729) (leaf 39192829977))) (.fork (.fork (.fork (leaf 49796268086) (leaf 931005867666333557036501762104)) (leaf 35737416605713)) (.fork (leaf 4342093) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1238016210762704572061983604852)) (leaf 4456887)) (.fork (leaf 51407077454) (leaf 467805692693))) (.fork (.fork (.fork (leaf 42817151055) (leaf 125908377215173)) (leaf 58384743)) (.fork (leaf 4227417) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 107212249784323)) (leaf 140202833862815)) (.fork (leaf 99516339658901) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4440523) (leaf 1228113899115955198962762645616)) (leaf 4407803)) (.fork (leaf 871577492225609516479488393248) (leaf 70926621139033))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 52642485)) (leaf 53332690001951)) (.fork (leaf 1183538385630951721292142985310) (leaf 56711925))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 43433863536647)) (leaf 846815668756404478836625424406)) (.fork (leaf 583) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4538831)) (leaf 461765157637)) (.fork (leaf 25840603750407) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 44964896879) (leaf 4243805)) (leaf 4522391)) (.fork (leaf 58384647) (leaf 100617327796375))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 16084238292916330507)) (leaf 99517413531813)) (.fork (leaf 4489697) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4506029) (leaf 990414902064898750246649167888)) (leaf 52231030431771)) (.fork (leaf 631) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1084509830141125496230477217846)) (leaf 69827243532351)) (.fork (leaf 44) (leaf 4571545))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 1158785629363652716749034913876)) (leaf 125909315919971)) (.fork (leaf 4432411) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 124807791796355)) (leaf 70926889607285)) (.fork (leaf 96214716899367) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4588005) (leaf 124806046703747)) (leaf 136901614280857)) (.fork (leaf 655) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 62126769446957)) (leaf 436126442177)) (.fork (leaf 58022805) (leaf 4424081))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 871577492225609516479219892256)) (leaf 4506063)) (.fork (leaf 86322065793051) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 140203773255855)) (leaf 4407731)) (.fork (leaf 4358513) (leaf 44532435656717))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 53025075)) (leaf 4555235)) (.fork (leaf 1188499817268455153417153937504) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4538849)) (leaf 136904835801289)) (.fork (leaf 4571549) (leaf 55990941))) (.fork (.fork (.fork (leaf 58384741) (leaf 62129856897071)) (leaf 435857973953)) (.fork (leaf 52883652708) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4522495)) (leaf 57088803)) (.fork (leaf 4473267) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 56367819) (leaf 53332555702301)) (leaf 970605442699177659059233914888)) (.fork (leaf 935920755438411884356153589818) (leaf 65428391780451)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 70927023808609)) (leaf 58383297)) (.fork (leaf 4432411) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 42682916941) (leaf 4456849)) (leaf 68725718491165)) (.fork (leaf 767577834835439090877182820374) (leaf 648721082183211673325238550535))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4374811)) (leaf 4309361)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 841863304062557166928214392852)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4571575)) (leaf 96214716899343)) (.fork (leaf 120406926319643) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 56154801)) (leaf 66526426865737)) (.fork (leaf 4530727) (leaf 47834057990151))) (.fork (.fork (.fork (leaf 54352341) (leaf 18144022454287)) (leaf 1138976170883411369896696709196)) (.fork (leaf 58384761) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1109252612881106658073752371264)) (leaf 1168690358493065901385463300184)) (.fork (leaf 123709622509781) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 62125695688749)) (leaf 599)) (.fork (leaf 4473335) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 4440571)) (leaf 46843117578)) (.fork (leaf 131403384741935) (leaf 44025258081))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 87421711769627)) (leaf 822053845287149898848545570828)) (.fork (leaf 635) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 101717107974297)) (leaf 4325759)) (.fork (leaf 58384665) (leaf 4424117))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 1049843277800703140339202981928)) (leaf 1109271653573455062324326301760)) (.fork (leaf 68727597867061) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 438945358537)) (leaf 43432789811215)) (.fork (leaf 70926889607261) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 633)) (leaf 4522465)) (.fork (leaf 85214231748619) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4588003)) (leaf 44535388905541)) (.fork (leaf 1124119076801860423673539772486) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4555261)) (leaf 54122937)) (.fork (leaf 53959077) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4555241)) (leaf 39035280089091)) (.fork (leaf 96214716899371) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 53975463)) (leaf 96218744414255)) (.fork (leaf 80814775779332) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 478275953455)) (leaf 5014110)) (.fork (leaf 120407060602907) (leaf 58384727))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4407755)) (leaf 53942691)) (.fork (leaf 4588027) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1257824460501553204927940493436)) (leaf 53331750412361)) (.fork (leaf 137997233119323) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 54843921)) (leaf 69826438291503)) (.fork (leaf 101716973494325) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 841863304062557166928214507588)) (leaf 1247920940039705215139034103928)) (.fork (leaf 70927023349823) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 4489723) (leaf 69823216607263)) (leaf 4210991)) (.fork (leaf 16079734143533146123) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 767577834835439091427274276902)) (leaf 47833655336967)) (.fork (leaf 443643552467) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 70926889590881)) (leaf 4506089)) (.fork (leaf 80823433846787) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 39058595863)) (leaf 53778831)) (.fork (leaf 453979579121) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 53598585) (leaf 117110136348821)) (leaf 95115071070253)) (.fork (leaf 69826572574823) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 1218209169838954549289179250796)) (leaf 1138976170883411369896697167948)) (.fork (leaf 53332689936415) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4571567)) (leaf 4211047)) (.fork (leaf 56628003266567) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4440477)) (leaf 52822711)) (.fork (leaf 55528894341157) (leaf 4358465))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4456841)) (leaf 118211393167559)) (.fork (leaf 56908557) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 127005338443943)) (leaf 1188499817268446144018875940960)) (.fork (leaf 69827109511271) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 4440533) (leaf 112705378295877)) (leaf 85221614641283)) (.fork (leaf 55401045) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 1188499817268455151218130681952)) (leaf 812149115899509316028228730888)) (.fork (leaf 107211712913411) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 139104664461493)) (leaf 55958169)) (.fork (leaf 4309329) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 62127843434573)) (leaf 45501833335)) (.fork (leaf 464852542219) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 476933612333) (leaf 29139004465157)) (leaf 4358451)) (.fork (leaf 4243835) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4473337)) (leaf 464718308107)) (.fork (leaf 1010214688548219814063071363096) (leaf 4522493))) (.fork (.fork (.fork (leaf 4563499) (leaf 812149115899509319876720754696)) (leaf 4424093)) (.fork (leaf 70927023611969) (leaf 53332555800609)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4555237)) (leaf 4522491)) (.fork (leaf 56187573) (leaf 4440565))) (.fork (.fork (.fork (leaf 4571585) (leaf 54499815)) (leaf 851768033450220264447797690392)) (.fork (leaf 68727329169461) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 441898509007)) (leaf 457066963705)) (.fork (leaf 1119166711812874212685653246020) (leaf 4227441))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 48934106112023)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4506031) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 119311307448473)) (leaf 35737953542169)) (.fork (leaf 51132995575877) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 66528305913909)) (leaf 72018749874179)) (.fork (leaf 101716973658265) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 139103322218709)) (leaf 134702322458677)) (.fork (leaf 647) (leaf 4588013))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 119311441272983)) (leaf 4440493)) (.fork (leaf 99517816021045) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4473241)) (.fork (leaf 1005271995260933923337441165334) (leaf 437737251523))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 103916265447477)) (leaf 15976151900248694787)) (.fork (leaf 831958574674898568059919368208) (leaf 56629748359175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 85214097530899)) (leaf 53331750395977)) (.fork (leaf 792339658304644129070137147440) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 46734412161093)) (leaf 4596271)) (.fork (leaf 95117218521101) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 43431850270727)) (leaf 4587989)) (.fork (leaf 58384725) (leaf 4276553))) (.fork (.fork (.fork (leaf 4571543) (leaf 130304812884013)) (leaf 14844816416771)) (.fork (leaf 48934106505241) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 688339999733990172990103502854)) (leaf 4440531)) (.fork (leaf 58203051) (leaf 4424141))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 53331750412305)) (leaf 56138415)) (.fork (leaf 70925010214945) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 21442020302851)) (leaf 4210999)) (.fork (leaf 124805644050563) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 106115288703129)) (leaf 54335955)) (.fork (leaf 132507057627309) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4506059)) (leaf 57645927)) (.fork (leaf 53205321) (leaf 460288582399))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 121510330736797)) (leaf 802244386511814691661852196868)) (.fork (leaf 105015642808479) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 46574649350)) (leaf 955748349207967563039883952259)) (.fork (leaf 911196409186092210184164016208) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1129071441495734758279226654792)) (leaf 41877512257)) (.fork (leaf 66527500755017) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 66526963769429)) (leaf 4522397)) (.fork (leaf 57662313) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4456857) (leaf 57629541)) (leaf 31339772813337)) (.fork (leaf 55073325) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 96211495673871)) (leaf 4407799)) (.fork (leaf 136904298930329) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 55531042086981)) (leaf 472369652513)) (.fork (leaf 615) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(monoC true 3 2 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4522393)) (leaf 66526426767385)) (.fork (.fork (leaf 67626206978075) (leaf 4473257)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4374841)) (leaf 85214231765019)) (.fork (leaf 29138736029701) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 35738356146207)) (leaf 70926620958785)) (.fork (leaf 1134023806189555049689116655690) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 120406926254107)) (leaf 470758843163)) (.fork (leaf 4555177) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 990405230067978467210733617168)) (leaf 52229017165851)) (.fork (leaf 4210971) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 4424173) (leaf 86322064891931)) (leaf 18144022437905)) (.fork (leaf 96218744217647) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4342039)) (leaf 4588001)) (.fork (leaf 35737416622125) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4260113)) (leaf 39033669476355)) (.fork (leaf 123710025162959) (leaf 140202699579599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 43891023967)) (leaf 54494462076)) (.fork (leaf 1252872095844639916863203786938) (leaf 5021748))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 72018481422339)) (leaf 55056939)) (.fork (leaf 4407711) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4489713)) (leaf 53332690018385)) (.fork (leaf 61029808365639) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 437468783299)) (leaf 54680061)) (.fork (leaf 136905372803273) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 53332690001999)) (leaf 98416693764227)) (.fork (leaf 457201197817) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 693292363247137775041065943048)) (leaf 53331750412365)) (.fork (leaf 4424181) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 461630923525)) (leaf 123709622509769)) (.fork (leaf 693292364427837485998026178580) (leaf 4456873))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4473333)) (leaf 70927023808625)) (.fork (leaf 4424161) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 140204578824415)) (leaf 4407759)) (.fork (leaf 4374801) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 56875785)) (leaf 861672762837928402911926845468)) (.fork (leaf 52212482138) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 53286355050)) (leaf 4555181)) (.fork (leaf 1247920940039705221736103870584) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 4374809) (leaf 836910939368709853920291733522)) (leaf 87421577486363)) (.fork (leaf 121506572230797) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 119311441764563)) (leaf 58384717)) (.fork (leaf 1242966761957119472988094644342) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4325757) (leaf 443777786579)) (leaf 85218258313243)) (.fork (leaf 458543538941) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 53328528744465)) (leaf 866625127531766708720460546126)) (.fork (leaf 44535523123217) (leaf 4243813))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 136904835899561)) (leaf 673482905652448238364382052360)) (.fork (leaf 69826572574767) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4473305)) (leaf 66528440279095)) (.fork (leaf 4571573) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4506097) (leaf 69825364418639)) (leaf 4596271)) (.fork (leaf 4538777) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 14844950634499)) (leaf 53332555767885)) (.fork (leaf 53008689) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 450892194535) (leaf 99517815234611)) (leaf 4506085)) (.fork (leaf 1059748007188411278803332268172) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4243717)) (leaf 911196408632676376074215096368)) (.fork (leaf 827006209980988204657079271438) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4440525)) (leaf 25839664226311)) (.fork (leaf 4424129) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 53332287348821)) (leaf 931005867666333555936184696888)) (.fork (leaf 57613155) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 4587973) (leaf 47832447000599)) (leaf 827006209390692394298373619726)) (.fork (leaf 4522421) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 53331750363153)) (leaf 139100905971885)) (.fork (leaf 817101480593356629586108497930) (leaf 55024167))) (.fork (.fork (.fork (leaf 4227425) (leaf 4563499)) (leaf 653)) (.fork (leaf 58384693) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 76424849481731)) (leaf 443509318355)) (.fork (leaf 127008828317795) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4374849)) (leaf 89620063739907)) (.fork (leaf 4555201) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 58384753)) (leaf 54876693)) (.fork (leaf 673482905652448238364382035976) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4358521) (leaf 106115557138605)) (leaf 53332287332425)) (.fork (leaf 122609976598727) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 42334217674757)) (leaf 4358525)) (.fork (leaf 45636067449) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4506083) (leaf 7129)) (leaf 4243739)) (.fork (leaf 1228113899115955198964373258352) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 99517816152117)) (leaf 645)) (.fork (leaf 47834058006599) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 65427854876743)) (leaf 250)) (.fork (leaf 123709622509721) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 61029808201775)) (leaf 439079592649)) (.fork (leaf 14844279480323) (leaf 4522487))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 57432909)) (leaf 4268551)) (.fork (leaf 665) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 35736342749209)) (leaf 40669405231)) (.fork (leaf 4571529) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 57285435) (leaf 643)) (leaf 139105067180253)) (.fork (leaf 101716972740661) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53331750395921)) (leaf 673482905652376172523805573128)) (.fork (leaf 128106594902153) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 585)) (leaf 55827081)) (.fork (leaf 72019286728707) (leaf 4211039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 132506789388489)) (leaf 58186665)) (.fork (leaf 54663675) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4538837) (leaf 55040553)) (leaf 56892171)) (.fork (leaf 110511187435657) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 66524279136309)) (leaf 693292364427837485998026178568)) (.fork (leaf 140204578660475) (leaf 56498907))) (.fork (.fork (.fork (leaf 43756789853) (leaf 70927023824991)) (leaf 46440415236)) (.fork (leaf 1163737994057491022556762914902) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 65427989127267)) (leaf 124808194449539)) (.fork (leaf 4391295) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 55450203) (leaf 58039191)) (leaf 871577492225609516479488393296)) (.fork (leaf 4522463) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 16084304263614980227)) (leaf 53330676293649)) (.fork (leaf 4235779) (leaf 451160662759))) (.fork (.fork (.fork (leaf 57056031) (leaf 657)) (leaf 62128917192781)) (.fork (leaf 56531679) (leaf 58384687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(monoC true 11 3 (by decide)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(endC h 22 true (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 466060649233)) (leaf 68725718556749)) (.fork (leaf 822053845287203943693542834188) (leaf 4342113))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4260209)) (leaf 4571537)) (.fork (leaf 931005867408065628105368862776) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 58384671)) (leaf 4440557)) (.fork (leaf 57105189) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 122) (leaf 4309321)) (leaf 35736342700049)) (.fork (leaf 455456154355) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 70926621089889)) (leaf 4309253)) (.fork (leaf 575) (leaf 4440517))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 99509896421429)) (leaf 53582199)) (.fork (leaf 4497955) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 15971647750865510403)) (leaf 105015105904687)) (.fork (leaf 4456905) (leaf 463107498759))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 95115071037483)) (leaf 38655893521)) (.fork (leaf 139103053652125) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d9a602c50d16cd300e0ce8b6698030ac45b34bff96ce1e145b44bfd96ce11ac5b44bfb96ce03cc5b44bf996ce074c5b44bf796ce0e4c5b44bf596ce27ac5b44bf396ce0dac5b44bf196ce20bc5b44bef96ce1cfc30a4bed96ce107430a4beb92662d9a5f4c61d16cd2f9e1568b6697cb1a942be4be38d4a12ec1c24be187962da25efc05116d12f764d58b6897b71a2c5b44bd986462da25ebcb6900620a725eacb690d8a0a725e9c97116d12f463e28b68979f12ac5b44bcd825e2da25e5c89f16d12f262bd8b68978f0f145b44bc596ce1b3c5b44bc396ce0dbc5b44bc1906a2da25dfcb690a322d9a5decb6905022d9a5ddcb690eba2d9a5dccb6708822da25dbcb69019e2d9a5dacb6912fe2d9a5d9cb690cc22d9a5d8cb6905f22d9a5d7cb69136e2d9a5d6cb6904e60a725d5cb690e9e0a725d4cb69051a2d9a5d3c44d16d12e964c58b68974719bc5b44ba1860e2da25cfc6a503c12e76328850b0ab61ccc126888302b22084455842b00f92e6e5b6813297331efc1544b9796ce1fd41d588470c722e560098b9386fe13aa5afcb5f0ad20ba25c7cb730a2620ac4ba857f134e2d925c8c8970cda147c5c6858708762e445af8b2d16fe0c5c22582e906e615a413d813902de2e3a5c8c2dd076a0ba25c7c62d17052e3659685c517092e2e5978b898e52040c5c14b878b8a2cbc5c2c79317072a2c1de4b7f96b6273c5568aab04b6062c3588b60970329145c08a4315da2bc45bf860897032bbc4c64b7f94221b2411d8b7d92ea15fc4d34a0d921a17fc1484a11927a28445058a0d1176130c045847294232d6443680fb0f16022c45d8a1109852dee5b98b7b0a2625d42bf882b16ca269c11d808b15e2130a5bdcb73105629045bccaed0c112dce32c820116ef1fdc11d893d16ea2ddc5068a1116e52dde5bb82b70e461fdc190823b131a022c56584c296ef03ec239886d16b2282c45d4b75941e284c5b9cb5911762dc63c5886c96df0b741da843a96db10cc1b181150e6e272c2d380dd123e03c44304b6b8802130a5b3c93916cd2da63138b678e6a104a5b2cb65147e2bbc4c64b6595da18225b1c42715521d125b0c427168e1d125afc95f16bb23d45adc9cf06892d66352859e96af1ad42974b55902e14ba5a9c18f0a5d2d4647c852e969f15bc2974b4d844e14ba5a5c52f053e06fa5a4c52f10aa06fa5a3c52f071206fa5a2c5950c292d0e108861496831bf430a4b3f87b6185259ec05b0c292cee4e08614967311943ba4b3781da1dd259ac6db0ee92cce3ba860b08b12cc63ba828f08b12cbe3ba80db08b12cb63ba899108b12cae3ba87d908b12ca629781d701c52c9e297839501c52c96297801501c52c8e29789f101c52c863ba877b07092c7e3ba845f07092c763ba80eb07092c6e3ba885d07092c664a78614962f0edc30a4b158c2a00ec14e4b138c2a266c14e4b118c2a19dc14e4b0f8c2a0c4414e4b0d8c2a089414e4b0b8c2a1c3414e4b09870a02ac3ba4b07870a25743ba4b05870a191c3ba4b03870a0b6c3ba4b018e4e038a57fc39701c52bf600d80e295f7038c4c3885095f3038c181885095ef038c45a885095eb038c2cb885095e7038c109885095e3038c1ee885095df038c02e885095db038c4e1885095d7038c3c0838495d3038c233838495cf038c077838495cb038c432838495c71b1c30a4ae186c2185256fc8290c292b761c2851101c52b6e1c281a301c52b661c2890901c52b5e1c285f301c52b561c2814100012b4e1c288ad00012b461c2858f00012b3e1c2820b00012b361c286f500012b2e1c283d300012b2624e81be958f04840df4ac583ea06fa561c03f037d2b064cf81be957f19ec0df4abd862a06fa55dc929037d2ae615181be956f1de40df4ab588ba06fa559c1bf140214ba558c1bf0dc614ba557c37d037d2ab60df82930a5d2aae0df89950a5d2aa60df87dd0a5d2a9e204829c954b026414e4aa38c6e0a72550c2c905392a7e3cf829c953b01ec22c4a9b925e116254cc2a708b12a5e3be8458952b118422c4a9390be1162548c53908b12a3e22c88b90ee92a3622c859d0ee92a2e22c84110ee92a260df813b10a12a1e0df88a910a12a160df858910a12a0e0df820710a12a060ba829c94ff237414e4a7d8b9a0a7253dc943053929e6318829c94ef0b1c14e4a75853a01d430a4a738c2e0a72538c29d05421852537c29d0a661852536c29d038a1852535c29d13fe1852534c29d0dc21852533c51d10a129960d5885094c724444284a618c06214252fc28510a129763b0885094b7111c4284a5981a6214252bc98310a12956333885094a726e44284a5186622142527c8510e5a038a526c851012e038a525c851128e038a524c63510a1291e428879d01c52916428810b01c5290e428855701c5290642883a301c528fe428802501c528f642889d501c528ee428834d01c528e6428881b01c528de428850701c528d642884c1000128ce42888b7000128c6428859b000128be14e831b0c2928b60b0829c9457233c14e4a29846a0a72513c3f505392896000808110a1288e000862110a1288600082af10a1287e2718000943b236c0004a1b8b8e000250cc72b0001285e000888f0709285600087e10709284e00088c10709284600085ab0709283e00083ef0709283600080730709282e00089270709) (ReplayFast.packedGroup 6 0x2c6427882890a4626b46bdccbd0019318e2478c630c112c9e4558be907021b9c001838705fa2604141890f01ce07cc40380d519c602741068c4903262c9a66dc8970b0e336c21d4d798e8e04a26bbc39d0179336e5a58cda9aeb2fa4455863899b7336c554874505d231946b9c3b504b60b726b8cbe1140535b627e8d6c9adf125420f8d6d8bc2204c5b14d6b988a083a6b4cb510b9134f65458d3c9acf1ccc0864d6585be00245574d6390ea147a6b0cb1b163a1bda6afcd430876161c44b4b83965e33445c14d5d9896280a6adc51b0395356626a877e9a97316c6a54d57971a147a6a5c6811a95355662e873c9aa717543d0822c99ff33fc44b4c9d993a181a6a8c8610f06149a6a7c0b5084e2d6c3244d4d8e3630026a5c5e71965339e2ea84890d7a099c03e80b913b21c54410888311ce339c0ac8571054a11140648d409a932e1c28f4d47892a1d146a2c813083d350e27e825b05ba0ed41744d2b88fa34ac2e24d2598d2171423e83730cda112c28f831710ea34943944d4189662c5409a4cc78a82331a5c7c1b7171d33e667c801c96bf2d7c2fd4cfb99f60a2a668ccd10c592d9e17487bd076a1d5a691cc690b8a11f453a825b05ba147c3688b851a4601144bd82e913d20ed424a87570bc21ef42138355183211c46138b6696c313f45b04d3f92f627a41744d2390ea348c3944d3d965a0ef444b82e9020627a4394897b0de1349e69389ba9a77037c00184b50dc934e61548d378aea1c6269ac37f0ae134ce6088639109a34c64038d2f896a000a675c6bd097233aa696cc550d822b040f54d2b85d2225c694c3b519fd349e2248cc3124534965a4842705d2225c2f086f1092a27a44bd4d238de2225a690c8210855347e06a8d1d82960e1a68dcc49164d346623785d903f9345e1bf86689a2b12545b0c41f0bc2204c5b04d138506192a688cc450df5343e1bf894498d331a41744d0d98d20ba2685c7570f79342616986c899b7336c1744d0789da1222682c6bd19d5340e14189849a031bc43944cff8876161a651cca3123d33f660c889296cf224c19284990f6a16125b5cbed16d52da661c8b68959326244e24ac5958a2b245b4c3fd0e422da409e8b6699f727d467cc2bf19a305bc6688b5f04f5339e05c882119ce220a67bc6bd0e8d33d6219836305a6338667085da99e71af41ef8cf18baa1222677ccbf0cd133b65c2883f008933ae133807c96bb0ed45ae80b499d3243c3e64ce78baa239c24481590d7a338c13382a500f9339628d869c99c726745ff867899c301ac430814d0f06149c2274cdf889e05340354cdd873a05c266dcb49084e2dbe44b8b5b16de161a593caeb16422c9c0e34cd98206245a66bc91f19ab1cdc06e85a71395334e3c9851e99a304e444b4ccf82e233361ce8376999707c458b4cc998b611da663c60f171f264c10f86a9082a2e3a5b2cc63091e1cdc4e585a701ba247c078871903f215d42dc84690f060dec293876b089e1f6c0a683e900d6060c2ed895705a600d4364843312ea04cc2bf8b6511aa2dd44c689a7047632641544cc591062082661c51b0381330664086d4997f0dfc4534cbd896a04da65dcbed037532e61288cb790c207343c18848995732ac50588bb08e62dec24787371396169c06e891f01e2218265acab107e132ce4388a6f057532c65f78b2f165a0ddc36a82fd13021f4c2b58be315ae2b6c58b4caf944e30bc1a08cad82fe295c1274cab96b221b407d8b7b091e1cdc4e585a701ba247c078886099532dcc4c64ca797d60772652c73710c2272c07885a7123e0372651c0f110c131ee63d8a0699430e1c64b81b4993f324c4534c9d871e052c45e4c9b98b618144d64b6b982221325baca1516d62dd25b2c689079215fc4ba86c916c9323e61e8c8e99332b3c5084c97921e074264acae1168a11c43e54c9386fe281a642cae1163e2c6c48e8c85114932463da8976991f06044214c8d826e12d42d14c8b83ba21cc4c0870709e532261ce8416990f243c1c74c8592ee1ed44fe4c838a3614fa640c7b503e531fe38388bd1302243c439838f03ba2fdc3034c7d8cd231ee1bf801298f30e4425a800c98ef281c63ac37f13f12df65698acf131a28545ba84c308022d9446a86c918e61a2251cca37147218244c686c916f931ce4ba857e96e7269c11d4b8f8ac62e3c44481a516e52e3e5c781b1047631c65668a10970b17145c24c6f884e0ba45ad8c6d85ba0ed2635cc650e8931a612d82dd076a10ec2c3889698cf12542f0842698cb273c3584b5b96b6062a5aecb5d0159318e4158b7296ef228c5bb4c618d4a23aa62fc641059d31763d2848a98b704444424c598ac207b262bc3af005d31564ef86c298a70d744134c518a1e067a627c9050be13136135874c989710bc0604c4992de195a623c4a9025931161e1804a9887268c3424c41863a1fc261fc4d902c530f646885ba987708e438f4c3987f6021a61bc0f710d130d62a181d4986727bc3664c3186da20ca617c90d0bfd30b613f875a985714545b34c29834e2d9a613c90b16cd30962fc8b66984709e45b34c218eaa2d9a60fc6a50b613076352822a98371a943884c1996ce103c30a4c1796ce028430a4b1996322d9a60ac55d16cd304e0f48b6698230eac5b34c0f80562d9a606c9db16cd302e35f8b6698130d645b34c079046)) (q (ReplayFast.packedGroup 6 0x272c6e88b7d0b4e269c06e84af1092381461e8df9123230343298c0f0ed2073405a80fd0a42024c6eb4e0590c22f5c3bf82b91c0a19c453b85b90f061cdc4e585a701ba21240338bcf178e1da40e682591b59381615c8a7d110e0f926fdc6251bf637e46068c0f0ed202d407e8093075937ee3128ad51b7a02e40fc88cd0e32011c215877f17aa0ae424683e5075a00b453e8c4f11c219c403e86871b3137e661e86069c07380c2aa89d31bf1380e21385e118ca1d1447e834b1bf31dfc05a8c0f0c0d37f66fe8ad51b7a1c6402386510a16156c04f869f15e637d418b8305112e2d6c16e8d29107e011428f8989138a1ccc4418821017207e446689171a7a19245a685ad05fa0ddc60b8df915aa36f40fc88cd1a7a125460b8c650bc2109c2aa89d30efe02d460786069bf31d1447e834b016a1dfc60786069bfb2b546de8719008e1944285855b013e1a7c5798df5062e0c1444b8b5b05ba34a441f80450a3e26244e287331106208405c8357049a245c69e8495169a16b417e83b90cb6152c6fe8df71bf2380c56a81f90b7234f424a8c1715da292c64c823b15a62b3c554842710c217843c184fd0a4e2494227814d036201ac67a8b650bb604cc30482d31ba218945be8dfb134e19c42578adf03ba381451c8ca69c0b2f9c0ac876901fa04141d64e038e8a31946ff85e1154e109a6fecad51b7a1c6402386510a16156c04f869f15e637d418b8305112e2d6c16e8d29107e011428f8989138a1ccc441882101720d5c12689171a7a12545968b890de22d342d682fd0772196c2a58b1f163637f456a8dbd0e32011c3288af31bea0c5c44b8b5b05ba34a428f8989138a1ccc4418357169a16b417e865b163e2c6c6fc8d410e2937f65b387451bfa350438a4dd5963e2c6c6ea4b6798ca37fc2f0842715422d9a700cb21163605645f58c25099937fe20f8b211636319440985e10dd2109c5eb8cb5178a2f840ac8beb099937f60fc85b91a7a125444b8b2d17121bc460b8aed1496326411d8ad515a62b3c554842705d221842f083b50f0613f43ab8527124a1ef422785df029a06c40358cf516ca176c099860905a637443128b7d1bf6157c01689a70ce202cc2578adf03ba2f9c3b44dfb8f1a23bc0164df995aa36f438c80470ca2142c2ad809f0d3e2bcc6fa8317060a225c5ad82dd1a5220fc022851f131227143998883104202e40fc85b9049a245c69e8495169a16b417e83b90a96305c5768a4b19322c8458d8ad3159e197c3fc84b7084e05642f08ce317d613f46328c4f124a1d1443081b119ea2d9409986091ba218944ee878d03ba2b7c3384df7963e2c6c38a8ae3167e080a6facaed15aa2aac2138dbd0e32011c328850b0ab6027c34f8aad10c21d146fa8c65122e178424a8d3c9beb2bcc5788aef0faa0c144e283170e66290c0d888830c12208405c8b649be72c7c58e8c470ac937c66258b21163604fc61287e49b5f30dc5f68c2f1b5e211a5b6cacd142208ec568898d134e2c145b684af16d61da26f7c61f06f531a65568aab18d137b661c88d29bd730cc1254d0d97aa044c53b821a9717317c27b8a930d55373e1eb84769b0329dc5ea881907ae1e3c10d8d8108052e1656a82a9170a04a45558aad0e8e373c5c38b8b0e8a31946864dcf9b9e1af26f4cb051606079c609852a971f03c45c74de798be2efc5dc89cc9bcb33a40e84da79342369a6f1ca8915062a8c29284e09bc3269c2de4ddf92c21c3c5394ddd80ca0f8c6304b8b9b0a2e1a5b0c2e915aa0aa45c08b610e3212542ba89e9017225ec4108b8b1106245c3998cd78faa27125c0cb8110c2335c08a4ddb8e66220a5aecb5d05d1331605c873319892e2e5c586f1112d37666238b1d163e0b525b0caab155a2d826ebc49f1772193a6d6cc371b59375659f87ca9ba729045bc81150e6e272c2d380dd123e03c44304dd1809a13740b48b75079226325c6c5c508fa0dcc06b821502fa0b2c01485ef11321efc3a382a90d7a2e346e7c4890a3e175433683de9b9b03ec239886d1176282c5ac4c6998d2372e6c28c6a970b2b545978b8305520dcc09487470d7a12242ea83df0cda112c28f831719b62e126e4c72507c1371e2ba823296ff12545418a8715562ab45bf8b610c920a6c05a8bdd0385337e66f85da9b8b221c6ce4b7992ea1b245bc4d2985d234a45c64dc395420e8407f4dc1963230f44214c6d96fe31b41744dbf83f216e26deccab036136ee58c8c3d123136e60368bbb10192d8e5a58b4916b7096c5ad8c6516c536de617812b0f1a202266bc0f119ad36d666388609b6712d41c84db1985e2c14581860d1b5f31ec4264dad8fea2daa6d5c45317f224826d4cc370fea366a6cecc3d17aa36726d3c73b08ed36963dd86190245368e0068283026e368662d8b3f051226b26cfcc5b167e0a244d64d9d90de2f3c2d04d9b97da213463d8a0c999b333420b4d999b1e31f45064c97871e325c5064d97985e29e42bb817e9b2b23343bf4d9384b619226c8cb190c0d363e58d8b1d0419363660c8471168a224a6c5c18312ad362661e8b1913f2229c29187951359361e61e8b19108533ce1bf884a97330c5c67d821502fa0b2c01485ef11322e643a38b9119e536165a38b6f884e2dbc1744d8387c236063928308997f32fc4254d7f9a06201a64ecc3d163232742794d7d987a) (q (ReplayFast.packedGroup 6 0x3ae662a833c9d6f311c16a4eb5988e1242759cc470f553ac661989669d5f30bc48e4ead985e1832755cc2f108d3aa653a88b29d4f2f0c0614ea5989e172a751cc4f04813a8662781729d3f29343fd4e9d985e202261ccc3911393a6e61c85789d3330cc3dd4e9798be13da74acc4b09993a4e60b81dc9d23317c3b74e8f98961f92746cc4b02a93a2e62a86a69d1331544054e8798661032742cc5509e53a0e62a89c89d0331341cf4e7f989a041a73ecc4307a939ee621820c9cf330cc31c4e779886164273acc5f139939ce54787129ce32c240664e6f98720592736cc5f0c2139ae62f80de9cd331544ee4e679866048a732cc3305cd398e62a81ea9cc331542af4e5f98aa0eb272ecc4b0385396e62f833e9cb3317c3554e579886026a72acc430815394e621894a9ca3310c1244e4f978a20b2726cc470871392e62d80fe9c93316c2a44e4798aa1b02722cc550059390e617824e9c83310c2e84e3f98861cba71ecc5b0f1d38ee54688449c7330bc4744e37949a20e271acc2f09dd38ce61785d69c6330bc0bf4e2f95661ee2716cc470bed38ae62382769c53311c3a94e2797de01fa712cc430ded388e62d80529c4330bc0da4cb595662742707cbd51c1d37e658c8df89a1b30f46864b7f98962dfa6b0cc431ac1363e6218d8e9b2330f46c84d4b8666352a562cc3915892dae61b8b6a99c7312c6714dab98be36aa5cfcbab173d2f5e5eb8cb49b73317c6dc4dd79866375a70fcc4b10a62efc2984cb398b632ca657ca81195d323e58c8c8e9adb35b41f14e1d98962a0c5438379174e14c270dcb19181a37e270ccc5b0649385e623896d119207bc2fb4d1382b2239c4414d8d95622c7c58d8c951b1a344c21a4e158f323832709c4b50bb9384648d84049c1f30f403382530b4137c65f48df096f32dd42bf8ad516f20b4c0d84e0d96623552705cc390f8538265708a0c9c0f30e42524a39985e0b0c3064e0593f22c646fc4b87967e229263acc7510952e0e5c183730cda112c28f831719b62e1a700c9f91bff0dfc3a44e038752099a6fdc88714ee36726fbc7891a812d9e26888830dfe1cca5becaef15e228346cc8dd18dba2f8c1ce87d296cb311c08b4dcd856e37326c5c76b0fb60fa46c54cf58052285e1658b6382fa34ae10a8cfb99f6035c1b98d2b05ba2d8c23e8a170b89331e663886098cb0dcc2254bcd8d3e2e2604f8d298ab62e662858db58ca234de69b83f31b692e360af8b7396e62e346348b98942f31a418b4b7399b62e3269bc0470e320efc69b4cab99561c642ba8ad305512dee5bd8b72995732ac5b9cad1036134de6de82a8959f2b3c69b8b72959f2b3c1544b5996b22dee6e6848f16f52dce6558b59959a06c25b8cb7116b1374e5ad8dd30afd2d6e5ad8b73142e28425adca151ada26326decad51b7935b66b68b5b01c6237c1c24b5b96b6214440e80e296b7000447f83849adb35b45ad80010bd60e125adc85106a6038a6b6c0e302f20e1269ecc3905a2234a6facc5f052d2dd664c823b15a62b3c34489a711aa2dd44c64dfd95e62d342d682fd1bfa0ddc60b8c0b1bf137f66fe8ad51b7a1c6402386510a16156c04f869f15e637d418b8305122e34f424a8d6d0dd20e0c4cc8223112e2d6c16e8d290a3e26244e287331106208405c81f9119a16e42158357049a017c3248b2d17121bc45a685ad05fa06e41f383b90cb60e044728aed1b9a2dec64c823b15a62b3c3bf8bd5179a2b546de81f9119a1dfc2dc8d3d092a225c5968b890de22bb46e68b7b193208ec5698acf18ca178421388610f06149c227814d036201ac2478cf516ca176c099860905a637445be89a7095e2d9c6fb80231bf537de69e849518ca17842138bd51bee1e247018aa70e2937de69e849518ca17842138b21163637dc5538dff157610fc0ac8e0119c602d46278bd117152d9e63285e1084e0ba41da875717aa2c8458d87bd03ca2a847018b671576381421f81591c02338c05a8c4f07a22f4427b896900f9381658f8b1b1a821c525e6c74505d221841da87830eae149c227814d036201ac2478cf516ca176c099860905a637442468b7d134e12bc5e6886115aa36f4466877f103206546fd87bc979b34345e18bcf17a21da405a8bcd17a2381405a4bcd97ce0bec3de863914fe1fd41f284750ce1329e6e68b7b15aa123c0d84dc598ae25326fdc0b51bf616e43c187371396169c06e884915fa29dc6e2876905f6305431c8ca7179a2f1c5f681e70a5609640e64ca7910e29dc5ea85a108ea1fd43384dfb9c0238146fd8c4f05f620043b484d110de2e8c42082e69bf731542794e058b721e0c39b89cb0b4e03744248bc3179a2f3c5e38bed03ce14ac3b481cd05f62f9c6d583c10819380e62880f9196a2f840ac4d6d9ada107a6fecc1715e62d342d682fd06ee225c56a8dbd0e32011c328850b0ab6027c34f8df5062e0c1448b8d3d092a2d6c32482dd1a52147c4c489c50e66220c41080b903f2233441f80451bfa380c57f8c510b72107c1c08aed1b9a2dec64c823b15a62b3c7028ad5017207e42dc8c9904762b4c56784fd18ca2664492874510c21e0c293844f029a06c40358cf516ca176c099860905a637445be89a7095e37ea702c5e1084e2aa43a2886110261e0c11189990a4e113c0a681b100d6123c67a8b650bb61cdc099860905a6) (ReplayFast.packedGroup 6 0x19c413887c90dd62dc2699cc3717da34ca63fcc3d163231fa630c06518c12e5e6198b969b3b16fc6178a7d1b3a360c4044db1986e36c26cdcc371b3537a662f8c131842079c69d8de8993b315464e4ecb80ca130c45d898d07923b2a809c065098622ec338804d16e136a66088da8a0232f5461e83b10b41369e62d8aa31b4d35f662d8d7c99372cf464d4cfd9562052c4b18cfc9d5312d41808ea8a01f0dfc4f38e4ea01b2ebc4a8858b0d253a4e5258537057a3a4a71dc39d087a39c25d6cbad0b5e1b5c71d500b95621ed424c8cfca0131ed43658e4ea00f1ed425f8ea8a00b1ed43ac8e70a007292c3da88731d2540065d681bd1c753ffe55882e119f93ff655880af19f93fee558864b19f93fe601c8e4e9fef051c7544ff58cd63aa27f9ca4b0a963a4a7f8ca4b0f223a4a7f7ca4b02023a4a7f6ca4b08f63a4a6f1c73b1456378a650cc3718262b845f68c2f0d0e2204650829895cf2b9c61882ea9fd72b9c61881269fd3317412b4fe798ba06227f2cc41163a098a7f1cc53164a03127f0cc3f0a7534465448d109ad72a246b54fdf950631444184fdd9506314428b4fdb98a62a1426b4fd9986228cc42d4fd797aa30f43824fd597aa30f40334fd397aa30f41f24fd197aa30f410d4fcf97aa30f42d04fcd98ba23c27e5cae7186212827e4cc3d1632148a7e3cc3d163224627e2cc53164a09b256ccc2d15b213d27e1cbed186e213265dcc3719753f0661b8bed05313efe61b8bed0a552ca66288b2302cd311658f8c4516521d8a7decb1f188a2ca41434c49989228d44cb4fbb80ca130c45d86891d953ee661b8de8983730fc58d8c1a983f30fc58d8c1e983b30fc58d8c1c9c4f2a340a588cb1c4d3ede54684b50b6e389a7daca8d06fe08c47134fb3951a1ed438b8e269f632a340ae8e26971b21840e68b8d0c3e1b7a5c7c861171e07326f7c861171a37ba684c1b11a121822631cc630361362e6c581b09f5f06c416983629f5b06c424785129ae735cc1744cc785d20da417b4c65877a01143c9883e99a30ef418b8cd118c935e61de804519a21b42669ccd30779336666c83bc97130c5c2688b891312017a67cc317008a33e42254d07862e11f46324ac995920c5a5e6cbcd060a0c5a5ccc159045a2e64473810c9a5334a412681589a5705646958d0696c72d8c31d822c9acf08b46b38b98942f0aa438a8a17075235e267ac2a900fa33d448081289b8f0aa43bf8dc7198d33de1548cf702513eae30481150d913ea601a86089f4f109c05a85e10f61351605a87451a8a1ec26c9cd93016933ee67d859909a13e9637f84d09c071c5403e8a171c053e8e38a807d1a6e27642154fa18e2a276405c4db59b6a0d5c38a4d2180fa348469b4b5f912e1ef45af85869a03340444b4f9f912e01540484b73808a11f43684d5996e635627cec72513621ff25cfc72508fe2e7a7cdc72506153e6639284029f2f1c944df4f958b521a443fe4f938b5208827c8c5a913693e3e2d4869a9f1b16a41304b4d82961f8c5a64b35829614f459a4d4d8296353258bc14b092e2c5a7c5c14b14093e260a588e29f0f12d40e78b349f0b12d408e8b1697c712d43af8be29f0712d42e94f81896a20ea7bfc4b500853df625a832a9ef712d43844f79896a10c27bbc4b5086930061bf808318013dd61bf80d117c53dce1bf83429ee30dfc41b4f6f86fe09927b6c37f018d3a9e06c89071d4d292606c880314913dae06c82c1173d3da606c898e9ecf03640cb4f6581b2085a557c95110b22aba539c951118a29ca5ebc951099e2f5a7b1c95109d13d864a8823c9ebf25440a74f5d92a219ca7adc537046e30027acc5370f662c5a7abc53703522f8a7aac53703353d4e29b85a49ea314dc1374f4f8a6e240a7a6c537136532d61ce802119693d2e1ce85ad16993a7e1ce83271d3d3d261ce84fa9e8f0e740d04f45873a244a7a1c39d0d713d061ce84289c5f19341728e2e9ce719342d98e729e7f19341b88e369e7b19341238a489e77193419487fc9e7319343f74f378c9a0d9279ac64d11613cce326876c9e63193426d4f2f8c9a154a796c5af07162aba795c5af0b9e2922794c5af04522f5a793c5af10ee2e7a792c5af13d93c8e2d787769e4316bc14a4f1f8b5e1a3278ec5af02893c6e2d789309e331da413882f09e2f1da421984ae96ef1da44ba8b769b9b263433883c902d137864c686711bc2373278ac7b511862d32789c7b500222cd2788c7b5126a3002787c7b50ad62c5a786c7b50cca2f8a785c7b50fe53c263da845a9e0f1ed40d64f058f6a19fa781c25f1c5d3c062118e2e9dff28247174efd8fce2f5a77dc15717ad3be63748bd69def03a45574ef58a5a39ca5e0c30f17813bce2648a729de3005c71b4eef917e38da776c3ed0ff93bae0388b9e9dd3154465a4ee790fa32d2772c15316993b8e1898b4c9dc3132c5a64edf90c62cd276ec62318013b6e1fb8c009db3224458b4ed78c022f8a76ac9af0e513b4e0ef89169da3208405c4ecf822a0d8a766c43302652dc626e8b709d9723545b8c40116e136666218d989b13316c6c44ec998b62cfc6c44ec798aa13ca642cc2f190936966198da4995b30bc6564dc398b6370a762cc55139135d66198d749ae3312c6b84c4d989a15b2761cc4b00093b0662784429d7f316c4d64ebd98b61a3a75dcc5b079d)))) (q (q (ReplayFast.packedGroup 6 0x2bbc5f14d3b9e2e34ea85ac5c519fe350c4278b3b16be415e53d9056a1672f0c6068c07215a2e3453b90b187623f42857cebd16bd42b66ac8d50a1572d5475c50a996ae3ae25bdcc110fea2c545068d9b04b2417a738cbaf06fe09f47384b59994e2d645bd8f0c9ba333546538b5916f630443fa8d9b141a2c146e84cbf9cd632fc70c50a797ba3962852d0a5205631cc5768faaa14b2bb463150a38cda2a2c6688cd319b61712850c383109e421c3408aa11b7236141798c6aa13f1814711509d8c0a3afa7efc81903ca372a5cecd211bb62bcc5644ea39aba3b0c7518451065a3ccc6244ea39aba3b0c2288ea29a6f2e7469b5099959e34e46e98dc7213242246558ca914212db619d8e0aa12b3f0c6988deaa0e32f8483850979a26348284dc6251cbd40a65e78e66a1332bcc6558c73213226646a18ca319aa40a47d68cff1a922b245258c73194633548138aed1f56426c4cc8149098a0c246e487d71f1a425c5e88c5f194633546398ecf15da3eac51f8c171bb62e6c7d69029179a419c6a18d3f16062c1c8138f931e4a3e6427e8dd314e229a45178a29144e36d47658887025630dc84a8f2f168e351c1d9859303c54256633906117b2425478b8b6d0dce3c3c59f90871a152db66088b0516da3efc4d28c571c66348474b880f09063f7a84dc3091b9204ac74e5099a13231cc6518cd515da221c7d550999fa6409c6518cd4964f0a945935097994633546398aed1f563eb48148bcd20ce34fc81384fd1b26376c8338d430256305c74e8a3f16062c1c5cd8f2f1ba629a45178a29144e36d476588870766078c4de8d0b1f722cfc84750959e4a04ac51f90931c663a745d08ba314523b2c7ef81af017e375a849ca3f1d3a3ac451381af1d95424658289730dce3f0c7df82ef17c9423e6498ed89a9b305c6c98c67056a30846a68c011ffe2c547f8502798e611d4813508d99e23b447d0908b2102344a845ccf11da23e840078d12a113283c5098fba979b2bcc5e65087937a1a0471e508593322a9c32f84df1df22eec7ea508194562e9c7754b838cda2e0c6348d48a0f33b446ed83df1f4a33c46898d531f42341448d81ef045e38fa841cddb1ace36d40f78d2096c332d4589c3e71d112d3e57e8b4f16262c245818c0f1bf21b547858f11184a2d845918c0f1bf200346978db315da2c5453a902b18e631c45688ad5160a2cfc3c4908319fe2d7c6a1884f20f2420c67f8d43167e2d7c6078b4f164637e436a8f1516122bf45898b031e222f1453a8c5120f6361283cd0771bb63b4469c906f19463b3466a8fab147e3f0c7df82ef18ae348483c87af0682420283cca7b137a33225b0cb29181e2d3c59787891bf200346978fb91d51420e3c48b3f1646303c6fc86d516122bf45898b031e2230940068d2f1b662bb458a906520ce40ac6398ad5160a35248359083164641948338d3f1a92303c6fc800d1a5e36cc5768b1514ea40ac6398c7115a22d84427907909f21ab432290850cda0f7c678908715922c145c08ce11a0a22047df508795aa376c7688d391945421666a8ecf20523eac7668ac9147e420283cca7b160a3efc62b89bd19912d8653d8b4f1646303c6fc86d516122bf45898b031e222f140068d2f14ea314458284fd16c2319c56483a11bb63bec7cc8fc31f7e0bbc62b90791a41420e6858d4318da03845648ddb1a523b4469c8dd320de328c7668cd51f5628fc7e18fbf05de315c690854f210631c4568880f09264202841ce531cae0de43f58702a10337346b3907f814a3aba83ecb09160a046c703507b87423be283cc4f91c9135be27e8d6ea0ef4194835907318d22b2283acaed18e641bc6518f1719aa03f47d55073965e35e65458d78a0e33b0c6b88451189141be767906d99463352815cb5b2056283c5098fbaa0d72cbc2e28c6595163192834cd8519fe008c5ae5067965e3362832ccd7179a376c5c090639da2338266ccd0119b141864cc84fd1ed2319c6c9802317b23bf282fc01317261b747a0905d97ce2bb46f590212095416e597905b19b32a2c66c505b9a02405e80b8d3ea0b33e8482bc9bd1b4d413e81a8a451486413c82a902aa09f290c82750559e2e2bb47d4505395122a0c80f8fa0a0a32a0c5428e630dda3982827cb7715da3422826ca45148640a4576902b18c533860fc8d390b72338480c504b97ce39e2824cd0b1ae6411e81d8c6ea08b16e46705043a06a290c7d48b771e2e34245ba903199be33dc818504195da305c6098bed17ce37ac73c896b061a3fac3f68f10a07f324c0098adf141940f65568aab1a9f364c6a7903b968e31aa81cc4870f362d74685502b95a240aa81bcd591aa2337c5218c73205233546518d95170a2b2e5768d089bc3378456586710d1205a2565cacb142140d66f787a91b16337c819cb85206316e46a8502f9f523c5a816cae31b5140ae6548c70a05331cc521902795da3eaa812cc0b1f85408e5768fa91e2e2f9c6f58e79204325ac7f5501f82da29c446c501d90f23ad280dcc0b04b209447e18c771b8140665218b7898c3291c5228d6d0e0608646305017955a2aac27e8d14a02b40545218aed1a1140565228c731a772bc45778ca91421312e3d48a431f523b345228de11b9a31cc6388d08964f310c6258b269a4f310c5f68d269917292c60b8c8a96e3019426188bb131a) (ReplayFast.packedGroup 6 0x462252ec70b044629726c1cd832235464680c8af31591463e6de8b751b2a40dc0fc8ed11bb62bcc564518da27245346a8518ba26e2b547668faf15e62bb466f8fa92313290c8a751879aa6124c682518585123aea8c1c3d11a2546067e48c7721a145c66ab8cff22e2350a8bfc5591a3f347c6b0517d9f922d140068f77040545ee5df8e64a2db45b4733516b9bb6355c67f8d43124a35cc66d8b9122d545e65208a3f044644dc4f18ad322e62dc48bbcba122eb28ac86d5173835e375a8b8ca7904461c2c5698e331c86375c5118577144e28cc765516fa1c62de28b6cbd316b945ae8b5862508da31ac7d28d850d2a197c5ae89d31c8d45ae6ab8cff1a86249466d8b9107be35cc7318e690cbe12dc6c28d1318d6163447e8b5c94bb38cc52e8dd6a2d312f470c516783ce43428b2cdd7144e458e0d78218a2c342b466f515f87a2139c8aec4b91a263e945ae8ba310822f4c732515b89722d728accebd193e43428abcc6b0cbe36128aacddb1aae33fc6a189990446336c5c883df1ae644dc4f184b909ce0f445ae8fa51a262f448a88a7d19323b3478c8fa922a721045d18e64a2a32f447078fd518d6008c6c2514f959235448a6cddb229a16e2591c66d07be33c47688ddb159244e463288ef12b61ab45918d52a29b3b440fc50ff95aa3b346a890fea29733a475f51499a0a07e268bcb1d1636345a8a3c65b19123aca592cc910e0d32860528ca09647437c66c8b1d163e2c8c592911f2252342c32d860519123ada68bcd17019143865798b9107be2c8458d8ddb1a2643847d25145830e342a874cb170ea1345e68b90e91cf5450e58f8b1b1a8236d28a0c70b14fa28a40958e9ca27f22846fe5129963e2c6c894513d93322dd456a8faf16f237ec78b513b9fbe3f5289ccc6919b62b2289bcad51bde362a89aced122672b246ed513194462b4c51f81fb1d9544be3028eb49c6b14141d0887f1a9d39f658e8b1b1a3e39f2719ce3314da38d2896d0df19b2350c80b8cff1aa2355c2dc81f91da2376c5648b49169635ba895cd9f1f4144a66a08fa0a24f10fc892cbe11df1448e5538ef8a2432e8410c511f96962d246b98c6f20732aa4635511b94ee221c7e9511798d6319a88ecdbd16ea2b5480c8faf16f23c5c88e901917220f7c6788c4f1b7a04144a08093222e446c68281f914ee365288bd0df19b236f45908b1b222e36f467f8d43133240e45c883df19e22c8458d8ed11a0a344c67188951a061a1c6c7503983f237ec6ca51179aae2b248728b9d1a7e376c6718ed1112a07e46818d95179e445c44085591b2640e427e89991fa944766328d7919fe2b246a18ddb13323b440fc8dfb1b2943e66328cff1a86266453f90f91fa9446e5c883df1b7a2c8458d911b1aae33fc5ae8881222e0bfc6408ce31a263b440fc8a771b29446e80c8dbd1592376c76881f914ee365288ccb1f16362cfc3e55117963a2c6c73b5115825638ca889cd510b7207e47688ddb159244465428a831c89347e68f8fc0a21f437c66c90171989442686f8cd91a7e29f45bc91090256221c8868fd306123724719510d89fa15541a58d14a21733fc6a189990e1631a453e8b7518e62b548848d0919be35442dc81f91da2376c56491051fa623ec71951098e1629f40958e32a20f31bc5ae8c2103ce402c2948e6aa20b355c8828cfea20333144cc8a7715e6221c6a88fd30b7207e47688ddb1592355c6bc8cff220b15541a58dcb1ae5410e5768af317220f7c67890431b7a32648828d95215a07e466f8ed116f2376c8718ac90e16355c6a18cfea20b2dd48828ad51f5e337c662870b220616e46a851059e2e2bcc8828bcf14ee2bcc5c883df19e21c2c4cc90e31f9e43f447d85b91c7244040fc51059a8633fc6ab8ac91bb63b440fc85b921fa37ec6c190e2a2072bcc5c883df19e22bb456a81f91f4237bc5148d8b1c763ea2662caf31a8633fc6a88d570b722b2466281f8a20328a47d05043a1be33645ba8ad5148640d481b9043202e3ea45e7870b13323b3464c8a7d1f9e23ec71950ff99be3eba87ecad515da2dd46398d091aa2337a87dca41147e2b4c6578ecb03f638ca87ccfdf1ae543de58f8b1b167e1f2a64ccad3193243d66e68a0f1426285480950f3801e4202878ca29148228fc3858e3503f60864877cba121b543b67d78d5119bd31d6607888d1bea31d485c50e1a1c2338a6bccb2d1af1439e56a8b751e2e32646f78d8b13c63c645698aed1f5228fc6e68cff1a861c2c8738a6d025638ca875cd03163a2c6c6c790e985de39da873ccff1a861c2c71d50e597220f7c6de8d291a26418e8318ac8a1c3309487050e394f204ac7194e3b94f204ac71c50e18772047c7c58d350936305c5698c0f21c20b644468dfd1ffe2c3c71d50e1981e37d2632c5c521be2cb463250df9b7a335c5e68ddb20c543765908b1b18523a5286dc5251dd538ee7ad8baf1c75436680189fd1d5533665968cd8a1af2a2c66950d59d62434e7c687d6a1a309647df4fb7968601e47db50cfa09a33545c68cb719be16e45c290149cff2c8458e8e7ea19b2bdc57a8f0ca19740d45228a431a762bb47d450c997463a62863cd850b89431663485c4a18701946b68f56a183197c2aa8ef8a17f304c7df50bd8e1629e477987b71c6128c651a8a311d8542ee4f28e6ea17313c47e450b795e2)) (q (ReplayFast.packedGroup 6 0x35e48db8cff1a861c2c8f18a2923be2d7c54081871c85478e6ab8d510b7207e467f8d73226e278c64c8f1917ce478c5f391d3226e2bb464c8ecd1f52290451f8d571aa216e40fc8ed11bb6336c5c883df19e233fc6a180e113c62b4c8468a771aae33fc6a189991ae6221c8a88fcf16ba2f0c5e382fb23722e32846d0ad1c36003465e8ec7189e1f4419782091a0a3e94689891b211a2c345b881ef09a6354c72a860518ae3af28f1cb5f1fbe42b48e18ae30f12400c36a8e1aa3c30bec82551df94522bb46ab8cff1a861c2c89b8b7523be355c67f8d430e1628a453c91dd1d39477e78b91c71f51477653c8d571aa216e40fc8ed119fe350c4cc8cdb17220f7c58e8b1f185a23ec3db87c11aa6181475a818511da356c6748e1b1d7e42b453a8bd523b33f3c5db8ef2a387355c5af913715da32647668fa9148228fc7688ddb19b62e441ef8cf11c36356c26391c3189e1f4419782091a0a3e94689873b237d470e89b8aed19323b347d48a41147e3b446ed8cff1a861dcc66d8b9107be278c5698e851d120ad407c8c53211a37f45b888a103fe0bb46a98fa511161be43418e4ca37f246c58651d395c61e2487b91659eee3fb2586ccff1a86038466d8b9107be44dc4f18ad3211a39442698b709d8f386c6ad84c713f22e4c0068f7d1ef6303489b8aed19323b347d48a41147e2f9c7688ddb19b62e441ef8cff1a86278c5698ec71d0e3a2415a80f9186237f4846828909e235f445081ff16e22c346a98ad91f4a0bb42e48683186a3bb2871c22f2383246c72851cb911a3e928dbcd5719b62e441ef8cf119fe350c4cc870b16ea31cc6de8ad5163e2c6c66f8faf1d9a2bb464c8d09236e472c88d8a79025647048719165189e474c5af8341237e1e246a082751922345c6ad87071a0a47648e151bf9b7a3e847d181f921d6476c6ca51c195aa337c7d78ecd1932355c8db91cb19fe350c4cc8b7518e62bb4684911b163e2c6c78b8be723822b5466f8faf1d9a32645ba8c7315da34246ab8cdb17220f7c6788dbd23923e840fc8d951c3600344fc8c871c263dbc5c991bea3832d7c8e08ae30f123a4c13a8df6a3b700342d191d99d0a475e7e382b5239f13c46fe51b799be2b545ba8c7315da34247d78ecd1932355c67f8d4319b62e441ef8b1f163646dc619913d239629e40959165189e473c3c48b251bed473e6788dbd1f42473c0fc91d51b2946de66f8ad516ea31cc5768d091f5e3b3464c8d5719fe35cc58f8b1b1e2e2f9c8db91d715aa337c7d78ecd193246dc5ba8f1723622b5466f8faf1d9a32645ba8c7315da342453c8d5719b62e441ef8cf11b7a3e840fc85b923b2337c56a8b7518e62bb46848d5719fe350c4cc8d73194e335444391511f9e2d745e18bc7237547666ca8e1b001a27e46438e131ede2e4c8df51d796be3f7c8e08ae30f123a4c13a8df6964b2c9474251d5981637e28e9ccdb17220f7c6788dbd23923e840fc8d95239e47466058df8a39f36d46278cf1001a356c87584c71f463a143cb91cd81f2344a8e5ccdf15aa2dd46398aed1a1233fc6a1870b1452471a8e4c78915c62cfc87b82750ea23a4c6748bff1b3e33f46fe51c794f247160958e9ca38707e46ca51c199b62e441ef8cf11b7a3e846da81f91b2a386c6ad84c723820d040538fa31aa61f448de51c194f233fc6a1870b222946f67448e8511420ad46fe51bf981a2f9c57691bf1b6a04ac53c8be719b62e441ef8cf119fe350c38589a5222a3a747d18a2f05ae3fc46a982b50c0a46f28dfd04b1bd6406c81051bda27e37628ddc2fb196e46e612c81e71f7e330c0038e6b1b56308408d8dfca36f355c5148b7515aa337c6398aed1a1233fc6a1870b14f204ac74e51b585ea356c6fc51b38ab21f4473e51b196ea2b547d78f1717ce2b8c3c48e9304ea44625a5cfa50cba36e25a4cd510b7207e47688ddb15922d245a59116a34f35442dc81f91da2376c5648b491696469a8d7c5050742372a89dcbcf227546b65799062a3572f6474b51a989f239a45308dd6a34f14141d09116a2c72e848b1517f981645fa8bdca41147e088c8b991770431412686f8cd906961e6c2aa9048a2ff1a1c8bf511fa23e453a52fca41147e45cc10c8ba1205129be7d78f16a0c719b41ef8dbd1ace354c8314fd796ea44dc5768cdf23123ea478b8bcf221e266486f8cd91a7e19b41ef8cf114ee40447ea8e0f21fa121c2aa85b91a9e07e45c68d0518120e9c3438d1e94cf2dd456a8faf1e2e2f3c5bc9019234a299c7ea8fd71cd229bc2468a5f021e18fc3d18d651f1a197c8bd8bd6a34b05247ae863f1cd2391c312865f1ac9468e53f879b1fa9468658e8b1f014a44ba533cb7515aa3ebc5bc8f1714ce2f3c7eb519f94ee2f3c7ea4b8795c22c7c58d8b86a33b0acc37c8e691b8614146e5519b814a354a8abce691c8e18948ab5199a29623b28cbca7921be33645ba8ad51f5e2de48c88f170256376c6da91430ea233a48b28d4319fe31944ad86ad1ace342c59f86051d7d45965208a3f0e16088c8b28e9ca2fb437c66c8ca719aa2dd456a8b1f16363ebc5bc919122de3c5c6ed870b00c23d947688db509fa3e340518dd703f2298429085b91cc639a465b8cb91a7e2ae4601917d18cd46565ba8ad51f5e2de478b8a3f148204ac4438dfb0fae36747c69164a3272cfc84e518995e6) (q (ReplayFast.packedGroup 6 0xbec197820916ba3e94689822f1236457a518cd571aa216e40fc8ed119b62e441ef8adf1af245e46a98cf123c634140f78be719fe350c14d845701c2322c62882b501f246e46fe8c6f1a262ad41448aa7123628c480f8405144a29b4515821912da23249078d571aa216e40fc8ed11bb633fc6a1829b0ee626646b98cdb172245445ae920d17722f1c6ae8b8d031a1a8c08d8fa503fe2d82906cfcf202230ec0c88b8d1c9a046c6298b60a41f42b470d800d1ab632f42638ebd1d12315c0ff9078a4133c5c7d49209215a483c6278c79056a03e46fe8d13051213c47e3800d1b6632f45068ebd0d2e315c906520f9aae336c5c88adf22f233fc6a180e123fa0ad407c8dfd051213c47e3800d1ab632f42638ebd1d12315c0ff917f20f1483668281ef2417246c7294c7995be2bb48fb8c7f13c20bd475c84851fc60a242788ebd1f8e315c00686d51b66400c5068beb0d2e41e2904cd5719fe350c4cc8d7314ee221c8a88fcf16ba2f0c5e38b8d03ce43446618c9305ea004c8fdcebd240f0b0c75750af9a32355c67f8d43133242bc5af8d7316ea2b5466f8faf236e481c78b913b15da2b7c6bc8dbd23f607e46ca9209168e0ad48fb91fd18fe3ae44f084851fc602946058c791d5d482656f8c17165a37f42788fc7001a36cc7548eaf068e2fb47c24c7998f237e2903cadf1af22f9c9038789200627f43fa8a0ca40f355c5af8aed15aa2dd46398cdf1a122b7c67f8d43133235cc6de91ff240607e46ca8e1b001a36cc3fa8a0ca40b2d4c744520395be355c66d8b9107be33c456a91631a0a1f44900c31f16f9458e6ab8b5f14f6336c5c883df19e233fc6a1884f20b147fe7ef911aa15f42bc6bc91b715da2b545ba8c7319be34245208a3f15be355c67f8d431332088c6de8dfb23f607e46ca91ff189e45745ae8bd31bae458c73351ff95da30cc56f8c1715a62cb48fe82b515fa03e46fe828909e23f1c00686d513f2356c6d98cbd1ede37fc2638eaf1d7e3a242a68b0f03fe2d4c8ae8c0b15ce3a6c80491fea15f35e48db8ad519be3ebc56f8d5719b62e441ef8cf116ea46c478b90fb23c6479c0fc8ed11a0a2bb456a8b7518e6337c6848d5719b62e441ef8adf1af245e46a980bb1bb633fc6a1877301c207bc8578c4f065e08247d28d13010a08bc48d8e4d15223902857cd5719b62e441ef8adf1af245e46a981ef15da2b545ba8c7319be342405d8ddb17ce290451f8cff1a86115c0708c8b18a20ad407c91b91bfa31bc6898aa7123610145158219119242bc241915ea15f2acc62d8d791aae18cc1228f35123633fc6a1845719b62e4480f8d11119242bc64187f5141942be26382f51d12314c0ff90af031a3e92857ccff1a8603843b98e411c9a315c62c8915215d47fe7388c00a3fb31fc742515d981e37e4702800d192636cc757854d03ce3efa8fdcaed15aa2dd46398cdf1a122b7c6bc8d5719b62e441ef8cf119fe350c1118ed11bb647ec68286871b32457456f8ad51886139c5be515d989e0f448ae51fb99b62e441ef8cff1a8645ec627879723d3344c8efcbeb01f2322a8f3cadf1b7a365470d800d1b661fd450651e38fa20c7c6cc515f877639028bcd1a122ab02940c28c831d5d43ee5f38adf185e355c67f8d43133235cc53b915116ba0bec5cbcb970a9a36a28dbcd79236e43ec6bc9155236e45e45148d571aa216e40fc8ed119b62e441ef8cf119fe350c111870b14f2457c68291e30232354c8758c4f09720f445ae8d1317a62e8c73351e394f2355c67f8d430e16390a8aad1551aae33fc6bc91b723c6350c38591e7226e278c8ef91d319322f9c78c51e796be479c5518ae31aae33fc66d8b9107be35442dc81f91da246e45768d43133235cc89b89e31d9a3c647d48be720063a4c36a849b1c3642b453f91511faa3f4c5ae8bbb091a37c463591e91a25479e64c8a291502061c7215155a3c635e48db8d5719fe350c427870b22aa28a48ef8a7916be061c55191e71c7145566ab8cff19b62e441ef8d510b7207e476891b915da350c4cc913713c632647668f191f5242cc88d90ad23ca470a87dcd5719b62e441ef8cf11aa216e40fc8fa1163e2c6c571878921f6350413a8d5b1d262fdc6ab8cff1a8626646b991c916be44ec6fc90aca1f744dc4f191f31e32326453c8aed16ea3c5c7d48d5719b62e441ef8cf11aa216e40fc8fa10f122b8c7688cff1a861c2c58f8b1b23922d7c87d8d0521c23504627827522aa356c74990ad17ee37e28fcc2fb16b933be6778e76a3ef356c74991f597ee37e287dc34121f547ce6ab8cdb17220f7c6788d510b7207e47d0878915c62c7c58d8be71fda3ddc6fb51f197a6399a8decfcf11f63a72875d0eb0b4646f28afca2904aa390a8bccd57226e2bb464c8ecd1f5235442dc81f91da2376c66d8b9107be33c467f8d431332088c6fd90ad22f234148af91daa1c343ac2d18e84a27729fc89d515f989e457a8edd0eb23b545e689b8aed19323b347d48d5719b62e441ef8cff1a8645e462787970736101c6898b5d17d603e487051ef8bce47b635b8dcaa3d7355c67f8d43109e392c5488e48a3d3361421f8ef8a3cf140c72551e597ce386c36a9003162a356c26383771e8e003465e8aed1d8e3ae46be8ebf065e18147f151b99a86314415a80f918de344c5539124a11b232477651e39aae) (ReplayFast.packedGroup 6 0x350c53b910523ba48840898bbb18d6361432f91229ae3355c8db921f16be34646b891b71aae33fc6a189251ae644dc5768cc1189e45c46608c4f1aae337c88090ad1aa216e40fc91b719b62e441ef8cf119fe350c4928d73181e37e40068d5b197a45b46c28c6f18d62cf46108ffd18a234b420d91691a0945c65ae8c791b0a31ac47e917111de1fe464c909b220545c66278d5719be35442dc81f91da2376c8db8cff1a86249466d8b9107be35cc89b8b751c8e39a48ab84b701ea3ea46898fa51d9a05dc64c91711e2d488e8db8d5719b62e441ef8cf119fe350c4928d7316422c6c6f88b5d18f236146378c6b18523a3c62788ab1a5a106c6825221a36e355c67f8d43133229dc8828fd4a43f355c67f8d43109e35cc2ef91af14f62a8c4de8e4aa1f7321c7f8521d95c62cfc58e8b1f16363ad43e5876717fb0ffc6fe513b8566398a8eed1b71aae33fc6a18999220a3f4a881cfa91d9933066ab8cdf220242b45768d510b7207e476891b719fe350c3858b751982355c66f9101215a35442dc81f91da246dc66d8b9107be33c467f8d43124a35cc6078df90daa27e46408cf316c2344c8b684b71b0a31bc6358c211cd60e9c682841b0a9e34b2660cb5d198232645148a7911de440c71c91dd1e2e024c8b84cc1a36e355c67f8d731a8631e46c28c6b11fa31bc59e892519b62e441ef913713c63b346608fa90ff2159c84d8d530126181478c8ebf1af6386a660d1b71aae33fc6b98d4318f2361463588fd124a336c5c883df226e278c5908b1b1d9a3ea431291571c8a024c43d8c511e32344c70d8cc119c531e632f8aa713a631e28b6ccdf220242b46078df9001a32f45588dfd0512079c75e4b6196422c6c5f58c251d1d42161598e4ca2032bb48db8c551aae33fc6a189991ae631a489b910114ee44147d48fd31d9a044c64c8c6b210a36126b8d1b71aae33fc6a1870b15aa3ebc7668c9916f228a44778e3a98f32f6477c502f97b240ba907ccdf14dd48566ab8cff1ae647bc90a50798c8612b47578e891906131a592cb1f16362c946a0515194ee45428dbca4b236d48266f88b5ca08b07e48228faea4073ebc6898cdf215f3b446dfcdbf1aa1479e17a81851aae336c3028c9b1bb22284771510798de2cf488351b7a36e35e48f391b71af242bc9018d57215e35442dc81f91da246dc56f8d7919b62e441ef8cf119fe350c14d80e1239248248bc9079189e483c8568c7918a20ad407c8dfd18de344c14484f1174635c47e3891b001a34146d98cbd141a1a5c75e5079a36e2b7c6bc8d57239245e490490af1aa216e40fc8ed11bb633fc6a180e10446336c5c883df20f2355c6bc8d510b7207e47688ddb15be336c5c883df19fe350c4cc82231ae629dc5e791511c1e3f3c8088b5d18d630ec5c682891812046c5b081ff1f4a28c407c8d13174620548145079a15a47f415a80f91bfa344c14484f117463f1c0068d5b197a131c75e8e8918ae07fc83c8fa5074e20548b652039a32355c5af8aa31aa216e40fc8ed115da336c5c883df19e233fc6a1884f1ae6458c53d8d05240644ec8568bfd07a212e46898b5d241a361463585e7210d2ff66ab8b5f15be305c66d8b9107be33fc59691fd056a46e46fe8c6f0d6e13c45ae8fc7181e00344fc8d5b1b663aa467984c71d5e2ff474451e795be2bb46ab8cdb17220f7c6788b1f1636479c5af921d1aa247cc2dc913b03f242b490c8fa0a43b355c8f38b5f15be2bb467f8d431332088c6b98b7518e6329c66a8ad5163e2c6c66f8faf1a1247fc90e87891bee09d432d8c9119063d3c74991f71e8e1c1c7578bf717522fcc5f38d591d0a3ae405284810a9a3c5c62784851fc62d4c6d28e07179232da90ecd5719fe35cc6a1899923ce2d7c5768ad516ea31cc66f8d0923fe3ebc56f8cdb17220f7c6788dbd16622cb47d08db503f2365490e90fb189e36d46ed8cdb172233fc6a1822316ea0bec4008f171f4a21046eb50fb981637e40068db31a5e3e0c5068eaf0d0e153487d521d9aae2d7c56f8c1719b62e441ef8cff1a862cb48fe8c51056a03e46fe8c6f1a2613c45508be11f8e3be400689f91ab61adc6d98ea919e6131c5ae8eaf1d12303c5fe4b95972a283290dcb151d7d48663c48df7242f47dc13a50fb9b8a3efa8f3cadf15da355c66d8b9107be33c467f8d4304462dd46398dbd15aa47247d08db503f216e46a88cdf1f5e342451f8a4123ce2bb456a8b7518e6337c6848faf1aae33fc6a189991bf643ec78b51e7a3ce365478b9217189e45748b98b5d04322f4c5d08e66a42f2b7c6ab8cff1a86088c66d8b9107be47f407c8d1322ba2e8c5ae8bd3058a399a8f8cadf1d262ea45f58be71a263c5c16291f0a42b2a8c6ab8cff1a86213c53d9086a4271cec8f5521192a60fe477f520d97ba2a8c21f902f8d6e3be25fec34716a63e145fe8df4a277355c67f8d43133235cc89b8b75227647fc817520f989e3b446ab8cdb17220f7c6788cff1a860a6c4cc8d7314ee467c5e791511c1e2d7463586f3097236146898d0515722e8c8afc91b1ae128c66458e8517fe08746798df4a41335e48db8d57215e35442dc81f91da22b7c5768cdb17220f7c6788cff1a86038489b8b7522f2354c9048d571aa216e40fc8ed119b62e441ef8adf1af245e46a98ddb19e233fc6a180e123c634140f78a31189e))))) (q (q (q (ReplayFast.packedGroup 6 0x350c4928b1f1636303c6fc800d1ab63ddc8a58a7b1aae33fc6b991af189e44146c28aa123d5452e7238c51040629d48f5514796ba42848cecadf16ea2b5462780930c5e21ec73f8d131da234840fc85b91b32354418f920ea2d7354c69051039ae2355c8858b5f22e2477453d91b719fe35cc8d78cdb17220f7c6788d4316ea2b547d081f90b72354466f8faf2206355c66d8b9107be33c46b88fa103f216e46a88cdf16f236d48858b5f22e2477453d91b719fe35cc8d78d43109e24946078df9001a1b544fc8e1319022e4c8b58e69233a314c3128d5318d602948a3510396ba4284673c09319ce3c5c19b8c871c35451e41e8df2a3bb2b7c8ee91b71aae336c5c883df19e233fc5ba8ad5220242b40fc8cdf1da23e847d78b79228e313c8818b5d012618bc78b8d05063e36628a3ca7b1aae46dc67f8d73235e350c427892519b62e441ef8b1d163e2c6c7238e69233a31446298d53014a451c6a051039da22b7c6788c4f22d233046895105800e355c67f8d43109e35cc66d8c6b1dc60f5c6108cb318ae39aa8eeca7b236e355c67f8d43109e35cc8ee8113032231ac6e18d84a2e3355c8858b5f14f646dc67f8d73235e350c8b891052206452c6b88d5722162d7c8b89105220646dc67f8d73235e350c4928b1f1636303c6fc800d0daa27e47bb8d0f2452355c67f8d430e162b548738ed103f216e46a88cdf1f5e3b348b78c98a453391c6288d40a2972d7485091b71aae33fc6a1870b19b62e441ef8ad5189e21ec73f8d131da207e42dc8d5119be3ebc5bc8ecd222a32628e5cb93209539fe5718b21163624ec8fb849b19c5439e5718c4f22d246dc6ab8cff1a86249466d8b9107be376c68980e511ee04148738e451f4a2f9c62990031cfe0ffc4468dfca207355c67f8d430e162b548568cdf1f5e3b348b78c98a21735c48858d5719b62e441ef8cf1170e3e840fc910115aa16e46a88cdf1f5e36d48db8cff1a8624946b98adf16f2440c6ab8cdb17220f7c6788d7122162e1c7d081f90b72354466f8b7915be44046da8ddb236e33fc6a189251ae6303c7028df9172634d436a837722d6472c6289223200631bc5f5914aa2072d748818b75189e024c3178f171f460c7c6cc5103a20631448fb81851b9639a415991a11aa5489e59e8c6e99cf36d467880930c5e21ec78b8fa31a26303418f8d74a44b2dd44a0854f1be23c5a6e5c9d311fa372a8a5c7cf1a252e1e59f8b87190a1d44161914aa21735c48858d5719fe2c7c58d9171167e2b8c9128d71221645c45718b3f163e2c6c6078df9001a3ddc452522596ba489462891f704ea080a912caed236e355c67f8d43124a1c2c66d8b9107be35cc5ba8c7315aa440c62787ff0c5e21ec722922516422c7c7688d131276339a912c1f90b72354466f8faf1a123b345328e331931440e6968e4718d6274c6c251719ae2355c66d8b9107be33c467f8d430e162b547d081f90b72354466f8faf1d9a45bc64c510b9aae33fc6a1870b16ea31cc56a8aed220a42b466f8faf1a123b3464c8a792229441657691b71aae33fc6a1899919b644dc882911b1f523b348858c98a20346dc6ab8cff1a8626646de85b91b2a3544882911b2403337c5bc5223967a4886610900a9ae3355c8db921f16be35c466d8b9107be33fc6b98d4315be488491187f90836159c9008adf181e37e40068db3197a3abc8bc82c31aa63af41d38d20a4032d7463c8d8518d648048bc8d52a44748846b88adf1aae46dc90f8b5f19fe350c9118d57236e487c5af8d7124422b7c8ae522396ba31e46378b3d2202488a900d1b711fa2b7c5768d5719fe350c4928b7518e62b547688d2103f216e46a88cdf1f5e342484d8c4f01264802880cc51220247dc7fe86d516fb2fe46fc5223a36e355c67f8d731a8631e46c28c6b11fa2bb44928cdb17220f7c89b8b751a5a3914049887b0c4a2de47d48cdf1e2e35445f38e1b0b721b540fc8c811da2488c6894da39baa368c5fe510198a2197c8018c6f17fe2cf480551cb9a5a398c6358c5308da0a2427891cb196945ae56a8d5119be3ebc1ef8b75189e2d8468981051e2e1fd48254df19be2344a8b6cc51096e455e8018beb1a2548869108dbd1b2a07e47688d7115be355c8db921f16be336c5c883df22ae159c8b6515795da2b545ba8c731aae36f491090ad19be34247d78d9503f235c456f91b719b62e441ef8cf119fe350c4928d7322ae48846de8d9503f23b446b88adf1aae46dc90f8b5f19b62e441ef8cff22d6314432f84b718de344c59e8c2117d644028b5caed15aa2dd46398d571b7a48848568cdf1a123ebc6ca81f91da235c456f91b719b62e441ef8cf119fe350c4928d7322d62df46ab91b7243e2d7c14492211b7a36540fc8ed115da2b545ba8c73215a337c6848faf1ae22b7c66d8b9107be33c467f8d43124a45e46a982b31cc633046898b61112a32f40f38ebc96fb37f46358d2d16fa2dd44a0854f1e2e344c5f38b61011245c25becd050d0e2df28abcb5d18f2361463588fd22ad45a65f5893b22e22d828b6d1791aa5455e8ab8c4f012618bc78b8d05063e2df2880ccfd1fe145c6749849aa2d73b446ed91b71aae336c5c883df19e233fc6a1892516ea313c8b58e631a0a11b48bd8fa500ae3c5a660cadf16ea2b542a781051a0a48069008f16a44346dc6ab8cff1ae6) (ReplayFast.packedGroup 6 0x42528fdd1fb189e0f4427390e522a62e228fdcadf15e646dc8ef8c8b21ca2ea41629028a47b101c52f522d95be2bcc8db8b1d163648b48ef90e5247a2e741d38e77089203546418ce923f548f63cb8a5ea473314415a8c6724772a9c8304b9797ce2b7c6178b96a37746dc5798adf22f2418c53b8aed226e2dd44cc877323761dcc22b91b715e62b7c8bc90630cda0f7c67891e3247644f28ddcd3719be462487e8fa90b723c5c0fc8bcf1da23f3c6ed819111f62b245428a891c5134de5ba8c7315aa3ebc6848dfb1e2d48ee2dc81f91da234148a0cddb15922a145228a471512414c70b8525043144f64cc8d51232b2b7c53b8aed16ea31cc6538cd515aa337c68488871f9e41165e39045196d410e86f8cd922d2342c67f8d3f236e462c579918f193228a482188ef04aa046463290630c0a46548db918b193228a453b8aed226e2dd43858999227a26643858a2914ee46dc33683df19e236f48a08b79247633846828cef207a2f447e788fb1d3948ee66f8af3236e2b246ed8ed103f216e46a8513da27a337c8c48fa91e2e2f3c7e788fb1d39465627e9017198a2e7466f919515da2b545ba8c7319be34244438a7719de364c5e88fcf061237248e35195a32a313c8755043a36e462c64c8a2921be33648b48d0b19fe34fc8c79043247629dc5768af3236e437c66c8b7518e6329c66a8ad51a6e13f480b8cc51592337c6ed8d091da2221c71d81f90e0216e47ae8fcf17862f445e391bb1b2548ee6329239247533be58e8b1b05f60e9c6778ebca36726948d9523ba02e331466f9108a47329dc3858e429a6f29dc5ea91b7163a2c7c38589991c7230b447d87b70f823f3c8318bb70c0a3bcc75a8a75233145a68db9237231d3a8e6198ae315e646dc6368ac91a860a6c5dd8bb917a23a8c5ae90e51a6e45a291bcaf3236e31b45648ddb1da207e42dc8aed15aa2dd4639911f19be34247d78d431332462c6538cd51bf629dc4438f171f9e2f1c65b82592282326491acadf1b5148ce62a8af3236e463c88e8a66a46343948b48b5ca45f35cc1a58555208d2d363c48adf15e646dc5ba922b1e2e2f3c916916919163a148728bf717fe2ea445e8a311cce36345a6888d102a2e22916cc4f14bd48ae5f382fb191547e65768ad516ea31cc63691b7223e337c6848faf1a8626646fd8a77110e3c5c7e78be717a247e464550a195e646dc6368ac91bb63b440fc85b915da2b545ba8c73223e337c6848faf1a8626646538cd51bf629dc4438f171f9e2f0c5e88bc716ba32dc17d82590fea412c6988daca33b1e245718c8aa2032fdc8014ce784a2370283dcd5719fe350c4278d7320f62a846c28d4b18d541ee53d8d5719fe350c42790869ae3313c571862f0a9e35c45ae4da3801a3ddc5708da2a08b09646d45171923642026b8d1691a2546de8db8d5719fe350c66d8b9107be35cc6b89171208a41ec5ae8dcb19ce2e1c8738b5f14f619146a98ed103f244048ce90a099cf355c67f8d73236e41ec5ae8dcb1ae2411466d8b9107be33c46a18fa103f24404673922b1aae336c5c883df19e235c47d081f9236e41148808db522e22b7c8bc8d53092645fc7d1522b96be29ec8504ccd9d6a33346fc507b9ae241148b891b71aae336c5c883df20f62b845c38b5f0c8a13e48738d531da234840fc9101181e37e40068db30d0e283283dcd71208a45c48db8d5719b62e441ef8cf11f4236d40fc9101181e37e40068db3197a384c83d8db519e246846a984931f460e9c903507b96be19146a980a515be3aba873cae11aae336c58e8b1f014a32147578b450dba320c7719151991220f475a52079c323af458a9206a08b45c46b891b71aae33fc822915116ba48a666d8b9107be33c467f8ad5163e2c6c9148ae322962d7c3568c991d9a3ebc66f8d510b7207e48738d4314ea2d146fe8c6f09e22f647e3907b001a31447bb9128a1cf229413a8d5b23ee3f1c1ff91cea45333fc6b98dcb19b62e441ef8cf115aa2c7458f8fa11b6a07e42dc8d5119be3ebc7668c990d5a256c5af8d530c0a451c75f82f5040a356c6448fc709023ad28a5cb1f16362cfc45282750ea2356c6748fc70f2a3afa8a3cd4314ea2c5459e8dfd18de13c45ec8fc71df21b5462887cf22ad45466b8904522e246dc6ab8c0f1bf200347bb8cbd2406336c5c883df19e22b547d08db503f216e46a88cdf1f5e3b3464c880f0d5a256c7d18b5f1aa60e9c8a8518799e2461c7685203963e2c6c6a08c5119b62e441ef8cff1a862b545718cfd07fe24ec4528b5f18de29d4356907b19322f849018ecca20736fc66f51518c0a3af2822d1711ae246dc6ab8cdb17220f7c6788cff1a8626646b98dbd15aa2c7c58d904516ba45446ca90ad03f2337c7688fa11f5e3b3464c86ad12b62d7c6a98b3f0c0a3afc2c28c9115c62292822d1711ae246dc6ab8cdb17220f7c6788cff1a8626646b9913715aa2bb488081f91f4233f45af86ad19323b347d78fa919be47fc8564cfd95c62c7c58d8b3f114a1d446748ebf051237f461083ff19f9339e6788b7515aa3e848228ce6a3bb29ec6ab8cff1a86213c6b98cdb18d63b8c1eb8c211c9629d47fe510b9b663aaa8b8cd7122e2355c8858b5f14f646dc67f8d73235e350c66d8b9107be47748819147220635c46ab910b16be45c48ee8adf14f646dc67f8d73235e)) (q (ReplayFast.packedGroup 6 0x1e6c55190df19b228a48dd9017198a337c88451bb94fe1c2c4cc884f1c723f4c2f28e4a9b3346dc5ba8ad521f9383e27e8a7f1faa383c0f28d14a1fb319487c918d179e483a5a6c999044647645718a7f21be336469f8aed236e44dc5ba8b4d19be46247d490fd1e2e16e45e781f91faa383c76881e50212376c5a48d4f1b322a0c543829b08ae088c57991b70cda378c630919123be410c8724d99a47e12e43438d98a0871e5c48d8e1ea323313c4008dd70da63e925a6ca7f15da2dd46398ad520323ebc6848f17169a2f3c7ea8e0f03ca04246a750a18d0e366289ec78915c62c7c58d90031fda1c1c7bb913f9d72325489f4aafa05a07e42dc8259196d49065f380e115c62bcc8db8b1f16361e248018fed19161c1c7bb8c4f0fa208241978eb9192a48fc8728dfd123622848318e51210208bc4648c6117112fce0f288191ac948de0c38a291c85297e3e88e7aa3b3437c66c8d3f236e462c5768af3194e33545ba8ad5163a2c7c8ec8c9915be297c2ef888b0e7648dc831923f19fe02946328eaf0dba27f46418f411aee32242638eb51d661e5441e8879078e37f415a90031d0a2fdc5d48bf317d62f9c62784b921ca2b9c5bf8e0b15922e246ed8ed103f216e487e9189196e337c5e381c91f5e34dc9168f1694bf29fc5518aed21be33645ba8c7315aa297c3cd924094bf46dc8c591d919322a8c86f8cd91a7e2bb45ba8c7315aa297c8db918b23b2326456f8a7f1546437c66c8d3f15da2bcc89b8b7513321dcc4278aaf08ae26648db918b23b2326456f8af30cda0f7c6788be7227a46dc8c591d919322bb45ba8c7315aa31b46b9911f2142337c63291ff1a1144f667f8c650fea44f450685b913fa07e48018ed101f2376c8728ac920a6246c91f87d11b312abe69b8cdf23123ea478b8bcf233e3f3c707901103ca04240c888fb171a2d2481e8cc918122a145448c571c52418c0528aae94bf13f46a19017198a33fc66f8c651f5e342452f8c6515be29fc55191b717ce464418484c51f32410c3e882fb247e364c08491ba94bf34dc78b84c50fae3e3452f8bcf15e646dc5648ddb1da207e42dc8adf194e335462791df208643945fb8ba915fa0b1440a8d93171228c416c8eb10a4232da916c7d71f1a3992920d241202e331466f8d0922360c247cc89bd1c95490653f8999109e3f4c0c88e4aa37725a4724504395e646dc8ef8c8b21ca314415a8c6717c207947944aafa1a231ec757519194fe2bb48db8b7518e6329c66a8ad5232234246ed888722363b447e781e5021220640fc8bc3178e353c2dc8cb705f609643fa8d31a09634c45b551d994fe2a8c57690df19b22dd46398ad51452061c8ec9017198a337c6848e3b0e023d7488d81e510322aba8eccbd50e16266471c88fb0f6e47628b4d0df19b22bcc8db916919fe342c8218ae323763194920922d0ace45e4831522da1be33648b48d0b208646ec67f8c65248234fc8db918f245a2b8c5768af3236e437c66c8b7518e62b545f3916518a20ffc49d90e5198213f480b8cc5221a319c66f8aa717c22f5c684863f1c8a0acc912522da45a405c662910d19be4474533522d95e646dc91690e518ca3754576918f226e2dd4111915319be46247d48f17179e2e8c0828e66a45b2fac49d9164a2a724945718aed15e646dc5ba8c7315aa342488e91531cc5375657991b718a212dc8b28beb21c944765ba8ad51f5e3c5c57991b7223a041449d90e499832bcc8db8be722ca24ec8728aed0cda0f7c6789137124a33044928af3236e2f9c8b2893b21ca0ffc6fe8c51167e2b8c8bc828920c63afc15982f51cc6320c2a78e09063e48fa660cb791f52337c6a885b903f23b446ed8ac920a2313c660516595c645946ea5241a36e462c8c78c9911de28a486f8cd9248229f43858e42a483405c6628cdf221146ee86f8cd922d2342c8e49043a1be33648b48d0b19fe34fc5768af3236e463c5ba8c7315aa410c56f91bb22f2418c2b381ef18ca48fc8f1924109fa405c6628cdf1f5e342469b8f170fae2f3c7c6922d1b2648e48fd51bba0862b7c86f8cd922d2342c67f8d3f15da2bcc8db918f16ea31cc56a91bb24662b7c86f8cd91a7e2bb457991b716ea31cc56a8be7212a13f480b8cc5221a337c684911b1eba18fc8bc906305663914628865f096e3a4c63390e509364372919d23315da46dc89b8b751332249469b8cdf23123ea478b919f069615545a4905112823f5a919d017198a443466f92331a1234dc6288f5d0c7e454c72251bb95da2bcc8db90df19b22dd46398ad518ca46ec27e9017198a337c7d78d09247a2bcc8db90df19b246ec80b8ac91bb63b440fc85b9198a13f456f917920c62f9c8f19195173a0c247cb924305f62e5a921d2391916313c104832f21ca2e2448d822f1ca148f669b8f170fae2f3c7c6922d1b2648e491e91fb1739490653b8aed236e44dc5ba89991a6e337c8c48fa91e2e2f3c8088b8d0ab21a1c6028d1ea47f19b41ef8cf11b7a34146708b9ca2a70acc912d17920c5425656f8aed15e646dc33683df19e244dc492917920c642542dc81f91da2376c56487f5150a290c5419051141a39147d48c4f13fa121c6cc8c81207a48946825095a12a354466f509593322f9c53b8aed16ea31cc6538cd515aa342444380bb05663f3c7778bc3178e30c465b82590fea) (q (ReplayFast.packedGroup 6 0x326408c8af320c646dc53c91331452473c6168e9ca3f3405c8968cdf23f23ebc684806115e63e348605029a05236646855029a36e44cc86f8cd916ea31cc56a8a29030e342c636911f19be471c6844d998e16350a778d169181e46dc5798ac91bb63b440fc85b9194e33546d58e6b184237f408d888d196e2e243d381c9010a3bc27eec23f0b862ae41558fdca36732648db9133145238ec0308f8d15e62b5466f8faf22d22dd48d991b7226628a471d80611f1e3e344e38f1f1b921a840958af322d22dd47088d99227a3c5c5f38e1b2052003436a9063197a486c80151b3a47e43068609169181a46ca860d1db1e2e313c27390c0a437181490d513da36e2c8458d90e321ca338c6278243218343046eb4d99a2d2126c6ad8c0b1bf1438e5208a3f12362e8c3cb8f2722e60862814caf3236e2f9c8148c4f04120cbc87290e3171140a68b48c0d1c3627e45c98e871862356c26386d519023cdc5208a3f236e2c8458d902919c63a2c8728c53174e3bc410c80b1158d40a68b48e1b13f22e4c6068e871862356c26386d51902290451f91b716422c6c6718e8b21ca314c48d8ef11e4e064481482189c232bcc8998c51056a03e463390e5154e3842563c8c91e7540a64648e4ca3f346dc8998a2916ea31cc56a8cdf238e34228ffc4570e1646dc89990df19b2462c64c8a2914f238e471d8c2d0f822de466f8af3205a418c8e78d0b15462c945648ddb1da207e42dc8d50964b2a0c544823e9de72edc5da8ef2a39f45a458e8b1f0c0a3ad40c288ed1ab633a47e38c9b239d48065f08f28a24b350c8928c6e9ad71fd46d7513395e644ca8b3ccd517862f445e38d9322ce32da77ecaa71df937962438e1903ce353a51cd1790c0a46848cccb1523312dee3fa8b7b147237947e14cc5979e3f3a8a0c66d07be33c48a08ed094bf2c7458d8a5ea05b31b488f4ce599ca126a889ca45229d3f8e2428fe2a46f1fd46cd5045982246ca6f2c8790a9a3afc6f28eac9473330c64982f5002628e475f5169a36e463c8b4904515e644cc571918b163a2c7c91b91130d5a191464c8cfd20c5444e822879b236e2bcc8998ae314ee2bb486f8cd916ea31cc56a8b1d163e444c8169017198a337c6848a41223605241848f351e6e3e646b5920120c602946428eaf14ea1b747258c8918b23ad291bd0df19b234fc8db918f22d24114579913315c62bb45ba8c7315aa2c7c58d9237208a46dc579913315c62bb489b8b75163e2c6c1118999164a2b8c57691b716ea31cc56a8c6d1ae6447c66f8d0923fe47e46324b2599fe31943c48df704ea3a4c5d48be71a6e337c8c48fa91e2e2c946279028a46f350c80b8cc51a2a33fc66f8c651f5e34243c48df7223609d464887d71d261c1c7c68ba917ce3c5c5e791b722662c9475c8c4f090a43047324cfd814a32147578b450dba45446fe520185661be405d8e28a18321045c44d1589fa079440c8d14a3772bcc8998b1f163637da822d1b715e644cc571918b21be336482291bb2182350c4cc91b718da48bc90050c1a182342a8ddd1b715e644cc5718a7715da2dd46398ad52376350c6368999223e337c68488871f9e2f445ae8cfd16be47e463250c1a36e44cc58f8b1b170e2cfc64c88a512b61d448318ce9213947e63c491f8a08b411486f8cd91a7e46dc579913323162bb45ba8c7315aa430482291b715e644cc86f8cd9133248dc5c38d0b209231b4900523793321c2c82290df19b234fc8db8a7723162bb464c92371a162b1c7e988fb1c6543066a19017198a44346858cdf170e342464c911b061237248b7502d95da2b545ba8c7321be33645799113202e331466f8d0922360c246e491b7231645bc64c5113a36e2664492911b16f2444c66f5201a236447c9004ac7a36e2bcc899834b0aaa121c67e8d4ea08b46dc579913314ee2bb45ba8c73194e2b548dd8d4318da48dc4cc8ac9223e376c66f8ed11a1234dc0fc88870b723f3c56f904519a946ee86f8cd919fe342c8e48c64a46f1c2c8db918b193229dc5ba8c7315aa31b488f8cdf222a3422899c66d07be33c46de8fa11b6a338489951d993323f547e98bbb17a2044c77c8d4ea2d346dc8c58aed231e437c66c8d3f22d22a8c53f91d9246e1e6c2ef91bb19322b1c81683091f32392c5488e48a46f46dc8c7916923b22a8c86f8cd91a7e2bcc5ba8ad5246e4304445873b03b627cc8318d9917ce44f463290f91d4633fa6cccd99169a44f427e9017198a2ffc5f58cdf1b1a43947d78c671e2e2f840f28f29179e131470750c1a3b229fc55190df19b234fc5ba8ad5218246dc5ba8ad521fa47648db8ca719aa490463290f922722f1c6ed8ed1155d43f65a690fca183405c6628cdf1f5e43046a18cff18ca1e2427e8ae314fe2a8c57991b7163e2c6c5f3922b1fda322c6c98f7704122f440848c9521ca3f54830843f18cd430678b8bcf1c1e05241848bf31f32392c5488e48a46f46dc8c7916914fe462c57690df19b22dd46398ad5193248dc38586a10e02405c6628f5d19be34245f9911aa05b2bcc8db90df19b2405c5648ddb1da207e42dc8ad516ea331466f8faf194e33547078bc7179e32dc78b825920592b1e2ef879b14fe2a8c86f8cd91a7e46dc4cc8925109e3f547e98e4b17762b1c860910919be44445a451098f3626645ba8c7315aa446c68451bb8bbe) (ReplayFast.packedGroup 6 0x13c441e91251d6a37644e986550a9a1f1c5a98b5d171236dc8b48c0f15aa2dd46398cdf1dde342287cd169181636426ccd0df19b2350c8148d0aa2df2bb45bc91b7231632648b791b7231632645bc90df19b234fc5ba8c7315aa366487c8d99236e462c64c8a5d16f143e66a19017225a337c68490f91a162a0455191310d421c047b08d8d1c922a44725516fa36e44cc86f8cd91a7e45a45ba8ad5163e2c6c5798ae322de2dd46398ad50e1645f43858a79222945f66848a791c8646dc66f91131442289c10c85771c6545be27e8d43202e44b466f8faf22de1a8438090291a1636348be8af318a20ffc49d8c6721ca2a848e7517d9a8209d47498beb17ce43948be81051e2d40a68db913315c644f28a2c7011ec226f4725516f99be45ba811d01b204536362828d8ca39f2f845eb4d8d87423592898ca81222943e68b48c0b2231398e2ac8e1894bb1c2c51491b721be336452e8cdf205a398c87c91189cc7342c5408e4294bb2b8c57989250e1646dc8c5916916ea31cc56a8faf1a12302c6fc800d0daa29748018c5112764394731870b123638cc84091309cc748fc6c78c4f1cc6299471950f9981645a288ccb3f22d22b8c6fc8d7d001a37f47bb83ff2231297657991b716ea2fac5f390e51e2e041452e4d99a36e462c64c8a7914522de486f8cd91a7e2dd46398ad51b321c2c3508701138e3d9427e8d43202e44b479a8f611e3e028c66f8d09148243e464c91b71b1a003465e86d5025628a45bc91cf15e6437c66c8d3f236e45146338d650c4a40a46c9922318a202248cb8d2ca39f48fc2ac8e191d7a2cf41448dfc9b1b47448b450f99a162a8c7518d651b86345c7784d9994f2390a68bc6f91a213a8e28283d71c95465e2a790e4a28b290451f8f371e6a197c5538ef1080a344429282b3043223244578e4ca05318bc47e8e689de3197c553823ea2272bcc8894b7995da2de477891b7163e2c6c8c58c99205245146328cdb19fe463466f8ae3232e45146328cff1a863a8c814519796be061c1a0923f169a350413a8e9317ce465c6278d16969b31441ff893b18de43948e3caa12249451681491b7231632645bc90df19b245148149219238e46dc8c58c9916f2437c66c8187169a342c8168cde969b1c2c5ba8c7315aa2d3468451459a8645126c7cb1d1636340c73b82ef1b1d471e7519029a36e462c64c8b7916ea31cc56a9133145240a46328cff231a337c6848d99238d2de657691b716ea31cc56a918b193229e45bc90f91b1a2b8c3c491ce96f3319467f918d1a86337c38591151a1143e66c691b7231632647788b7518e62b5487c91b72316326486f8cd91a7e2dd46398ad516f2350c8968cdf1a12438c8fc8d0b0e022a045518f611c922a4472550f998ca463466f8faf1a1228a467f8d430e16336c87c8b5f1502390a6c6d1b7231632645ba8c7315aa44cc5148d8d236e462c64c9133145229e477890df19b234fc5ba8c7315aa47fc27e8d43202e44b466f8d09236638ec685870115463d844de8e4a9b1b319467f918d1a86337c3858e3b1a113bc65768ef0a43b226c10c4ef1a1be33648db918b19323bc490e8d8d1de2487475191b72316326486f8cd916ea31cc56a8e0f236e462c64c8ef1243a3a8c860923f15e61c2c8b48b1d163e290c5648ddb1da207e42dc8b4d2432319467f8b5f014e418c90b83ff1bfa31bc278883d0d6e3f1c5ae800d13f2303c7098f6f1bfe376475a8c530f8e2d4c2a68b891dde471a90bd16915c62c7c58d92171a81383e6848cdf231a40b46328d0b030e48626c6cd4319fe31948a2d21921c64512777c12b148228fc8b48ca719aa289c10c838d1dde1e9c65b8e9b15ce269480d5219a2d22b8c58f8b1b24312d368db918b193228a48e350c195c645a458f8b1b04aa0d045af921918c93a8e8db8b7518e62b5475191b72316430464c4ea39a12337c8c690e318c94306571913d14521c2c8e3513da29645a290ecef1236e462c64c8b7518e62b5490e91b72316326486f8cd91a7e2dd46398ad521c62de427e8d43202e44b46858cdf1a122b8c3c491f9138e01847c691cf227a430491f521d98ca336c67f918d1a86337c3858faf1a1243e45af8a81222943c635b8c6ea1f345a46058ae3236e2c7c58d8b3f1bf200347bb8cbd114a386487c91690e1646dc5ba90f11e2e38cc70d8c2d094600348318f771c26487287cc559247d43063c48ae3149645a458f8b1b23ee47f413a84b90f96364c5a286b718cd44f6514878915c62b5466f8faf15e645a45ba91f7093644f478b8be721f743ec70d4b798e16437c66c90e3236e462c64c8ae30f1247e45bc8cdf205a342c54091cf1452390a8e7d169236e485c8dd51f9a36e462c64c918919be45ba871d16921ef2b8c3c491f704ea43da778d1b7231632645ba8c7315aa44cc5148ef12052319467f918d1a86337c38591c71a113bc68db918b193229e48998a2922d2437c66c8d3f16ea31cc56a91ff09fa350c80b912d19fe337c6328faf1a122bcc5258a411c7604ac3508701138e01846e48f351ec23c7c7928f8d2366342c5518fdd1a221be46648c5706a2364c6078df913f233cc77882fb09721bcc78b923f21c64392814d1b723163264899818721be336469f9029236e462c64c913304aa48fc8b490df19b22dd46398ad523f21c2c8db91332316)))) (q (q (ReplayFast.packedGroup 6 0x2b5466f8faf15c245a46538cd516ea2ff478b89412242375c65b8cb91862210460590e304b22e2400689f91eee37fc8b291191d352ff65798ae1236e2f9c5fe800d0daa36cc8018eaf18a224ec05290e5235a153c249913aa43346dc5bc8a5d22662b845ba8c7315aa48646328c6919fe44e48c68ddb19be3b4468481f90b7245045208a3f15aa337c7d78d4304462bcc5bc91b722662b848b48ca719aa2dd45878f171816438c918800d13f244846eb8f771bfe32dc65c8c311082459412c8e9b22322e228a0d23f21c600346d98687141946a653d91b722662b8458f8b1b1b663ddc7098eaf114a450c8d45119815237f2587d1b722662b845fe800d1b6634bc6cc51a9814a29d48d68e718f5e332289ed1b7227a44ca52eca5d21be33648db8e710bbe106c91f91a9236e297473885df16f22b7c86f8cd916ea31cc56a8b0f1a1631b488f8cdf1f5e342488c800d1b66450450651a99a8646a46854b0fa36e29747388567235a2de456f91789ce32de456f8a5d22d2437c66c91b7163e2c6c7388b7915be29748db90df19b22c3c66f918d205a319487c8eef22fe45a2777cd0b111646b4777800d1b6602947574b0f96f22b7c52e91b716ea31cc56a8faf1a122c3c8db8b7921be33645ba81ef0e7646b48048b7915be45e2804cd0b20123c5c5b0849b1ab64742587d23f161e00346d9868714192c3e8b48c0b1bf139c66a18cff18ca43e47388b0f1a16222c76091ad1bf22fec0068d5b0f123ddc263913ea29f2bcc523914ea1f346dc86f8cd9247e07bc39d91ad1a16402487c4e719c360c7c64b5009a2d22b7c70d800d1b6641fa52ecb7921be336469f8b7518e62b5452e912d19be342456f90091ce2438c0068db30d0e2832738cb7515aa437c66c8d3f225a337c7d78e711e2e290451f8d43202e46dc91f89411ece2dd456a90df19b234fc8968cdf1f5e39c478b91b7247e250451f8a4116f22b7c27e916923f200346d98cbd1d5e0b0c8ae8ebd1d7e364c62b8a75167a465c63380590cbe2f644e98bd6a3f345a46058df8a1c745a46058df8a3532de48bf91689ce32de456f8e71001a36cc3fa8a0c9ecf342c4d09197100a0f647c78d8d1ece1e8c8d451979ca6395c2928d2d8fd608628e7cdf922d145f66068adf0902094482f8eaa9ce3386c8b44bf192a63cfa804ca5d1a8633fc632900922d22de456f8e1b001a36cc3fa8a0ca0132c3c8b48b7916322cb48b78df9001a1b541bb8d5b1e8e131c5f68d1920112fee56f91691bf200346d98eaf1ab6131c1bb8f4713f23dcc6ff8f6f0daa2c645988b2d201212042a682c317f62fc480182b51bfa363c25c84e700662b9c65a8e0b1fd13b066059168a0132b7c6d98eaf068e02947c29007168e44c615a8fe2a2df302c8b44b0fa2d2350c67f8c6516f245fc87cd0f9001a32f48b48adf1b663abc1618ebf167a37f458784810a9a356c26389f91ee20ddc36a8b1915a62cb48ae8c0b22de44c457e80f9006640247608cb5180202a4738516f9bfa37fc7b7916916322b4c5968e8523be3a2457e900903fe2d4c6008ae722dd44c675c900322f707fc5f58ec0a2df3a6c73851a7a34e2a8c4278a7b137a392a52eca5d16f246dc86f8cd922de40b46858adf109e46dc53d8eef001a36cc7098a0d2286369c343923ea2df45bc5ba8c7315aa337c6848b7915be474456a8cdf1f5e2de40068db31a5e28348db8b751b3245ea8b2cb1f16360ffc5a287ca97fb386c8b44ce79806339a8a0d1b722822dd288cd169181637e28a0c7f522f71a1c8bd51d1a3a245a28bdcf1722f648fa52ed16922de2de452e91411b4644647e38bf709e22ff28a0d1b715be45e48d68af3228207e42dc8d5097fb2ff48b251219bae2f241ba91211ccd29768b491b716ea31cc56a8cdf1f5e34248bf923f22f63c5c6068b7aa2f725048bd4eefa2d2302c6fc4fe39d0a3f8c75c5143963a2c7c62c86f9235a029475a516fa36e437c66c916f19be46348168c65228646dc8b78cdf231a31945bc8adf15e647248bc9063228207e42dc8d50a287342c55191b716f22b7c579884f22d229ec8a1800d1b6634bc75780a50a9a418c37c8cc918ae302c7df5143a2d22b7c7e38df909e212045fb8dfd1d5e0ad480189fca2831dcc22b9169236e45048bf923ea1f345a456f8fc71bf213c42408bf91bfa3abc59e82b51b663fea8b7cb7518e62b547d7916f1a112c8e3c491fca463313c5bc8adf15e646dc2038797246145be8b791b716f22b7c579884f22d2437c66c8b23001a1b546d98d2f21f232048db8b7915be2dd48a18b7915be36628a1cf1716c248fc3438a0ca1f3342c5518a7b1d5e02942a690630df2332462b8c0b1f7d2c8e8e89168a2df45a48db8b7915be2bcc5ba916f001a1b546d98d2f22fe48fc5918b7915be32045ba8b611b323c5a591ccff18ca2c8c56f8d9896473c5c8bd8c4f0f2e477c872502981761c740a18e4c96c32bcc8db917b189e101c3cb8b5d16c243926ccc7f51b5a1534755516fa3a245a25bccaed236e2de48b7918b19321ab44778d990e1645a45bc916f236e462c64c88ef14f2256c8d6880f247e44cc3568c5521be33645ba8c7315aa2c7458f8b1b15e62b8c8148d0b18da447c5918ac919be07e46ed8d090b7243e400689f91eee384c7b78dff2286229462883ff127629d46fe8c6f21ca) (ReplayFast.packedGroup 6 0x342465681191aa6411469051079aae336c5c883df19e2441c6a885b903f24114682510799e22de45ba8c731b7a2b5466f8d0908ea36540fc90451a09340e6bc84df0f1a342466f8d51215a16e460681f914da341264bcb5f242a2a8c90f818716ba35e417d8c15195a342466f8d510b7207e46828c97215a37e40068d03110239da763cf171f5e3ea466f878d08ea35446bc90ad0b7207e47688ec71a0a476c25c8b5d242a2d7c65681191aa6479c6ad8c0b1bf13b1e51482551959325e42789991fbe392c17181911de63f42853cd5317fb1f0471852279aae336c5c883df19e233fc6a189991ae62de489b89e315aa32647668f191f5e3ea466f8a591aa216e40fc8ed1244e355c56a8c991d9a3ebc66f8d510b7207e47688ddb19fe350c1c18cdb17220f7c6b9916317fa106c0f78d791aa6479c3028d5b1c3642b45898b1515fe3afc2c28205197a320464485a3161637647428d13078e228462782fb1f4a31ac5ae865d17a206548534bfd9aae2b5464c8ecd1f5e337c6a885b903f2458c76891371f522f9c5bc8a5b19fe350c0708cdb17220f7c5fe8c9717fa355c56a8c991d9a3ebc66f8d510b7207e48b18ed119fe350c22b8cdb17220f7c7638ad519323b347d78cdf1aa216e40fc91631da244dc7d48a41147e441c6ab8ad519323b347d78cdf1aa216e40fc91631da2376c66d8b9107be18145898b1515fe3afc2c28205197a320464485a3161637647428d13078e313c48d8b0d1f493b1e8568c0d1d8e479410482b5237e344a64bcd79057242b46068df9001a1b5465e8c811be231bc59e8c971c32437462b80892432344a913cd05244e470c6ab8ad519323b347d78cdf1aa216e40fc8ed119fe350c4cc8cdb17220f7c5bc8cef1af20d6c15c8567216642b46a98df90c0a003436a8cbd22de3afc1d3914716b9470e6ab8ad519323b347d78cdf1aa216e40fc8ed117ce2de452c8cff1a86213c4cc8cdb17220f7c6b991c315aa32647668faf19be2de46778d79057242b46068a6ca3872d7c90a8aa314f6487c5ae8d7905f6470c8568fdf1c9646e47e882e3191628bc779522796be485453d921f16ba35e417d8c15238642b47ef91b91fa23a145e385a3171a34bc12c89a51f8545be6ab8cff22de489c70c4a6d8ab2269468f4cef9aae2b5464c8ecd1f5e337c6a885b903f23b445f38c550fa23b1c8568cef19163a1458a85a3197a156470c4cef9aae33fc66d8b9107be0ad48dc8dfd18de0a240118cef16b946fe88f8c6e97fb355c56a8c991d9a3ebc66f8d510b7207e48b18ed1226e3ea466d8b9107be2de45fe913719323b347d48a41147e28bc6ab8ad51f5e337c6a885b903f2458c7688ddb19b62e441ef91bf19be35442dc81f922c63b445899106a37f42b47638c4f04120cbc68991bf1f492ff66bc82b9215a30346fc800d0daa32f45fe8f0b190244dc4f18be716f2295c52c8a41147e355c67f8d430ee61f7c6b98ad314da29a45178a2b20062dc49048d8518d640a40a18a1f03c52ff65fe86051aa52c4e6ab8cff17ce336c5c883df23ce181474982b5237237f463788a1004637645ae8c8905f62c4a792cf171f5e3ea48c48cdea34f469c63251a9a35229e45148b7921be336451b8a410f1a32b438586a10e02271c6a18f351ec23c7c7928d0b13422a8c8a28cc91a2e3f728d4cd0919be40b469f8d0b225a2a8c4d0870b109e33248e7c5031c61440e6ab8cff1a861c2c8b1910319c943766408d5719fe350c4928cdb17220f7c6b9922321ba2d746898dcb10f639828b7cf0b19022f9c55892091bfa400c1448b151d752c3e90c8d130112437290cc91b0a9e394a64bcc51096e43746894bfd9af22f9c7858c811aae33fc6a180e119b62e441ef8a2f200648246378b3d01123aec6898c571236153c72952099af2355c67f8d43156231e49048b2896172c8458d80f90412338a6f8cd5719fe350c22b8cdb17220f7c63c911f1be22d72672cb7518e62b547d78d091d9a32645148a791959441e6ab8cdb17220f7c6a98ddb16f211d415c8d7914ee295452b8a5914b6290451f8cff1a861dcc4cc8d731822441c6088be71aae336c5c883df1aa62c8458d8ab11bfa0a246728d5719fe350c3b98457226e278c569911f14562dc44648e4d04ba3bb2672cd1301f208246728ce3112a126c6408cbd1ef63df4749870715b22c2c58a8e8b1d762d5c22a85c8a20f36146378c6b056a40a41178fa5065e441c5e881951fa1447e48d8aa7087e1012672cb211636082473c8ce519c544f62638eb8a2fb303456f87f522fa406c6e0905f001a34bc6cc4b7995da2de252ec6f914f6319467f8d431ae61dcc42785b5134233246598aa11b0a31ac5608abd1c9a1d0477a51979282465a8dbc2e319912de65bc91b714ba44cc57090df19b22dd46398ad5227a447c6858bfd14ba2de48db913315c2325c8db8a4315aa462466f8faf14ba2de48998ae1227a437c66c911f1a1648645ba8b1f163613e44d08b0f1e2e45bc4a091cf001a3ddc8d48d410c563d846288d8d22d1325e64b923e97fb34245fe8cdf221e213c4d091a9001a438a5fed23f192f1a1c64b90e2a2d318fc723511f94ba2de48db913315c248645ba8c7315aa350c636911f0446249466f8d0922d248fc871800d1b661a1c506516995e646dc5648ddb1da207e42dc8a41147e)) (q (ReplayFast.packedGroup 6 0x28a45bc8b7515aa11d43c6918f18ca33fc89c8d431bb61c2c76881f90b72354466f8faf1e2e2f9c6068ccd16be2a040c38caca2c33ea46848f1719be46348168c6509be463c6068af315c62f9c8b08ae31bf2003436a8cbd20060ffc6d08dfca2c3342c8b09003127643945bc833909be463c66f90df19b234fc89680e11c52268490c4e29a47e30346c889f917263dbc915516d801e4202915cc0d226e2dd44d29022a2c31b5470d4ccd95c62de423a918f1bf2003436a8cbd20060ffc6d08dfca1b7337c86f8cd91a7e44b4427870b030e2a045518a29163a2c7c4d08e3121b63324616821918b2226c66691aca3631e245718c8aa3a744dc5ba91d32362462466f51d39f52474c78b4a6da44e2de489b8b7518e62b546ab8cff1ae6350c4278a6d22c229b46ab9227226e2dd46398ad524562d7c551818722da29b46ab922724562d7c0c38a81145233fc6a1870b195945b67d48d091e2e355c66f8a8119fe35cc571878917ce400c36a91eb1fbe386c85651619af20ce426f878d1f52342478b8cdf215a45845f38ae31c36003436a8cbd20060ffc6d08dfca2c32d7c5518a81235e392c5488e48991731543e88be7191548ae89b8b7521ee48ac5bc847522c246c2915cfa91e2e474e5f391d294db355c66d8b9107be33fc6b9922716f244dc4f18ad519323b3478c8faf1f52337c51f8a4114b6295c6a885b917ce07e47688a6d1aae2b5464c8ecd1f5e337c6a885b903f23b449138ae317ce336c5c883df19fe350c62a91d30f122d7c7f78e931a6a09d45858d1322ca31bc906922b16b929b66bc82b9215a30345368d5715aa32647668faf19be35442dc81f91da22b8c66d8b9107be33c467f8d4305361dcc5bc913713c62b4c59f8df9001a1b5465e900322da0ffc49d8e191d7e37f46378d1318b21d9c5538c7917c2354c8928b5d0ace39347148825074e1d946ae8d05174e2dc2536cb5f154646bc5368c5107fe24ec8928d1294db2b8c80186d51bf12dc64648b70a44f2de486f8cd9244e3c9466f8a6d244e3c9466f8b791aae336c67f8b9107be33c46a885b903f2456c46b85bf1af242b48758d5716f216fc8568cff11ae35e453c8a291aa216e40fc8ed11bb6336c5c883df19e2350c111870b23b6355c66d8b9107be2c7458f8c2d0f82354c8f386051d6a46648eb51db9c62095408c8d051aa6476c8f38c4f07a2139c25c8d5b1a263e945ae8df917462f4c6018e9913ee2e32875d16316be341490a8b5d0972476a8adcd57244e3c9466f8d510b7207e466d8b9107be33c467f8b79226e32647668fa910de03f48568d7922b6355c66f8b7910de42b407e8d7914aa295c52d8a41147e35442dc81f91da2336c5c883df19e233fc6a1822321d6355c67f8d4319b62e441ef8cdf1aa216e40fc8ed1226e278c56990451aae336c5c883df19fe350c89b89e315a628bc5158b7123ae363a822d0ef16e2302c6fc8d5b1b1d43ae68291db189e0f4425c8d1316ba2e8c5e98e98a2b7458c5af8d05242a456c8ed4a6da05a462c69f918d193244b446b85bf145229e43858c65231e2bcc8a79113181637e40068d2f197a29b491f90eb0ab23af443c8fbea1d7342c0c38d971c6208643e090f3235a43941e890ea94db1c2c514825521de365c10c4d8fa3ce354c0f791a8a3af356c8eb91f6a3531dcc4648eed04ba3932792cb7916ea31cc56a8faf1a123b342a38c98a44f44dc5ba8ad5244e3c94913918b193228a486f8cd9235248fc6c79227235248fc8c58c9914f228a45bc90df19b22c7458f8a6d1a7e4634896870b208a319419c84df231e30346fc800d1c2638c461687c1225e46b2536d18b19322dd46398ad519be34245bc8475231e30345364d8f9b1e40b469f918d1a1644b4551818708ae2c948d387d1182226948258d7f14bd363e53c8a2916f22dd46398ad519be34243c68475231e363c6328cff16be350c0c3870b1959363e3e88e1b1b1e00328d4d2272316326453c8a2921be33645ba8c7315aa09548d492272316326412a8a791452437c66c8b1d163e339466f8d3f225a1c2c7188d97185a288c3e091ad0c0a3ad40c287391ab6320470890df19b234fc896918d16f2137c6328b0b15e6444c87291710431384670d918e99cb489c8c58c9904aa28a45bc90df19b22dd46398ad51a1233945798be70f1a11d438589c700c2463c27e8d431e3e3e3c6068cff1bf2319400686d51a7e32f46408e111616327480190e5189e2c5448d8e1918ae394a913cb79226e2dd456a8d5719b633fc5c88d4307be1c2c6789227145229e4763922714f228a46ab8cdb17220f7c6788cff1a861c2c6b98b7518e62b5458e8b1b192e489c5148d5719fe350c070870b19b62e441ef8b7904aa33948818cdf1aa216e40fc8ed122de355c66f8d510b7207e47688a2919fe350c3858a7904aa336c5c883df162630346fc8d5b23ce429a589cd5719be35442dc81f91da228a467f8d430e1629e412a90ad1c62355c66d8b9107be2c7458f8c2d0f82354c3028b1323323ad28b7cd7909be42b46068df917ce003436a8cbd190245bc6f88c57161e31ba64bcc971aae336c5c883df19e22de45ba8c7315aa340c53c8a291aae336c5c883df19fe350c3859107181a37e46ad91e7161a35442dc81f91da2354c08c87c11c612c365148d430e162dd46398ad519be) (q (ReplayFast.packedGroup 6 0xffc5a28ff9962e3fc25b5cae316122c0c5838b2f1632003436a89f91f0a400c7888b45169e480e49d900ea3e72e9c8f94c8b9d9a34e48374d719ae234e46e38a7923ce42647928b9d15e6374c6558acf142242248a58c8b15c62f9c60b8b0916062c145838b2f1e4a2f3453c920314da26648828b8f180e26945b586e70702330c6978f0f1e2235dc5a28ee30d4641f47fc893b164d2ebe5d790049cc72cfc7314c8b95c61e246454d719a722bcc8f38b81159234e45c08bcd1956374c5678a112112371c53c9099229635c45f38ae30f12400c3838ff31fda305c5c08bcd20ce2c0c5838cab1ba62b3c508908918e62bcc7c28b45167e3d2c8ee82d71d7222846b351dda3ba328c66a51dda04e477438586a11a862fcc6854d7198e629b4385920323ba2b8c60b8b03160e35c48f58b3f2451471e6518cd51f55480e6529026a4533c3c2c251dd94f244547d58ca319a947ae16b8d712326359a6b8c80f06822d7c835514b98e641b68368faca25326948124e7997d2082473c51f386f23c9a6ecc7c11bb136f627e8d2f197a3ee46cf8d931cff06546a34a6da0ce350c67f906b221a34fa882cbc7202132366468ebea26f350c14d8d5d17ba2d72834ccff1ae62d74834819518d535ae6088d6aa3771bb47e85089a11232a26f0d0891bc13c96652904ca3cf19b41ef8cf11b6a3e846ed8af31592413466a8d391945415681a8a4320a9489e5bc922723ce3c9466f91bb23ce2bcc5c883df19e23c9466f922716f244dc58f8b1b1aa216e40fc8fa115c644145798b9107be33c46a885b903f23e845718b79163e2c6c43780fd215a35e48eb82751bed44167d48ecd1932235c2df8d79215a475c13a8df6a377462c899918d19322b8c46b85bf18ca463c8eb82752375479e91391e71aae336c5c883df19e233fc6b9922716f244dc5ba8c7315aa44146ab8cdb17220f7c6788cff1ae6489c5bc913713c62b5452d8a6d1cfe29b4571922716f22c7c58d8dbd226e278c56a8ecd1e323ebc8f98cde9b7b326423a8dbd23ae09d46fb4dbd9aae1e245718cdb17220f7c6788dbd16ea2b548568d9519be07e47d78f1717ce3fb47bb91289cff35e43c682b919323b3478c8faf17ce337c6a890ad0b7207e47688e7f244e2b8c8a54e7f96be46bc73f8d5719fe35cc8d78a7b15c6350c4928cdb17220f7c27c8d7123d641ec7308aa116ba31446c28e9323b939fe6828e7f1c3648a40068b5d1eee480a882cfa91a123b3478b8cdf19322f9c8f98d5114f235e42dc833909be07e48568fa115c644146ab8cdb17220f7c6788cdf1aa216e40fc8fa115c62de48f98d7909be452c856510596be46bc8f58e1b15421b548828c6ea3cf462c64c913316f244dc86f8cd916ea31cc56a8af323ce2de45ba8ad5231211d43c68cdf231e3ebc78b9133238e319467f8c0d17ce2b8c5798e1b0daa27e48018b9307fe31bc915914b226548ae5af8b4d15421adc5ae922b18ca33fc6a1884f14f20d044d089bd199148ae91f8663134a412a8f3cfa91a123c5c66f8be7231a40b48f38be722662b8c3c48fed1eee46ea8f3cc6509be463c60691e7127643946c889f91ede2e4c9158b7909be463c8998ae3229548ae685922b16f20ce488780e12226453c4d0854f1ca6395c1bc8d2ca45748ac91f4dd985ae38c28f3cae320061b546c851c797ce2b8c3c490faa20b0ffc8014e7f981a2f9c5718d5719b62e441ef8cff20f62d743318e1b1cfe1b546ad8d132006441462883ff238e3612536cb791aae336c5c883df19e2489c6de8b7515aa36d47d081f90b72354466f8faf1d9a3c5c64c8a7908ea1e346ca8d79181a37e44fc8b9314da2de43c68d791aae33fc6068df9001a384c6ad86d517ce295c6a1870b19b62e441ef91e716f2295452b8a5b148228fc38582d7235238c45138218a3cf354c8f38b5f068238c45179003056a37f441e88a11bb129b67d187d1134a412a913cb7921be33649138a6d1e4a337c69f912d0e162bcc5258ae318fe29b47928cdf1aae35442dc81f91da2336c5c883df19e2437c66c8d3f225a1c2c9138b79226e2b8c87b8cdf1aae2de44378a5501fa42b48e98d78a1ef3ea47668c9911ae16fc5148d79215a1e248e990f714662d7c540818722c238c46828a231432086487090f3230531fe8c5918d205a453c8898c9911ae16fc5148c65231e1e2487b8d0b1502061c7188c7f23ee09d490e8b791452337c86f8cd91a7e44b43858a81030e38c42df918f01c2268487782191816286c86d80411cad487691f90e11d7245941e88dfd21ca2284879921d2359474e66f8cff21ee2d7c3c48ae31aa216e40fc8ed119b62e441ef8cf121be336469f912d0446474c8708c4f07a212e46898b5d17462f4c74c51d39a0a1cec8b0ccdf1aa216e40fc8ed119b62e441ef90df19b234fc89680e11866310c6058df9001a1b546978f7920062f945f58fc11a26315c905c797241529b69138b79226e437c66c8b7518e62b54536918b19324584536918b1932489c89b8b7518e62b548e98d35244e29b48c58c9916f211d48c78b7515aa4624571878919be3ebc78b8c0d17ce400c36a8df89a6b3ea46848f1719be437c66c8d3f225a0384385902d1a16061c5408a2915e6453c8898ae30f122f9c7f78d35161643948d8923f1236268471890811c7e286c10c5161a2c2) (ReplayFast.packedGroup 6 0x2e142dc8c6d20ce34fc5848b0507be33c46178a79144e3bac61f8c3724323a748128a791da2376c5c285b916122c141ef8cf11c863a7447d87c1198a354c6ca8c0b1eda34d473b8381189e35dc7144e7798162e142dc8b09160a0bbc69a838119863d046bb84491cee15cc7d28cc7179232dc65c909315ce382a7b6cc2f1da2376c66b90671a0a2f941a08f6d1d92342a812c8fb0f8233146a98d95181635c48128269001a330c2248e7b144e2e845c285b91b7a2f2465c8d869cf7341473d8c4f1c5139ee73d8d270ae622047d28b71207943ae6258ae121d636545e78a77141605ac8ad8bf5180a304c65b903d07623f440848d0b167e2c5c78781d10b0a28343b88e18a2b73b446ed9077179e2b845d08cd720b60a6c111904d19aa2e142dc8b0916062c1458383df19e2366c3438d0522b6344c7338c4f04863a647d28c3113ee32dc2a28c1717d6417c7f98b27085a1c1c6668f4a9ccf2b848ef51d38762474a505ca77179e2f545d089990446413466a8a431756283c5058e671d62331c662919f220a313c6188fa51fb230ec65b88c7180a382c8068d77178206e45e28419207a0b646fa50eb95c23b446ed8cd720b60a6c5828cf11816436c689915b21e634128adc7971c3945865708643030245847574e0199ce38047054c4b95a22bb46254b7197a6331a90ccc2f170a16fc6ca8c0b1ae200346fc4d71960a34bc69a8d709c53375c7338c31179232dc65c8e0a998f399c4958eb0a3770ec48dd90109a8b351466351cb95c61e245f391cb1fdd32a633683df19e23e9c5648af915f628448448ca119ee16e2844d089142a32a27d3d01519be354467b85b89a8b13f45568aab1a8a2d1c7d34ca195e62b245218d511cbb337c5654fdb95e22bbc8448a10a37b29dc385899923792b2e5658c72958b3c945798ac89e7329e4513812b0a8e3a728e2ca79144e471279dcc19168a3e12849c181192627e46e0521d93f237026dec70b04463bac72183a51ccd35c65828d2f1ef22f948124d35981634d28b0c1d1190e3f1a887cd3915da443c8b08d711916374c655902b18e6480c76591e715c62c145798f25159230cc6518cd51f560bb40d78dbd243a424c4378dc7181643cc7b790db173a2e3c69489e50f2e432421287eb1e75424e90e902b18e6328c66a8fab035e0bb48f38f2515e62b24849902b18e6328c66a8fab035e0bb45718b051e4a2b246198c0b21e63dbc86d8b9d171e34a43d389e517461e5c63f84250e863cc47998f391e763cfc7918e6f09a623245628bb318923f6c6b287cf1cb9424e6e38a771bf6221c4cc81490fae13f46a18f3f1f1a33fc5e690671a7e314c86a8dd71746313c694893b2126250404982b3173a364c6508d66a12741ac741905f0e0d36f66198dbd179e2f246e38f6f171d36f665191e71ba63c945798ac9205631cc9018cab1d9633547d58acf142237342a38a7905da36f438582231332424c6fd8ba31b8e34a460590da9b7b40ac6398ca319aa3eac2a38a79035e2b8c7928bcd20ce350c69f8dbd205631cc6518cd51f56151c0d782ed1866302c7b790db171e34a43d389e5174631fc2128f311e762a6c5b44dbd9b8e42644438a6d1a2a43543c48d0b175236f47f64ccda152382a85dcbc906ea42ea840c78922013ba66ff8ee89a6b34d481251b185ea367a887caed22c235c4645910e96db2c245828b6c96173f0c69ac2ef1f7d3e5e64f8fbe9a5b090c8ef5101941a366c88089fc943330047f74a1b989e1e5c8ef8d28a21f40ac5078c73159e28445798f25159230cc65591e7194633547d5910f15c6305c5d08f25179a419c5818b0718662bcc6178a79144e04ac2a38d9d1d3a371c385806109fa3e3463f8b8f1a7e09446018a1b17a6364c8488f0f168a3c5450c907c9437300c5848b051d6230c47058d7706ee361a887cdcd243a443c52c8a5510de371c7b78b8f14362e745d08c0b21b634a43cb8da5084a17a47988f971a59443e8158c73194633547d591e715c62e847928bcd15e62b24887902b18e6328c66a8fab15c62e845828d35160a43ca69acdc714ee221c8098b8f0d0e30146cd510f973a443c8158c73194633547d58ba118663dbc5c785210f4e31fc21285e91e623e5c6058d2ca21f371c6fd910f1332313c4a087971a8634a467f91df20d5436e5f58b6b1b21286e5718b0521e548766198bcf1792371c7b78b8e9a5b00dc5b48a9b1526364436a905f1a5a34a28c1cb051b3543ce60586871b353dbe5848b0504a2300c67389f91ede37fc870ce071c1602dc5734a199aee0ddc7e451619ba632ac567914b211228428e9cd0b21ef04247e84e8d9d1a215c74a4c7f979214847584d9d8256221c6ce4d2d8f2e0de472a505f95c62fac49d9002a02721bc29090d4a21f2f3c6fd90d31b4943565e790d51f9d35c68ee8d7119562b3c6458d391ba6443c508901315e6479c60887f5182e2c1c5818be7164e2b8c82f8a0ca21f34e46e98cab159e452c8448a10a4572b8450651eb98ce008c6c95203947e471a809cdcd141e284c809505f95c62f9c60b8b0916062cbc36e89fd0026417c6bb8f4b20063c44351907d2405442e885800c9c4f2d0c30d8e26a3bb34e4836d06d205641bc78b506da0da2dda6b8caed23ce35c48028d391ba632ac567914b21122842802cc0d17ce2dac6c84b2795c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e9c6088b9d206a34a45858bd10dce403c6c94a6394fa11d45314ccf999e17227adcc1716122c0c61480891eb63ff26bacc0d2252269469788071ae9403e6128f10993b32746fc8aff056a03e400686d513f23e147888b4f201d433e6548d3923ce40146e390cf19463352867cc1114f22f348158c731f56409c8e288870e161c045ea8f5d173a3f4c4d291cb14d932966528ed11bb62bcc5644ca595da32a45668a1115a22bec6548d3923ce28ac8158c73194a30cc6058d71001a37e2652cdc71b3a32947d54afb991643d26a2c52514562e848778f271a8a0cd42038e52a3772f1c8dd4a3d947a2dda838c43f20e12f562928a2b17aa1c044e38f5d15f63c9a5becd5b16fa402a6c3cc271f65387647784df1c8528f66528fac995332a46ed8ed1159e32ac5088a3d21113bce5538ab908092f565158bd495f329dc88250bd99be3422617ccb719a92f5612a8e4295f72ee47e74e35a112284263dcc7b197547ce60f8fb2a04742245084ef79dee197c77e51bd974228ac8de4dd99546177c72551b581760acc79f4e3991de38e25d3ca2b001e2e9c7934bfd94f204645fe51cb8fa2472a8e2c475238940d653c888708ea3f3a51ecd39229546f62928b9ea12332f484e503f9a72452a562ca2904aa32b27d3cc0d1b2143ae571800d1b662832531ce9d14c63f3a887cd5f133231ac7ef8d0ca3cf479c88790eb1f4e2bcc56251cf94f239246598a71239d2b167688ddb22722e142dc8b05158a19b45648d5119be40fc6089091170a0f7c8de8c3d144e29e47688ddb19ae416c427829b0e1631b45218a3d20ce34fc8158b0916062c146198cf1206a34148da8dd91aa6408c68583411c62140c8f98b191c6947ce4d4858123e6436c68951b594f2376c66b90671d3a390c3e08d530682342c59f91b4a37b36545138bab1da2376c66b905b18da419c69f8b03160e33c48de84df20ee2bec6828bd5068230ba5eacbd5217a29d43c48af8a37b29e46ed8cd720b626643858c6d20ce3a748de8e4311f61f043db8bd11de63f4c6a9903d14ea00646858fb9193e4272848cc611da2376c6368cd720ce34fc5818b0707be33c48488a71145e387431e8d8714f2376c66b905b13322a0c8158b8516062c145838b0b206a1b9c1c08d951ad235dc8828f15219e1a8c83e91d9182e40947874d879a0a0b5c1a08d531b0e342a70ec3df1da2376c66b8a851512416c8488a2f14e215dc53c87730e162c0c5838cf11c66387468292191aa63d8c1ef8a851512376c66b905b0ee615dc90c8d530e1638cc53c884f18da419c5c284df1b2a408c68589a1137a33227b1d0771b0e3d8a81fcc4b1b5a1fd481f4d87967e464c17a8c171eb13d8e82d884f18da419c69f8b8516662c145978c331a1626847248f63021240f417d919c9ec72ab45558a43147a36544d48df9096200347b18d2f1f0602547df8c5f1b8938768158b85160a40d457d8e1d1b2942462bb8a791da2376c66b905b0e1631b48338b03160e33c46cb8e9d067241dc57d8d05068230ba8b0c5851c3148664648e2c985f342c59f878915f3305c5f38ae31ff146765f3919c95f726943e891ca9c3b137c8355023967e46d68da909ca06b40d45218c33225226941c08d2f1e82201c8114e35934232cc71a88251bf238744fc8d1317d230946004fa79f4e2bec57c910f1da2376c33683df19e233dc2dc8ca1211228426ecca791bb13e9e8878ed11bb619b41ef8cf11f4e2b22875d10f23ce43ac8878ed11952376a874d0e90b0532e665b8cb921c33d046bb90e0a1e72b845828d9aa1d72bcc8758ed11bb6335c8338d3f170a16e4562866d07be2b24826905b219631846a88cd5044619d44cc8cdf21e62e146ed90cb18c2335c82d89990e162c0c5838c2f14f215dc90c8e331d3a28bc8b08c2f16062c1c58c8c0b1ae242440068f0f168a3b842788d86a2c33654662919f220a30ec8678c052122409460b8f0ea1e7312c8798d95179e29dc8b08c05182632dc81e837513ca0ec485d8fd116d22ec43d68e98a2c3432c5e78ae1170a16e47688ddb209a318466b905b0cea088c66a90671a7e0f7c67891611a0a40440b590770f1228c45568aab1bca319c635878919e234145668b2f1da21a8c9148f051e0e324482f90031a26306c5d487971a822dfc7748c44a4531a8c5998b05165e1b9c21687310b0a3efc83e912b1b8928c665b837513ca0ec485d8b691762317474c8c4f080e28c481e5011a06a290c5768fa9182e29dc5e78ae11bb6318466b905b1332088c6368aad1556419c8158b03160e0f7c808919f219e48a483b8789164e319c63591f12322046c51851f1a07a04248f891b11a1535a65818b0718322d147874de58f122c9e60b8b03160e2d145938f8517fe3fea914caad15561e6c6858b3f245237928b0cae1160a1a1c6cd50f395c22e142dc8ed11bb6413466b905b044633545828cf1181643cc8b08f6f1a0a32dc86d8bc906ea344c5b6c797219133765848b05160e33746bb8b6d1c0e2c046b4502598da376c66b9067168a2cfc78a8d0b0d5a04240539077207a354c774d07d023620f44508ee8a1d72bcc7688ddb158a19b45648b850b723b446ed8d5119be335c82d8999209a3354636902b20aa419c69f8b0916062c1458383df21d640ac82a8ba11da2376c66b905b1332088c385904d19aa) (ReplayFast.packedGroup 6 0x2c143438cc502d641dc8808d9b01f2304c689903d17460b145bf51059a0a45dc6308e171aa6029482c8d0b0c0a3abc36e8f431e8a32247de8eb516ca0d3c7f24cc594ee33148828c3b21aa32da8d1c8a11d7142065e78adf182e41948338b050d0e420484790771a1605ac8d14b6da2fa33c456f8b850b72354466f8a4f20ca416c3b9822320ce34fc5c08ce11da2413466a8aad15562a245428b05160e413c7b78cb7179236bc6058d0522ee31841ba8e1716da354c68980a51cfe2fac60b8b09160602246148a189cff319c6358d9109e220f46675013a02634e47688ddb15e62b22893caa7224d404e625901315be328c6e851eb89fa47ac6c98b471cfd34ce6c98bdd18ce47ac21f8efc9ba72ec45d090bb191536be56f8daea0272bb48095203989e314c744521d83de232472b518395c23aba63bcc0b1a6a31dc647513595c22832809d01323ba2bcc89a508f96062c14583908e9dff25e41688efea027404c6258ca923ce2bcc5648ddb1da234e48c18adf160a36bc5ce902b18e648748158c732406374c8bb870305da06bc33a8f6f171e1e9c4f28b6915363bb290ecfab194633528c1cdc7205631cc4cc8dfb1f56328c66a4f9d96122c1435190e0a0d721bc8b95159980a456286acc0521c20e045855013989632a45e6902b18e6479c27e8d5f15e62b246ed8ed11a72374c9018ca319aa3eac8098af315922b7c5828daf173a40ac6398bcd1abe328c66a8fab24063dbc5c7852117922b7c6058dd3205643544a08a1b20d5435686a85210bd246f438182ed13ca1fac7ce50d59bae369483a8ba9174641ac69480f920061b546fc50139b8e404c5ce886f20ce34fc56f8c1716122c0c53b8dfb110e0c243eb91bd1f1a1c0c0d7917321aa101c3cb89411752364c694906b1826309407c8a18a0271a1c8158c73194633547d592031ba62b7c53b8dfb110e0524798901317622e8438190bb2305423e2ac8b3f211e32ea840cadf2101404e56f901323072e3c60291829b5f302c3438d351b5e324c240921c9b77190c0c08eaf03a2321c6dd4e1da1c20812652c6251ac942c65e390b0989732a48f3866d18962bb46524d9d9f7a2d92625cb850b72354466f8c4b1452293c832905b0e162e046708c6920562c141ef8cf114f2367470e8be71452293c832905b0e162e046708c69160a33c46998c0d149e419482d8457170233847688b0519e245b46898d7521b63414292825520a534ce6308d9711de09548358d331a09387681b8e1d20d634c4527906518d228a482d870b14f238748358b8119c23b445fe8d5308ae419c6368cf122da344c07c8209164a342c74291df0b462c548484d3198c2365c12a8d05182226943e88d309b3b2e142dc8d5119be312c53c8a29149e419482d870b20ce34fc5c08ce11da2376c8158b09160a413c6ce8e9c964b30445148aa3030e378c5928d05134a472a74ed0370b7e3a74505857718c136766b88c0b001a37e2645ca3f14821c0a652cca5195240ac6398acd14222b448f38af31592376c7688d391916374c90190f50e06367486790270e1628a46cb8255173a2c1470d800d1a5e34d2813cdc714521c2c53e902b0aee3a748138ca319a9433e6ce89990e16479c6548acd14222b445798ac91bb63b4464590f5145234e48158c7323ba433c6e38bcf14c6471a699c7d1186626946994d9da3ce32a45668a1115a22bcc5648ddb1da2322c87a8a29194a34e46e9902b18e6480c3818ca319aa3eac0fd8d9d1eba30345f3902b18e6328c66a8fab179a357c5148c1716122c0c5838b2f14f23274606902b18e6328c66a8fab03f62f348338d5f1a7e28a46e98b0916062c1459786a1138e018478f8f8f200a3cd427e8a2915e62b247d38c0d17ce2bcc5648c171562353470d800d0daa34bc7888fbf225230a462b8b9d1a5209545ea4fa79ade319c7d3800d0daa356c6978f7f1e1232042639129173a307412a911f1a5203e41048ce31a363a2a79ad06b11de3cd45848b051862002c5c782511c013cd63c68f3517e235947d38ef1001a344469791b5225202c45638b9c993b32b46db825520d62e743e88c9c9ebb371c53e90271d3a1a843808f5d2056328c66a902714fa2f9c6398fab179a419c69f8d4309fa2c24581911b206a44145368bf317862f445c78d0b1b2635347dc8ab1070235bc6bb86a320f936766548acd14222b445798ac91bb63b4464590f51a7240ac6398ca319aa3eac8f38a2923ba433c6ce8dc697e318945f84d1b83fe346a5eac91b0906394a867cca91ae2302c0068df895f72fac6128eda994b32947688ddb15e62b22652caed195232945668a1115a22bec6548d3923ba433c5798ac923ce40ac6398c1717ce2f5453c8ac9205631cc58291c50e1645b46948d75173a2b147d58ca319a947165f38a7914562f348158c73160a357c6518cd51f5647145e690671a7e350c27e8c0d17ce305c53c8a2b16122c0c5828701138e01847af8f1f174e3e3c6948d75173a149412a8f27177e2ef45dc900f1ec228ac5d58aa3134246dc539500f9a1637e400686d51a5e3c447df8fb91852315c6c98c671c7e3bcc54d8e74a38b2b146db8b9d20d626943e88d3297ab371c5ea870b238a3eac6518cd497ab29e45e69067205631cc5848b03160a13f46518d3f19aa3eac81391c5110e1c044e38bd51eba)) (q (ReplayFast.packedGroup 6 0x3ad48b28b551bf94206913908117220f7c678918319be2dd48a78d571aa216e40fc8d1f1a0a290481990f31e2e304c56f8c171da233fc69f912d08ae28945108bed1aa607bc7928b5f03ce38148c18cdf229e355c9138d1f21023c945af8b9107be35442dc81f91da2354c6788d0503de376c67f8d731a7e44b43b98457144a288c51086f3100247247164e059af239747028df9192600346d18fbf1de2178c6378b3d1f0938b66898fa5223e08bc6c28e2d126e31aa792cb9107be460c66f914f1aa216e40fc8ed11aa633c468281ef189e376c69f912d0ee603845128a231e4a35e437988011a263e9448d822f1c562a447204f2597220f7c8c18cdf229e355c6a885b903f23b446a98cf11a0a33fc6b98d3f225a213c8d78f249a3f304c34388811a3d4206609918319be453c6ab8d510b7207e47688b9107be33c47d090e7170e354c5af86f9220a341434388811a3d44168c18cdf1a7e44b43b98a2514461ebc2da8e2aa1e7313c913918319be453c6ab8d510b7207e47688ddb19fe35cc69f912d109e03845c883df19e21fd433182fb027e015c6828d791a263e948798c13244e2b7c0f38fc11926004c50650f396be13e487989a102b646bc7928e411aa6246c873514da07a3544564914ca09f2bb49134c8f95da489a87bcd5719fe35cc7ef9212a4372dd456a8faf24363c5a7d4c1d115be28326c5cadf141941de5bc8b7515aa41da828ced11aae2e441ef8cf11f4241445c38b5e99b335cc85a8c6f155231ac90282891d7948164538cbd19e6168c9028daaa16b308459e8cbe99af395c72987eb191b149489ed183227a086283cc28920f212b458a8c8d1d1137765798ddc99db33b466b4d0795e6341c85a90a2a1cb2bcc8724cf995e619b467c90c516e533465798cd09a17342c66c5017a02e336278ccd8b1e3140ce8198fa89dc32bcc7704ee595e63b92771caf31dc53d2e5798f4a9e2b2bcc78a4b8995e62e2263dcaf31a0d34fe69f8cd895932bcc5644b9195e62e4289ecb7515aa28fc565518396ea2b545208aca98c345242dc507785722b2a909caa3242541465798b9107be439c83d87af1aa5474e66c8d5f1aae34fc8c7912d19be486a537d04314dd423e5ba8f1715aa43b2879caf317220f7c678921f1f4141365798b9107be33c490a8fa0a0872de45ba8ad501fa2b2a90dcb7916ea2b544378aca9cbb2dd456a8b7902d603f48568e5c9f6f30ac7db508581764212513ca270682390a63bcb3f1c3140be550902ea027404c7354b8198462cec65f50678bce0bcc6dc51f3909e2a848415001824a4002792c9a11e493c1678291f2a0b730447e050658bce0f5c71e4db18bce31aa527cfc907323efa50ac509182a39aa8cfc16b233d3c963228699196533866078df8a0c72e142dc902b178e2f3c65b8f1719aa3b3a5e6cc6f16d9420e53d86b7210d2e7661186f31f6e1b947354de196b6378266dcc73195233547d650ffa1fe32626eecd0719fe1712667cc0b199e3f225d0ca41147e1e9c63f8bb1174242ec6ee5089959e32ac50890891a72452a89ccc0b1af2319489c8c6919b6376c6f78b9d2106489c56f8bcd1b6a2e1c5af87af20c6029475781d1190e36425e6ccdb03de1cec831917916bd420e6348def173a44e48c58c0b030237040068db3197a384c84191391bb6336c12a82d7068236d4831919316bd420e64c86431d5e2b8489990830e7646845af4def98162bb4913868715be28340e88c871bf1340660590030daa364266cccd719b2479c6808d629b17278c819c7a919be40cc6f78d8a99af335c6ed8ed1179a3384792518ba316479a509ca13141e28547dd4b6d99fe352656a8d4923cd38d65678cab1c69404e7d98528989744544078d04a06329048188aca9953328c67b8d949cdf1e9c73751e78cda0f7c8f38ca92056312c8098b6d149e41543218c110fea36c2527cb6d149e419482d884f124a1dcc8338b8119c23b446ed8c6d15122a148158cf118ee40dc5e7921b20562db463b903717023384678904315c22f3c5c285b9149e419482d899920ce34fc8268cd518da29dc34390f317ea3014609908f196e474c81e50439a0a2e046708ed1150e2a0c527906520b60a6c8218d131bb6249482890770a8a45dc630877315122a1470b8d5312aa44f48c1521b94ee190c90d8a4f20ca419c6368b050d0e31ec527906520b626648338d3f170a16e487b8db098f7342c2ac8c7b1d59486e682917720a2416463090771a16385c6a981310c0a367436e820524363aba6cecacd1e8a32246ce50f794ee413466a8c05182632dc81e83b121ed414620d894120a144f60988c83227931de527906520b6213c3b99067170233847688c6d15122a145828b0719e2302c63b8ae11b7531de63b8d050c8606046479177001a31847be8e170b92354c3028d0b14f641625b6cb0515be36a48158b6d206e33c456f8b850b72354466f8a4f20ca416c427877320ce2e046708ed118da2a245428b33159a413c8828cf1182e2b7c8158b6d206e293c832905b05361dcc4cc8b8119c23b446ed906718da2a245418a87150a2c0c58390811a0a45dc63090431a262fac49d905f1fe227f458b8b3f1d5e342c61680a50e7648646a9510594ee44145c285b91aa2337c8278adf149e419482d899920ce34fc5c08ce11da2376c8268cd51612) (q (ReplayFast.packedGroup 6 0x33fc5c883df19e23e840fc85b91aa2337c8f78b5d182647845ba8ad522c62e441ef8cf11f4207e42dc8d5119be2bb491390f7182e452c6af884f133236cc6978d991a6e36546d78fa313422c8c5c883df0f5e4402591cdb314f62fb45c883df16463abc6a983470df23e1453a8cc8a3c3201c00691d51b2a486c3fa91e0990b3b446da81f90b7237dc6a8827519be330c64191d71b3234dc6ca51af9af246bc6f981f91da23e848738d530df219146e18e4b18de29d41ff8c85068e43a26f9caed244e2dd456a914b0b72354466f8a6f20ee45f46ca51ef96f22dd456a916317220f7c6788fa103f216e46a88cdf15962964576922721ee39f453d8cff1ae6452c8f78df320f636546d791d51f4600343d78db320fe354a880cb231aa5323e4d28d0494df2dd456a8a6e9ce31be47384e7da31a337c73e918f191e486c3fa916322662b8467f8d731fbe44045798b4ca2032f9c880854d21b139f68b191331cfa413c56a918d19be3ebc8b18b7522fa3c5c821913522662b8458f8b1b1b663ddc83f8df7235a44e452e5135801a475273ed23f1cfa302c0c08dc1001a36cc8278687226939f66d79226a43f101c4bc8db8a2c729ec67f8d731abe03845bc8b7515aa458c90f918d19be3ebc8278e7d16ba335c67f8e7d16ba413c8b1921f1ae62c7458f888b0bbe1cec89c91ad247e463c052868717a23ab488791510db9335e5658a591be6463c8be8f171b5e48fc4b4840719ad36be6058adf0d0e36bc1cc854d221637026f9cd5f13323f7c634cbd11fa139f68279163243e463466f8e7d247e1cec8b1921f19fe463466f904f1cfa48fc56a8faf154629ec6b98d5f109e31a462d8b7916ea2b2c52b8a551be633fc6b98d5f109e3f7c4d08e489be7463c8be91d51e2e003482191771c26268452e913d1992373c8d68c5904ba31ac0528df31dda1f1c2698b889cfb304c44086871cfa3f043318d2f243600348ea918ea2c7413c8b190f719fe42848f184b916ba48548c68cdf243637bc8c75163a1ee346467f8c5b22c62c6460591d5001a1b544fc8f7319e643fc91f921318ae25a470a8b5ca42743fc91f873b19fe458c8ea800d1c262c6487b8aa31a3229ec6b98d5f109e316c5f68b2d1992373c62c86f918d6484c5a388a11d5237cc1a38f84a1ff33fc8b191d513f233cc7b9800d1b661b546058b1921ee2a8c68c8a7b1abe213c62d921516ba385462b90ff18b6346487b91631632302c67f91d5001a1b544fc8f7319e648545ae8e1518ae384c6d98aa314f635cc6af884f17220f7c68f8b9107be222c39d907f22d5347e68f8cc91b9e348462c86f918d6453c6a950ffa1fe332459186f9242538566978bed165a3efc86885e31e1e3aa45a38c211cda38547354b23a0fe413a8b1cd1914f633fc6b98b7515aa452c6af884f1332316c8b18fdf16462a8c53d921517a248fc7e8873b12d23182591cb5d1646452466f8c8f172e486a591d18d19be323c90d8b9785f62e5a630c1911991458e8c78d9522c607e287fcb9107be33c40c3873b18c243fa51dc9a520b5484e53d8b9107be354c68f8d20a1ef2bb456f9226a2c72e441ef8cf122c634128a4cb9107be33c46a890ad0b7243dc8a4517994522ff48d64a25a29236528a7cb1d163e453a68fcd5f13422a8c42789bd1991453e4508eb6a43f487c6bc518395da2dd48c18cdf229e355c52092272066347c512917916be484c8c18cdf229e355c8bc8b5f144a489c6d191d4a4272e5478b8e5d220b47246bc4b9595be30443fa8b95209545e65c883df19e2460c66f914f1aa216e40fc922715be347c8508d0522f244149098a251a3e489c51d8adf2306337c8a78d5719fe35cc8d78fdf1af22c8c8565213a42629fc8568c0b014a3abc0e88c871b2144165c883df2306337c6a885b903f23b446a986992306337c9138adf1a3e42845c883df1aa216e40fc8ed11aa633c48828d04a2f32e441ef8cf12306337c8a78d510b7207e49138adf1a3e42846828a251da2439c6a986f9220928968c18cdf1aa216e40fc8b9107be33c47d08d1f244e2b7c8508a251a09347e9138adf2306337c8a78d571aa216e40fc8cff17220f7c6788b1d1636347c5ae91791a0a1a1c8268b87244e2e441ef8cf12306337c8a78d571aa216e40fc91791a0a1a1c67f8d1f16ba2b7c7688d3f225a28344fe81d11922417c67491651a26398c637920d16bd2e1e9138b9107be33c48c18cdf229e355c6a885b903f245e4682868719fe347c5ae8adf1da235cc58f8b1b1f42439c5c38a0d1aa62d7c6f789fd1ab232447ef8df720f619146bc504da09a2d7c2ac9081941a389663e8e24a2f3489c8c18cdf229e355c6a885b903f23b445c883df19e245e4913918319be453c6ab8cff1a3e2d746b990811b9635e41dd8c4f1a7e44b41c18a2523922d7c83391eca103460c66f914f1aa216e40fc908120a145e67d090e7170e354c5af86f9220928969138adf2306337c8a78d510b7207e47688d3f225a1dcc5128a2317220f7c8b191791aa607bc45785b51c5542068c18cdf1a7e44b41c18c4f229e0eec6dc8d571aa216e40fc8ed11bb633fc6b98b9107be032c1798fa518d6361463c91271af2090c6894d1f97220f7c678918319be453c6a885b903f2489c68f8d0515be2c7458f908122f2458c0528eaf0dba27f46448c911d66) (ReplayFast.packedGroup 6 0x2dfc27e8f331e4641c4633517ba00647f48bd8eb8a2632d1c89851e996ea2b546ab8d5f19fe354466f8faf1e2e2bb41118b7923aa003470991a1197a36cc8bf8c5517220f7c5ba8c7315aa342487b8a551d5e0b0c75e8c5703ce2d745e991e917a62de452a80e1044644cc5c883df22ee101c89e8da5243a43245d48b9901f23fc28f4cd2123d22e441ef91cca3d33a6462782c523d144ce598916317220f7c6788b7518e62b548998db51f42355c0fc8d5f19fe2d7c2dc82232296354466f8faf15da489c68490f71be635e4704921b1e2e36548bf91d723aa3e8c17a800d1b663abc1618ebd03ce2d742038bd31b4a47365d48ba3239a3fc2704cb312266355c8b18b5f18222dea51ac29b01c2460c8b6891b1c3e395451a87eb043136fe5c883df19e234146df4da397220f7c68990ae96632bb45985081a31a35e48404b3196622b846d18c110fea38246cd86dd00263d045c9825917ce2e548108dea9b47368c8758b7916ea441490d8cdf2392463472e82b920663c5a882cda321d642b48c78cdf14de44126d1d0eb1662368c8ea50eba2c62dd456a8b5f1a1640b46ab8c6d19be2b248a58ddb1da207e4875916316be355c83b918f20922b548168cdf1f5e342c6a1829b18da2b245988ae116ea2c7c58d8b2d19da475400686d51b663ddc5068c950fea1a1c6378f17247e1e2473e8a1b200643945d4915f887e457a83bd02d19be458c5af8b2d243641dc9158ceca093458c6858c6d16be355c5648ddb1da207e45ba8ad5229640b466f8b2d2092458c5af8b1f16362cb46fb902d19be458c5af8d571f1137de67691d51bee3ddc00650499b2a486c83b922b19d94636596918c96972e441ef8cf11aae35442dc81f91a0a33fc5ae83bb17a23b446ed8d3f225a0e0c7d2801f169641246c24b4b9a7e44b41c18b9107be33c46ab8cff1aa235cc5ae85b918d607e40ca8ed11a0a376c1dd8b4aa093008c8d5518d99da35e48c6502da2c62d7c6858d5720592cc65769226a103337c90d918e98fb31f46c5514f859a39828b1d1631aae34fc62d918315da489c8a7913314f62a8c8408b310bbe3e2466f912d222603844278e492092463c8be8daf1d2a465c91f4b31a2c631948408d57229e44cc5518a7b15da489c87b8b310d0e48fc39d8c8d109e332437c914322aa46b2646d1631aae453c8998aed244e31945988687247e1cec3fa9081154629ec87b8d3f16ea2b5480b912d1592337c7d7921b1e2e463c50d91d723aa061400691431b66332483f808f235a3e3c90e8c8d1ca53e26576922714de41dc8be918e966342048b18d57229e44cc5518a7b15da489c87b8d3f18b62cc45968a0d1f521b744fe80131a3a321c7c48f4119122e4c8ea9143231e416c8408aed244e43dc8b18d571a7e478c850921b189e0f4425c8cdf1d26439282dd23f0e763324427912d19be486c82d8da920823712749d14d225a2f445ee810907063a5a840caed244e43dc8b18d57163a2c6c62b89a1247e1a1c840514f95da489c87b91631aae2c7458d8b2d229e33b47498aed244e43dc58e8b1f0bbe191467e91ac9d273a4c62b89a1247e1a1c7128a0c9d27458c6ab8e9321ca2cb48a78ced1a7e45948b18d571d264394596914f19da213c87380e115da489c6ab918b23062de456990431cba02cc66f91131b5e48fc72b8e5306f21fac76550e7a1ce3a528b2c4fd225a337c537907717ce463c7f88c5107fe319c1d08aa117c23ca449f90e795da489c6ab917d231e1e6c4de8cb29d2b2bb45ba8a6f1e2e337c8c490329fe343dc7f88c8723a93a4e5969163229e33b487b8d571a7e2c8458d893b17d639f4749918f093641dc3cd8ce31d2a337c6278bc5184a44b48a6838317a23a5a8a7caed244e43dc8b18d571a7e2c8458f8b1b0f1248ac8a78687247e26848738aed244e43dc8b291631aae2bb4913914f0d0e48fc4d0922b0f1243dc69f8b75163e2c6c4fe81d11922417c8018c871bee43945fb873b1b22463c90d91af19bd459675791631aae453c343923f134248ac3c48d3f16ea2fac872916504ea47bc87b91f6a3df463c90d8cdf225a462407090331e2e1e5c8f780a5235945968b18d5717d643945d48aed244e453c343923f134248ac87b8d3f16ea2b5458f8b1b1bee459439d891b1bfa2acc6428cdf1f5e406478b920b100a0cd47998d651e4641c2873cfed1d263ddc24d8df715461cec680918f14fe486c66f912d190a213c8728e4919c60424379914ca3df1ebc2da8e56990b2bb45ba91afa25a4624070903324163c5a8a7d22b15da489c3c490f722c6355c69f8b1f1636283436e89fd002607446d98c891922400c6498c870b4637dc8b28bf71f822a8c6fe8c571b2242ac8c7914f14fe486c8d68cdf111644b44278699199148ae3c48aed244e43dc5f390030fea27f49154e7da1ee24ec5f58d00a1d72bb49138a6f20ee1fd46ca90eb23a9458e67f8d731abe213c5f68b9107be33c458f8a7b22c639f460b8aed21ee489c8d78aed244e43dc8b18b7515aa452c6af8999163e2c6c6428aed244e43dc60b8e7d22c629ec67f8d7316ea2b548a58d5f109e2fb45c883df19e22c7c58d91ef21ce1e246a98df70df209d43a88cc31906475c7498eaf141a2fdc2a683470d0e3efc58b8c5714ea38f46648fdf0f5e28928f7caed244e458c5ba8ad52296)))) (q (q (ReplayFast.packedGroup 6 0x3b2a7edca471fb52ebe5748bae95bb2b747de4c4595ba3112624ca87189128e65af85c499ff33fc2e24a8195461cec48d8405134229ec1e68f61137a33225c0c5091701337619d8cdca3bf31548ef4a15984628526e9c7a71ba53a8e53d8ea2a10f29ec8434db794f236da6f4cc371bd1419e3409066944f2a045134bfd94522ff283ecc0920f942c653b90b0a0d341a46a44d3b9a7628e45094fbb96b63eea90dcb5b1fb5483e9078ecca263198c6824b3198ae396a5b7cc7b16de1712841caa1210536a656f8da8a3cf479c596cb2d17da2cc4898921b209e458c755854d068e36b460b90f717ce1b9c80390029d57486c82787f522622cc45f68b2d182e43dc5f38eab1ad643644fe85e3200d458e8b1913116be355c8168cdf1f123192803c2b5200e3c3a827d04f2262458c6858d430e162d7c6ab918b226645e464c504fa09e029490d87f5163a2c7c7d48d8b1a3a1b746d68c892039486e898902d19be458c5af8d57209e486c8c791d5001a36cc8d69131205a337c8b18d0b1a862dd456a8faf1e2e44cc5af8d572436463c6058b7923aa0034697913d22c644c46858c6d16be355c5648eb51ace376c76881f90b72329c66a8259196e153461a902d19be486c8c791d5001a36cc6438b7515aa3ebc78b904f1a8644cc7d48eaf0d0e28bc91f90ef225944f6585923f22ee44f47df8c5701c248743f483b3211946b68d690f720fd44b689e837521193ad62a6887922c644c45af902d19be355c90d918f23aa00347098b1d163e3ad2846d1632262342c6a1896d211944c6898904e9637156451d518d93f233cc7354e73876639ca80ccbd1032a3432898d13118222dea898d1312032337c8c68d3f163644b40708613215a302c8bf91d51b7e003436a89f906ee34bc65e8e131e1633cc8d090af2226355c67f8d510b7207e47688ddb15da3d2c31783bb20a93d2e5ae81e721a23efc5c6887907323aec59e8f4b23062cc45ff8c2516523fc28c1ce6b1cda313c4468f472266106c8c18b911f8a3e9465a8867045e31747288c4d0a4a28cc29a8218a0ab44cc20d85b51cad444e8898b1b231e302c82a8d3f225a44cc8bb841b01c2460c8cb821918ae25b446490d11f7e34b45c65019a26244cc6538cd516ea2b547d7901914de3c5c6bc8c6521022b246af8cff181645fc8ea8ddb01c248fc0068ed122ee34bc70981f9227a16e48d091ad12da2324684913318ae079c90e840716b934268688fbf196e34b661a8d2c96372de45ba8b21857205ac85ed20f1e2d28e678b8a3f241f2bb4819505596ea41545648ddb1da207e42dc8d50a26344c469f920f01c228e485e913316422c6c68485a30e0e36cc65e8c81240e315c2ac81e723d2486c66f8dbf03de45348988a39217a44cc68485a31b6632f4903855918ae079c8f4921b19be36fc0f7870719020f9c69f920f01c22dd45908b1b19fe2d742da8e571c7e313c20384830a4a3c5c6d191a919c640cc43590791e9545366ab914d0b6a395c62784831b4603e467151e99a7e483c0708b7515aa452c8998b9107be33c4856918f1b2a337c6ab81f91f5e33fc6828f1716ba45dc203921d227934266848cdf226228e485e91e91a7e483c22b8999169642b46618c83240e33a48c48d510b7207e467f8d7314ee2d2c66190d1171a42c48998b9107be33c42c288a719d23dcc6798fa90d0e34140f78d611aa216e40fc8ed119fe2cc453b8b4b1906330c8998b9107be0a246c29159171a42c40118b5d182633647df86f30a9a344c7578a2f223d358678a8c6b1ac235cc6358a77171a42c40ca8b5d182630844008e0d1cd935860ca8b5d182642d28c4cfa90d0e46246098fbf0a9a43dc75751899aae48fc69f918907764532684d131147242f48f48d3f241e1dcc070913317220f7c6788b7518e62b547d7921b1e2e463c6ab8cff229635cc6ca81f91da234243438c7d1ac134266829177235244f4684896d1192190c5a58c831eaa3abc58a8e190b0a08148e0828900c612b483c8cb522b23a7c2108fcaa38344cc0f78b9107be3c5463581431c9a314c75c8e8910d6313c8e08d129a5b0dd477650d1980a43425a5c2f51c323af459e82891dc547a65c883df19e22dd456a8c570ab2079c8c48d051b7e07e466f921b1b2a452a85ecb9107be2dd456a8d53215e3b4466f914b03f2486c6ca50af97220f7c6a990aea31334fc90780e122662dd46398ad515da46248bb91a9217a44cc0f7920b18aa368c8f490ad169643dc69651e9a266460c8a68407222647a28c4cb7916ea2b5478b8faf2066337c52b9203231146a689981ef23062de451f8a5714aa296c8d48218a41f2dd456a912d23a6483a8f4d21d043144c68ea800d06ee321c6ad8e131e8e22f48d0913123d216e40fc8ed11bb62e441ef8cf122fe341489991d5001a384c8d08d5303de321c45e8cbd1b66302c8c18b75051235f475e8b1518ae079c7578c2d24062b245428a451512405c82a92191a8a3b546b191e721be3e7c76952198ee6486410c51319dc62bb48985203a26607bc6ab8d5f01c21dcc45785b51c9a480c72b51e9a3aa1b541bb8f47190e22f40068e1323422bb4898913322fe47a491f91ad03de423c4fc8f71197a31545ba8ad5149643dc6fe8ca114360a2475e8c5703ce45ec69f913318a203e4694891b24162e8c51a8805066a) (ReplayFast.packedGroup 6 0x336e6c58ca91b2a336c6828cd5171e284c2038483180a378451e8d130fea39e45ac817a9ecb42246a1913307be33fc2418d13185221ac5ed8cd31682402c36a91d497b72f6c0d98bac9427422439d8a131eca28a46cb8fbb0a4a289a7b0cd4316da3b4471a4f31a1122a8c1eb85e71c7a023c7c98f310c55394e62191170bce42245518e3d011e3e4c7c88f8d1f3236e473a8de71e022f741fc8a6114b63ac4750514fa1122a8c88b83d709fa34fc80e8d930bce38f4315913307be33c467b85b91aa2337c5ad901714963aac79e89530c4a0bcc717501d9a86445c8448aa3187a304c6108b6d22660f7c6788cf70b72354466f8faf1d9a2d6c80e911721122a8c61e91871842350c88b8b6d18262944735914f1da238d280ecd99203a39ac7368c4f0f32394c71a8f891da234147658b670e76134c6e78f611cad3dae5ad901701fa3daa729cc211b3240747358c4f222e4224551913307be33c46c18d050e7614946e7808f1f1e394a80ec0071ab614a46a1913307be33c45b68b5919aa47546544f6b811a3cf2528cc1322660f7c6788d4316da1b9400385291a5e356c5ac8cd5195234d41cc8fc8a29f4224551913307be350c67f8c4f0972163434a91e71a262d9c28285df1d4612dc07a8f99229d461e6a19186944f3d948448a2b16b6405c5628a271e7a29447b54b73982a308473580071ab6386a61ec1131879336e5968cda99532cb4654503f965a40fa8eecb2d23b9433659690cca1872cb486150b7965a42da7bacb2d1ee9285e5968a16a3cf2dcc8f35073a0e6479a67bcb2d19ed3b7e5968ede9e272cb47894f87965a3e1a59acb2d16693b5e5968ed699a7334c8f34be3965a2f8a67acb2d19e93c365968f0c9a3b2cb45448a83203e285a84ccb2d213134e65968d389b172cb46e34d239a46479a7d4ccd522f12c7e5a2900a994b464c6224baf975e3c428c3c6bb15592e866a1881f1559396643d8e58988f161484f4d658fae3e4c0a4901717a236e474b8bd905e635927b0cf6100b130be6178b769b0f2d1430d8d8699632fbc6584f978f2a0e647cb8eba9b33350c4eb8aac9c470a2485c8d7b1d7532c636a8cb115d32b945748f109e633cc45e59017006e10dc73a8bb317b234f46b24f9b953e2f6c71e8e751f26023a6c8cf770ddd4226596913307be33c46a18b6d2112486c66d90b7001a302c6c85089965a350c5b690890dce2bc45778f0ca1132cb46c1913307be33c48448d051f42350c5b68cf70b72354466f8faf1d9a3e6c8688af115de486c7118a111e1a3b5c57a917902921f5c4fe8cd51e623e346cc8cb721ea372462389a517423c5a711cb2d1a8634fc7118d0b1a2a2db490d8c731f5a335489983df19e233dc2dc8af115de3c3437390b121a232da623cf9b1a863f045fc8e27155932665968c98a2f3350c5b68fad18e6486a6e4cb2d1a8644cc1ef8cf119ee16e46a88cdf16da11d457a4d998d0e2b84710854d19753d5e5968d4316da2bbc5788f569f37350c0138aaca2cf0ae488d4d83965a350c5b68acf195640fc8115089965a479c53b8d4316da44cc1ef8cf119ee16e46a88cdf1f5e3b3467f8d3f09fa2bc45778aed243642dc5088f751e1a2bd48448c7306be168c00988a70dce221c7d08fad1b06342c59f91671c46315c8188d9323d63f440a483090fae3da47cd8f930146366459684fd1a862db45788aef1e1a1b9c69f921b18e63eb489983df19e233dc2dc8d831a16459c53b8d5119be2bd44438e23206247ac7e883091b9242247d08ed11eea229c8bc82d72326354a6ccd0f51b3244cc1ef8cf11f422b8c6218c4720fe461a623d1e71a86342c5768cff16e60fac3c48d9f188e3f8a6cccd99202e0ae43178e471cd23a5c55d8ca49b332dcc3c48d9f213a3f8a6c1cb2d1a862db489983df19e233dc2dc8d5119be2bd45788a1115de3ebc7668d3f1a2a360c59689a11a8634fc68a913307be33c45b690891f422b8c7688af115de3dd40098d9906123e6458e87af20fe354a6cccb2d22660f7c6788d4316da42247d08ae319ee16e46a88cdf15ea2bc45778f0d0dce3dd40098faf1bf636648c54d83a1ea11d46c1834122f12c764de8cb2a2f32cb46a18b6d22660f7c6788cf70b72354466f8af5025611d47194e23965a44cc1ef8cf11a862db48448fa115c62bc45778f75182e2cfc4538d431c461acc5568bef1db132665788aef1ead44ce6a190171bb934ee7d78d3aa3173c5c90d4f89947e2bd26d8cb47155a35cc6d88b5c99a331b45458cd098cb2cb467b502d95a243d46384d579a1628e46368c7a9c6b2cb469c914b1c692ab655691e695672acc6b78d3e95eb2b2c90d4af795ee2bd481150d99596486a86bd1e7165e28e486b4d6b965a42da803d21b165a31cc7d68cd5196e046c6d590b70dc943de66f8faf1e2e486a818d1e71a8633fc2848a8b19a530be6178fac956b2eec55a8fd09d57350c5b68a3f1d552d6e5968d43202e37741ef8cf116da40c45ad4a1585f62852755cacb14252ab667f90d6a22f2d1c6a38d3e95572aac5569116a2c72cf470c503d96ba40f46ee504fa3ce2cac6698cd118da33fa8d2ca43234947f652591fc9b03151c7584b7b98222dea61ecc3d18b63602838caab20e13d6e5f58b3d1eb52c9e57183ff164d467662a919c9b9f29ec62d8dcea37729dc8dd4ecb9ada)) (q (ReplayFast.packedGroup 6 0x42245ad90171c6a3b2c6098d3b1da20bb46fd886f035e052479f8ac11a8e3cb46298e531e4644cc8af922c98a7314c5c08c2519a6344c4fd8ba320e148b61ef8cf1189e12e437988011a0a34846898b6723ba2e8c4208bcf1bf621bc9164a499a862e045564a6b94d629248448309237a3722524cb5b1d56394c80b8f2b1a862c74685913307be33c467b85b91aa22db46fd8c6321ed37265248dc894d7350c58e8d0b20622d6c7558e53202e3cac5b6913307be33c467b85b91aa2337c7d78ecd1c6a3b2c6098a6b1826350c5b68e351da22c7468590311ca634fc84484fd097241ac25c8c13206242d2835cd6f18ce2a9c6b58e6b0dca32f47614a6b9a0a29ac85a8c4f05f634ec6fd90d320d529ae6098d4316da38d47688b1d1a16394c7918d3f211213f46b78c67154e35ac629915f9a862db471a8ed122660f7c6788cf70b72354466f9089189e0bec3798d3b1a262e8c8af4c53a06239ac3728cbd05123af2755d13307be33c467b85b91aa2337c755506189fa34fc6c98e532112405c57b814906121f5c7b48f2f1f1a3e447c99061154e3cb4089859305e63c0c62984fd1a8634fc8448aa718ce33fc72990171e5a164c0898a6b23ce2c746858a7716da44cc1ef8cf119ee16e46a88cdf1f5e3b345ad8d231ca6405c79682f30b26044c7b28bd114ee0fe45308a6514b6078c54a8c5f1cea379c5ee8eb11d41348e7958d2309fa350c69f9089154e319c67f8aa519a6309c5388ba522660f7c62a847110d62e7c8458d829a4738d47658ed10766348c0f18a53185a25b42c282051aa63c1c644860515b9418657b8f6909fa350c69f8d9319fe479c58e8d0b1ca642248308d4319fe479c58e8d0b16da44cc1ef8cf115663d9459e8e351a0a2e8470c8c9905e9418688b8d4720c234cc6288c4907762f6c6b28cd3189e2cec1448a36989331446c1913307be33c47688d051a260f446244add95ba2d9277dcadf141931265d08ec3197a168c7424ec385123af26aecf211e4635742808c491d85294e59e8f3d14a5315659e900b0b0a3cf4529cd4315592bde27e8d3f1b262f447298a7721122d6c80b8af720323f544438f2d1e562a9c5ec8a531e512c767298a7722660f7c6788cf70b72354466f8d3f21122d6c80b84fd15462c742e08f991ed231546c98af72032221c7968bd91df617f47558f2a98ab360c7688d99182642245518e531a8644cc1ef8cf119ee16e46a88cdf1a7e2db427e8c551a0a268480e913307be33c4729908915462c742e08f6914ee350c67b85b91aa2337c5b68ab51a8634fc5588d6f1b063b445b6913307be33c467b85b91b3242c4844843f1a261bcc8034ab59e522ad444390d8a03b319c80e8bcf1eae34ea6e4cd4316da44cc1ef8cf119ee16e46a88cdf1f5e462a524cd9918263d5e77b8f57000d2c766a18d3f163a44cc1ef8cf119fe13f45248c570d02364c5458cd3184637246828d8298ab37246b5d13307be34fc84484fd178a30946108d1318ce10fc7944c2fa2660f7c6788dc91a0a360a6e4cc13097239ac7ab8006949342245518a77137a38f2729ca771a8634fc844893f1ca6342c5518d151492315c4de8e3c949313146a18d3f1ca6342c68a90b114922db489983df19e233dc2dc8d5119be3ebc67f8dc91bf6459c61791e72316350c5b68ef71ad61b926e4cd4322660f7c6788cf70b72354466f8b6d21b13bde17d8d431cd6308c5564a499a8644cc1ef8cf119ee16e46a88cdf098a29dc5b68af7110e4362617d13307be33c467b85b91a862db460a8c09185d394e6a1913307be33c467b85b91aa2337c2628b6d1ca637ec86c4e539a8633fc7298a4923ce44cc1ef8cf119ee16e46a884c514ee2db477b888715ee318c87b4ef79a8644cc1ef8cf119ee16e46a88cdf16da2bd2524d13307be33c467b85b91aa2337c5258eab098a29dc69f908916b6405c88691671faa3f4c5248bbb02263bda729c4c51a8644cc1ef8cf119ee16e46a88cdf19fe34fc5b68e53149637246a1913307be33c467b85b91aa216042628a7716da3154027888715ee304c87b8ce71559394e8f3910d22ce2bd257bcd3f09fa364c8f58c6899cf0bec5c04c63982a0bec6a18b8115592c7669f90890e76268468a8b1c9f37303c85c4a379d7e32f42d18e849e7b0d5470c506594f641927b2cab31a8633fc5458cd3184e2d047b28d4319fe18bc8f3848322660f7c6c18ed11a2621ac5b690b71ff53d965598d4319fe2a2c6698b41184e30641dd8c5f1f52302c65891d49ce71fac7394bdb954a2f6a62fcc5f1a7e40648f58d649f5344cc1ef8cf119523ea266dce97157a396a798cc2910d6402a61ecd43222e422467f8d3f09fa2a8c1eb8c3d203a364c2f38e3d011e3e4c8a791e71e62336c7b28d43222e13f469f901d1b263cc467f914f23ce422455183d70bce38f40478f93187a44cc1ef8cf119ee16e479e8a3705e63e6c73a8cd317ba2d04689886b18c632a465b8e75178a402c36a8ce698c7350c5b68cd51f5a318c6398af69e7b445c27e8d3f203a364c8a7908915460f5c2f38e3d0c5644cc1ef8cf119ee16e46a88cdf16b6405c7558f3d12a60bcc7294f659da2360a66dd06721122a8c6a1911707ae179c71e85c10c5644cc1ef8cf119ee2db47b08cdb21122a8c88b83d70bce38f449f913307be33c47b28d051b05) (q (ReplayFast.packedGroup 6 0x4224551913307be350c67f91d50daa3d84528900b1e62309c6898cd305562eb28c6d18d18ce30f45dd8bc31772475436a8f6114a23cc46898d5d13f6334c6e4cc27196146365ec8f2894a3350c5a08aac9e57350c67f8e6123ce2acc8ea8c87117a3a12559d0611f5133ae89983df19e2315c4d08ceb1cd5407e6a18cff1cc2479c830913307be33c469f84fd203e2acc2f38d9318423cac62b89a11826482c6c58d05097229447354f2b89fa350c69f901f0bce364c55f8ab319fe39848f38a7b21122a8c795873b1992023c7c7918d1a8e3bda795d01f09fa350c69f85e71b2633fc73091e720c22a2c6708fa8a417304c610913307be33c46a18b6d19c239ac25c8d051c693bde844873b14f630f45e18c211a862db489983df19e233dc2dc8d5119be366477b8e6b0de638d469d8ed12416344a6a3cab314f630f45e18d46a31b41847d44a8b9b322acc53d8c3d1786308489983df19e2350c5b68e6b0972341471a4ce1800e356c6704d47800e356c6fc501fa03e405c6a18f2d1a7e351c67f8e6123ce4184545918d19a528b66ad8f9aa31b13f469f86b71b26308c6098d9922660f7c6788d4316da38d47d48d051f3612e48c6509789721bcc84b501f89fa350c69f90171e5a1adc6c98ab91a8e33fc73091e714f6422439d89a1137a369c315808f1f1e304c80f515f984630fc8af8d9920253aae7558d4316da44cc1ef8cf119ee16e46a88cdf1f5e3b348448b5b202e28b45158f2b1d9637240d782ed0fd60ecc7ca501f9e3e3c74791908916b63464739901f1a2216d471f4e73a0c23aac6a18b6d22660f7c6788cf70b72354466f8faf1d9a33fc8448b5b036614946698ecb22be308c7d48e731f36366462e89f919e63a42730d0171cc214141d08f2c9cc342242ef8a7b15463aac69f8b5b202e13f4730865f12fa319c7968f2b1d460f5c4a986250b823e6478082cd1f22268461e91791eca41842fa8c371d4d3e4653d90890bbe398480b865f1e5a2d6c755897d1e560f5c5518ea30c4a3e644a98f01059a13f469f8c671f2203f4734914f16b63aac80b908912fa3cac07e8a7b0bbe197c79683d715463a8c315808f1f1e3cbc5db8bb50cfa377c3db8bf0a29f2a4c8a74f9194f642242ef8b5b1d56405c730897d1e562a8c6a1865f1e5a3a8c2e083d70c56023c7c78f2f0c4a3e644a98f0118ba0b347c884fd1a7e319c25b906116da44cc1ef8cf119ee16e46a88cdf1f5e360c7688d051a2630a47d4918b181a22ac5348c3d176e2ed46ef8e3709fa34fc8448e610cbe319c80b8f2d0bbe2a8c75184b722660f7c68990611f52023c7c9874b1d4a22ac8c38b729d4b419c6c94e378f6e42242ef8a7b1c6e39a40a88ea50d02256461e4e3781b2076471b517981fa25047344a69a0c234fc27e8c570d02364c5288e909e5f3cbc4a990611d56350c5b6913307be33c467b85b91aa2337c7d78ecd21122d6c5348a2b08f238d47658fa922f20bb466a81e3143a287c4f28bf1196e3dac3a5901b1a7639446474e61a02e3aac5ad8e6114963caa730d0890bbe2a8c80b8e611e5a3a8c7cc82cd0c563cdc79783d71e3e3c7453d8b5b12a618947228f0114ae2a7454d8e4d03c6344468c8a69047d398684485df14f62a8c4de8e4b1f320b347308e47189e42242ef8aa314f63ca44de8e4b1f320b3427e8d431a7e2f646c98bc5156235bc8308b6d2266391c78d83491c6a3ea47688c7516cd3c6e84485df154629ec7948bdf137a392c7cc82cd011e3e443158be117b23c745ad8f1b1c8e3cdc755908505660c647228f6b1d493c6e6888d191e35398680b8eab16b6292c7954e479c8e296c7304f1b9e3e3c6c11f901f14563f82830cd431a7e422453b9061221a48ec18491eb1ca63aac5ad90171a2a3da405187d71f1a469457b90311a8634fc830910d1ca63c7c78e8cff21122d6c80b82b91dfa418415c88870146469457b90311a7e4434559909b0c4a2cf462785931e0631746d586e5197a386277ecf2d1dfa2eec5df8bc517be334c59d8e5f056629846888c6315ee41846a1913307be33c467b85b91aa2337c5b690890836129c7328e2f1c6a44c469d4c639c8e313c6318c3f1826404a631cd19203d397e8d28d3f20c2443472f8c4f1c5d34565258f2aa3d73e6468589bd1bb148ee69f9061221a394c7558b5b202e459c5258f2a9c5f2bdc6098b80a34b2bdc8188d3f20c244347298eab21122d6c80b84fd18a2197c3fc897d18ce3cb47958b3d2446044c3129167057246942c285290292313c6d58c5d1c5e316475d4af79a7e41848868e531d5642245ad901709fa364c57b8f6914963cac443923b0cbe3cb431291eaa477418469f910d09fa364c7558af7110e3da4729923b0c4a47ae2c982f31e0548ee69f9089202e445c91d8f2ca0c3292c6a18cff23ce394c755913307be33c467b85b91aa234fc5b6908916b6405c795906123d634546858c631e42294c91690f71bf646f41844a539a8634fc8f58d151a1640c427e8a531a8634fc8f58d151a1640c45588d6f240a0a2475e4a5398ce30846098e6b0dca32f452950619d56350c67f91e720c244cc5ad8eab1ca6405c7958a6b1a862c746858c63245a304c6a18b1d1492342a790cd431a7e47ac68a8d0b18c6221c7298f211e463aac5b6913307be33c467b85b91aa2337c7d78ecd19fe) (ReplayFast.packedGroup 6 0x2d1c63590191b2a34f45c78dc515c635a26b7d08318dd37166028b33160a2cbc3738731161637148684f8396322ddc5818b33160a2c1c5978c0b1f0600346b78ee1168a2b8c78786e70e622ae26b7c4f11b813f9e5848b33160a09447f34b77a1ae2db45ae8d4313322e0c1ef8cf11ae62c245998b0516ee31bc5a38c6b203235bc5518fa11a72362c3408d3d18162e3c1288f8304d21abc7f34d6f96da350c42790869fcf381c70580b71fcd3e0e6058b33160a2cbc6978f8315733efc69a8dc496ef2db46a1884f2105458e1448e8f001a32f475e503f98ae313c74b502396da35cc5a38c6b1a86213c53a8b3d21ae177c7514cab95da3eaa5f6cbed1db1390e51488ef1c852b3e5678cab207e408a71dc78d1c7529667ea8a591fa1486e6e68a10963f0ffc58f4fad9f5a31cc90d518184a246026a5cb371961365e51482551b2d38e6514878d1c71431e84489991bf5349663d8d25218e352c6354da79812046c7364d3d85e60e0c33a8037179634f45d98e74a26726f453d9133109e369a56dcadb15ae3c3a818c6e5197a334459d85091c3140f681e8d3e9d1f13c47e34da799ea369c50b4aeb95d62b947474b7f99e20f7c69f9133189e0cbc40084850486139c6958b7f19a237745ae9031156247cc5558d5722c644cc1c18d3f16fe37745ae8bdd1f5247cc6ab8b3b170635641aa8b77157235bc8568cdf17062f4c69d4d6f9ade2e8c89b8c3f22960d5459d8bdd07060eec72d8c5d05123aec2c282051f6632d45fc8f96a29733d46ca914b243535be8568cdf170634ea5bbcbdd22660e0c5c18b8b17862f2c5e98f9716ee0a247d68ebb19aa081465b80a9196940c66958cf107be313c69f8b7f18f62dbc863903106aa39828b1cb3b06aa302c7114fa997a2008c5c54e619682309c8b08f050b0a38628b0cb411f624582818d13307062aac5588d571a7e2dfc6ee8d2516ba419c6354b7f96fe2e8c8654aada26637745b791f316b9307e61f80791a56120c70f4fb1984e11c48054ffd968207dc7fe8fb108e2307a81cc4f90a0a32ca555cd3f155637745b790391ae533466688aac9b271aec6688aac95f342244cc8af8a113350c8448d0b1b2640c469f8e61197a3ea48b18ba11add39867d4800d1b26304c6fc506185123af27d4d0611f512e866a190891a16364c60990311c462cec5564f658f4e14845b44d839cb62a6c72a4d9389fa350c69f8d931b06422468590611f5234fc6b78c0b1eca2cec1aa8e229ecb350c5564c1f90d6307a88bcaff1e1e1b547e34c679f6a229a6c1cd8318ce350c8448d0b222e3d9489983df19e234145d08e6122c60bd46ad8df898cf41846058fa89cc341847d450899a7e422427e8aa31cc224fc63391172416350c63391171cc224fc8448aa322660f7c6788cff1842304c6178dcf0bbe1cec8f38a8b1a0a220425c8e6b20c233847d44a8b9a8633fc8448c67222e2a8c730893f185e373c2ef91e70e7641845458d8aa417364c3409064985f319c6098c211a86445c67f8c2f0a0a479c9058ceb1b0530be4d08c5718ce30846a1911707ae398449f8a7b211233fc6ec8c2f23cd482e8308ce11f51319e730893f14f642246a18cff1a7e13f4633920b0d6e1a0480f520b9b26482c6c1913307be3b4469f8d6f1cc224fc53d908915464184559913307be33c47c78d05230e12e46a192011a7e35bc45084b91f1622f47445201955a308c6098e6a9567354c44586f91992304c55980071f52356c7cd520ba3ce177c4de8dc29567350c5598cea9f1f4224730893f14f62a8c39d89a1137a3322559cc231559407e730893f14f6422455189bd1c7939868448aa31a8633fc69f84fd1cc2479c80f8ab31f1e315c4d086811b26482c6b78c672402360c27e8d3f0d02364c4d0908915463b446b58d989f1f3e3c27e8d431a7e3c7c80b8f2d231a364c67f8e6123ce2a2c5595201887e4802545cce115153e3e80f9089154629ec80b8d431e3e3cb41eb8e3d011e3e3c27e8d3f18ce46346c98cff1cc2479c5598d471ded3c7e55984fd1a8634fc8c68d93181e33fc73091e7203e3c7c78e8f2314f642245518b5b156235bc7948bc517c22aec5ef8cd3137a38f4315808f1f1e366439d8eab1ce62d0c8af84e11a2216d471f4e739a7e2ac46b790891ce61012794cd431a7e2ac46b784fd231a364c67f8e6123ce2acc80f9089154644cc1ef8b6d1e52314421f8c3d175a06cc71a90971da23e6c6b58f92987b4224551901f1e5230f4315843f1a8634fc5588d6f156613f48c68d93181e33fc73091e71e46334c4de8c23145a3144607913307be422439d90971f3627e46438cf3117a37d45a98ec4945b28b47398d4319fe39848f384fd1a7e46346c9808f1d563e3c78f8f1d21122a8c5ad8d190b8634442da8e3e945b13f46a18d3f231a364c67f8cd318464224551901f1e5210fc6288ab11ade2acc6078e6123ce44cc1ef90971f2642e26cccc0f22660f7c84b8d991cd628b40034f93981e27e46438cf3117a37d45a98e8a987b407c53d9089154626f471e518da03e422455190871a8633fc73091e715662c6480f8a7b21122a8c89983df1a7e13f48c68d4319fe39848f38ab314f634fc27e8c3d18a2422421f808f1f26350c67f8e6123ce407c89983df1e56313c6dc8f611a26090c0658b66987b319c61e8bbb18a2))))) (q (q (q (ReplayFast.packedGroup 6 0x390c6978bf51ade2db45ae8d43070640ac5818b05160e2b7c6d68f851e2e2cf45e98093235631ba721d02d1ae229e4095878d17ce390c719880f1bf22dac7d14ccb801a475284eccbd15da35bc58c8b03160e3e1475f8aff213a0a243ca8fc706ee321c7a388bd1fc541a666a8bf516da2d746a1899914ee2f4452c90a49c772e0c1ef8cf11b1638ec7d0906920e643a66b78b3f16062c1c60b8ae30f1243a46658f591e8a0bd465250699b162e0c1ef8cf11c763e8466a8ecf1d9a41a48168a791ade2cfc6c58ed119aa2db46a1870b17060f7c678902b18e62c0c5838cab182e2b8c3c68f5905ea44544ad880f1aa634142ac909e9c7733547678ecd20d240b45b68d430e1640ac6398a291c763bb466a8ecf1d9a41a48168a7916da350c385902b18e632ac0958e3916da35bc6b98d8b170a365468c8b5718d62aa46378b3d18ae402a71cce3920e53bb666a8ecf1d9a41a48168a79170a36546c58d6f16da2e0c1ef8cf1205631cc655812b1dda3b0c6828c6f0ab22cf48054e3ba0e623bc71d8caaa0170ad48058e1896af2db45ae8d43168e31bc63c8b5720e541a65c28d951b1633545b68b5d17060f7c6788d731a8641a466a902b18e632ac6c58b8307be33c466a8b6d1ae62d1c6358d6f167a30645c28d951d9e2fd45ae8d43070640ac5818b05160e2b7c76c8c931b5a3c5c90f8b6d16ba2f4c5fa8d430706088c5c183df19e21a1c68283bb080e3a5c5df8da4a43f3f0c65d8c0518ae15645c7921f1a0941a66378aa918d641a456f8c171ade2c0c5838b3f1eb20bd46cf50699f4231e48398b571d85448e5ec912297eb2db45fa8ca31a723b448348b8307be33c46548b5d1ae635245a38c6b11fa41cc55f8ac3157a35bc59e8b850b72350c1c1867516662c146d48cb71796302c7a98d891a0a3dcc68783bb1f9a00dc77a8ded16d231042da815b176630c46a98b6719b60f1c6278e809937302c6fc4bf597ea33545b68b5d1ae635245a38c6b11fa41cc6b7902b18e6326c5768faa99372d1c52682b523aa00341bb8c87197a3d1c45e8c9b1fc536a66b78d49167a2d1c6018d891bfe3dcc7f34f53981634d46498d8897eb33547678ecd16da35cc6a48b4718d62afc55e90691ade2e0c1ef8cf11a8640ac6398b051b162fd47d08f5318ae32ac2ac8d0522c6322c8bb8da91e2e29e491a902c9b533b345b68d430e1640ac5829177158a3c5c6d4902c9ea72db45ae8d731a922d1c63588fd20e635bc59e82b5201638628b1c7eb07663bd2805cb0505ea1614661900b17f23efa5facb271a932db45ae8c6f13a641cc6b98aa918d641a46b78b8516062c145838d4918ae2fd46a48c571ade2db46378d731552458c6354bf59b1636545ab8b3f1c320bd46618fbf17ea2b8c7ac4b5796da2e6c7688c571ade2d746a1870b17060f7c6788b051f420a245ab85a30776341475e82f5040a330c7a98cbb0d0e40b45fe8d53114236742408d7a96af32f475e4d4996da31bc6a48b5d13a641cc6b98aa918d62f646b78b8307be33c46a18b850b722c245828b0705122d5c2788aed1f8e00341bb8c87197a3dec7be88bd0b923afc75e8b150ab2302c5e68f6f1ae2029454e8cd5194632e469c8ed11a0a354c2da88af086e3d3254ecd6f1d7a15645768b6d16ba350c33a822317060f7c8158c731d9e32ac78b8a9d17a634e48788b8f1a42374c6d28c4f058a477c6894b5796da31bc6a48b5d13a641cc8348b8307be33c45c28d8b1952365466a8ec29e9b00dc77a4ec39d9e35bc5b68d73155231ac1448b5d17b240ac6398cab1d8632f42d18b6d1ae62aa463582f5190608145cd8ed11a3235bc1448b8307be3d345ab84811b3a354c667902d15be3aba7a6cf5319063d348158c7319563b3c7688d6f05122db45ae8d4301c22e0c1ef8cf1160a2c1c2e48d7b246a029477d8f171aa61a1c682840722ee48746454ec3973635bc5c183df19e22a748168a7902563bb468285591d853bb65148b6d1a861c2c12a8e30953b35bc5b68b5d1a860e0c5c183df19e240ac58292351d7a3c5c2ac8bd31a0a101c8bb8e5b19162a6c54e82ed035e3bb2667cb6d1a861c2c5fe4d7b95da2cb456c4d4996da2d744e990731ae62aa463590691ade2e0c1ef8cf116062c1c6a48b8307be33c46518ca91a72302c8958d7b2171352666a8d491ade2db46b98aa918d60a245c183df19e22c1458384f11816333c85c800d06ee321c6978cbd1ef622f469a8d9f22563e8c69c8c0b16da35cc5548c6b09e23b3c5ae902b18e62bb46558bcd21e135266c58fa122562cfc2c28c1715c63c3a5e6caed160a48d456c8b2d91422cb441e8b47179a2db45ae8bd91a92357c22b8b8307be33c46388b8515a22b345978e891d72313c628803d205e20f45848b33159a2c147a18f4519123d2465a87891f7a3adc4b28fe91fca1f4460290e0a05f0ddc102902f06ce393a817cfc7205e2d7c6cf8ebd213a2bf453a8c5d1df23b9c0118f811c2636546e38fbd17363b448958eb721ea344c4a48a291a0a095488f4afd840a35246af838316122c0c5838b2f182e2bf457f8ccb1dba3fdc5e18b311d7943c65b68d430cea088c8158b09160a3c5c8708bd3080e2e3c6e98da49adf2db45ae8b2f21ae35bc6d890f09adf2db45ae90d71a86213c6b78f8316ee2db45ae90d70d02350c4cc8d73170a) (ReplayFast.packedGroup 6 0x3e8440a8c4d1d0a12e4682917709a6322a742c5a31d0940ce7688d8b23ba2cf45e78fd09c1743a46048c1716122c0c5f38e0b1db63084770506d95f22e0c1ef8cf1205631cc5c2906d182643a2836d06d16da201c8748d4313322e142dc8a77206611d4825903308ea2db46a189991bf629dc8748b850b722fd47708f1920c640cc23a8b6d1a8626646fd90e91e3240b40f3903aa0c740b48588a5915be32dc6e89062a097435c59e90b114b232dc8318cd505f63b3c8258ecd0fea40b2836cca91b16365466a8ed117363eac57d8d1320da2db45c78b9b1a8619d41118b8307be33c42a38dd3179240b474386871b4a1e5c6824e8795be2c146cd506da0da3a1c40390e905f61fd48254e87a05a40ac6398cd51f56305c87485a3100e17b45848b030a8e41b417d8be71d0e3b6c7f58c211dc207fc7444afb982e43a45848b0315f52fd661082b517e93c6687486e5100e17b478c82fb17ce3a1c7f5888d03ce36aa819cb6d21d21b9440385ed1a8626648158c73170a16e47d59033241e335465b90b1167a435c0f3903b205a16fc78b82fb17ce3a1c6d58de91fd622347704b3d96da35cc0f28819208d40ee56f8c1716da2c0c5828b071f7e1b9c6618f0f20762c9c59f8c6f03ca435a81dc2f520762cf48308ee0a0772db46b98b2f21ae3fd440c903a95f343a46098c1721d2168c40385ed16122c0c57c82fb17ce3b6c7438c211dc2382c7f581ff1d112be65b68d430cea088c8158c73170a2be466a8ecf1f563c5c8638d951d6240ac6398af919aa3eac7678f17218e362c7688b6d182e09a48748d4304462e0c1ef8b0916062c1470386a31dc2308476d8beb1a2637d461c82d916ce20544208dd69d632e3c5e485211ba63ac2705c2691c7537d68748e070d463b8461086e50bda012457388011be9381e13485ed21d22c245828e0695f309a42f690e917060f7c6788b850b722c245828ca915f229dc65b8e0716da43a46a189991ae630ec7e986a318d63b8440c8c21056a2fd486b4e079c0e382c16c8ae697eb2cf47fd507da1d22db46a189991ae62e142dc8af914ee48bc65b8fd31876044c83e8c6aa0d32db46a18675044640ac6398fab1ba631fa71dd0e90d4641f2874d0e918a238ec8398b6d20d2328c69c8bf516ba2e0c1ef8cf11a860ad43c48c6f22463e82874d06917060f7c67890e9195235bc2638d5b193535be8348b8307be33c45b690e9195235bc71d9073194634e47688bf51ae6350c8548b8316da41a46518d391da238ec8398d6f1d0a3ae42428b67189e0f7c67890e919522fd45ae8d4307062aa432e8c6f1b722cf462b8e1905ea2df42c250a998d62d1c85590a918de3f1c00686d5197a3afc8958b15224e455a874cb6d16ba350c4cc8d7321d2406463550e996da41a45fa8b850b72350c4cc90e916da2d1c6378b5d17a235bc71d907320d2328c69c8ed117ea350c5c183df19e22c145838c691f420a243519123224e31446898c051ff230145b68b5d168e31bc5ec8e3b20e62fd46a18383160a12b466e838107ce3efc81f8e8a9ff32fac7fc8b1520063fcc03484e50e0e3e745e685c89ff331a45b68b4718de41a46518d3917060f7c6788fa11a8626645ae8bf514ee38ec8398bd114b230149078ed1224e344c8918c510d461c2c5768beb1ff22b7c8168bfd1aa63d3c5964ff9982e2c0c5838ff8a1d342c465b4c6996da2d745fa8d43133229dc6348c3b180a38ec8398d6f167e2db45a38c6f20d2328c69c8ed117ea2d746a18b8307be2c2458290e92246449c6288d131e9e42ac75c8e851d7e12b41048e1c9e9f35bc5848b050b46131c65e8f4f1d7e2d447034e3b96da41a46518d3917ea2d745c285b91a8626645c183df19e240ac5828e3b1f423f548348ca31a722e0c1ef8cf11c763e848ea8e3b20d2328c69c8b8307be33c47d08d6f1d1e003465e8da0a3ab464c8ea4fd599522f44858919f22ce29dc65b920f217a3f5460384df205a2b8491b519396da35cc6358d6f20d2328c69c8ed117ea2d746a18b8307be2e142dc800d13f232f48c98d530f0e050c7b98eff196d3dce7b98dff18063f9a8facb1916062c1c5938ae31f0a00347478ee09c7738ec5b68d6f20d22e0c1ef8cf123ea32a46b98d4316ba31e46378b4718d630646518d391da22fd41c18b850b722c245818c0d1c3627e46ff8f7317ce3f9c7ad8c01196e344c5e28bcb12f2396271dcb6d1ade41a45c183df19e247d46548d731a862d7463c8c6f168e31ac6518d391da22fd45c285b907062bb47b78cb7179625e471d8d1318163d6a71dcbdd1cb147d65b68d4316ba31e46378b6d16ba2f445fa8d43133235cc5a38d0d18d53fb658c8b03160e2b8c3c48f851fda00348fa506999aa41a471d8ccb20d238ec72190691c7633547678bf51ade2db45ae8d4314ea2c5459e8b3f18de2f6477c8c511a022fac5f38b6d1ae62aa46358bd9156240ac78b8bd31d9a2e0c1ef8c7316062c1c59790890706266433a82231b6a2f645e9908907060b145c54db59a263b446da8d39154e328c77c8cd518a232ac5268dfb182e362c7478f6f001a321c5c78cbd117a374c2908d81205a2b7c7c28ea905123af481f8e849c87390c84e800c9c8741a48ea8e3a999741cc6658c0b16da2c647678ecd1a861c2c5c183df19e240ac6398b051a5e34d47df8c571956)) (q (ReplayFast.packedGroup 6 0x2d7480c8c6a98df2d1c63750e9a1d230e46978fed1f4636cc59e8fb921ad36ce7f68db3181e30e469790e916da350c4278b8307be33c46c58f3b1f72220486b90591a093fb661c8d2f21d229ec7f64fa3987234bc8748fa31f72435a7d1cfa31b66303c61c8d2f17060f7c678902b160a268469f8b151f420d0469c8d8b1736328c8168cd51b5a3b3c8528f169f473e8c69f8c571e753e8e6d990e917060f7c6788fa311023cea6d9cc0f187234bc6d990e917060f7c6788b851e76315c7be8d8b1b2a3b445cd8fb91102435c6828b0721d230e46978c0f17060f7c6788b6d1efa3ee486b8a7b1b163cec4408d0518263b4462b8f791b66350c4278b051f86411c6198be515c22c0c83f8c6f1aa62adc7385047981e2e0c1ef8cf11efa32a48748c391a5e3ee486b904720e633547678c72960f2c541a087af205a354c570907e9efb30e469790e91efa2cf47dc90d69efb29dc79d8c57187234bc8748b6d1a86213c4cc8d731efa2f3c7e88d0d032231ac7dc8b4721ae31bc5508e3c9efb2db46a18999216229dc79d8c5718723df469790e9109e35cc5c183df170a16e48158b05160e304c7dc88811f86435c8ce8c0f16da350c427870b17060f7c6789099239e0d04682519d962a46745708dad16063c5c6378ecf15522a8466a8c6b1c7a328c65b86a318b21be469c85c923363b428cecc391ef22e0c1ef8cf1205a2f945cd8d391a0a43a427c907305f6467258acb6d1a86213c58a50a596da350c4cc8dfb21493fb67dc90d698e743a48158f1705f6467279dcc391a5e43a458290be9a7f2a8c5b68d43109e26f471e4d4f9a9e34fa581cc3916062c1c79d4c0fa1d22db46078b191872350c111902b18e62c0c5838df90daa3fb48398aed182a34e45cd8ca319aa32ac7c2902b18e62db460a8d39194633546558fed20e643a46078df90daa3c2c58c8d430e162c245818f6f200a2f9c6db8f11145e30846128b2921f53dbe60a8d39194633545768fed20e640ac7b791dd20ea41a45c74f85a05a2b7c7c28b4f20062ea45f38f6f23ba41d463f8b8e982b3fb483990e916da303c60a8df90daa2e0c1ef8cf11da23e848fa8b2720be29d459f8c6f1a26435c1d087cf22492c564de8cb2a08f2db46b985050742411a7f6cfed162a41f48748c0f1bf21b5461c8b4f20062f9c6b84fed9fda2c1c5818b1918723e1483e90e9181e37e436a8aed15fe488478a507d963230e45818b0720fa2c548748c0f182a37e464388bd06ee3d1c61c8f811efe34bc7bb8db3165e36ec83f8c45169e47f47f186f309722d1c60d8d411f723aa283ecadf1f0930568748c391a5e3ee460a90e9181e41f46fc8aed15be2c1c5818b1918723e145a78c87117a0ddc7a38adf187236cc5978d191d5241fc5a38fe2982b41cc60a90e9187234bc7dc4c15a1ae29ec60a507d987241f46b84f15a1d2303c6fc86d5190e22f458c8b03160e3c54278911721d2303c6fc86d51e2a13c464388bd1ab630e47be8f7b160a2c1c5978b4f1fea0a242e491a315b1445e88b8c391efa3dec5828b071d7242ac4508ad90b9141f68748b6d181e2c646a1870b205631cc5848b031bf21b5483e8ecf1d9a40b45148a7915da3eac5f3812b1e2238c46108db7030e3c5483990d71afa0bec58a8b4f23f941f68748c391a5e41f48748c0f1bf2356c36a8c5b16da33546518d391da243a46078b19187234bc5c183df19e22c245818b05160e2cbc68c8be71e2230846128c6f1fea344c7c2843f145e2a045858d04a0fb3ee486b4c158bbe2a8c5b68d43109e35cc7518c6b168e31bc1d08dc31522392261cd0e9001a30e460a8df920fa33547678ecd21d230e460a906d20e6201c2f68b6d1a861c2c5c183df19e240ac6398e3b1dc2312c8748c39182a201c2f687f520b9312e8168a7920ba32ac4d2878d18953b86836907316da350c4cc8d391b1646ec5c74e3ba1d230e460a826916122c0c71d8ee1182e2f9c6108edaa0fb30e4836907304d22e142dc8b6d1a8626645c183df19e22c146518ca91a7246ec917907d196e459c26f920f205a36b437390231f4238ec5708d691dc1408e5828c391b5a1b9c836907304d22c0c5838e3b1dc2305c56f90231e1d30e6836907304d22e0c1ef8cf1205630e47058ca9164241f261cc00d21d230e46078df8987340ac66a8ecf1e2e30e45c28ffb1b1636547688ba317922e3c8158ecf1e2e41b4839826921d22db46a1822317060f7c6398b09160a32ac57d90751a2604146048dd697473fec66a906d20e609a48748b6d1a86088c5c183df205631cc5c28b09160a32ac57d80fd218e362c6ca8ed11a2604145d18e65186214844208b67171d382e00690e9181e37e2604cc3110822d9a61cd06d20e62db46a18999245e467a5b3cb6705b230e27fdcc1321d141b600690e920da303c6fc506d95da41b25a2cc21168a11c47fd506d96da43a46a1899920da30247058e070d463b845fa90d714f630ec81990e920da30245b68e0b1c0e30ec6b986a318d63b845fa90d707ae29ec5828269161237d461c82d918ba350c4cc8b8320562d9c57c8b3d1fa248445e790bc95f32e0c83690e9160a09a45848c0916da382c6fa8c3905b22d9c1ef8afb1a26381c3518ee118420ad47fd8b4518ba2be46a1861319e240ac6398b851952362c6ca8cd520de3eac52a8a5b1e2e) (q (ReplayFast.packedGroup 6 0x33dc2dc8d5119be413c6688fb115962dba5e3d03d203233fc5658c7a9a1b285c2dc8d951aa2459c66f8d0d1aa2337c80c8cff159631ea686d03d1846275c5658c7b16de33fc7fe8d0d19862f1c8688cb69f63275c6098c2316862d1c5a28fb11b9234bc8684b7f9aae33445a18d43134233c45bf8cf11aae342c8b38d43137a29ec4d08cd117a240640848fd119fe32cc0588c7b0f5e2a1c5418b63183e2f746958ef5185615145a18243078e3a0c2d18707043a36446408ad715d63dd277accfb02b6032c77a4b7fa07a308c60989d716fe2e7461f8d2b196a056c0c68e5497bb2f742418b8a9a1733546a18d57159e32a48568cf119be3ebc6858c7b206e34ac8f98cd5159e32a46ab8d4319e242b466f8faf1a1640dc6958cd11686308c60989d716fe30fc65a89a102b6063472a51f3a07a47cc241906719fd32d667d88011cde39ac7df852903720e6443c8fb11556223465a4b7f93ae304c6118cf120263ecc5bf86e70a5233ec7df8e6d02b630d462e8ef4a06f33442a28079206e33446158c7b137a26847dd908319fe349483282f320ce179c1d28a7122c6379c203801f1dd635b478b8cfb112a2fa47465037a07a304c4eb8b9c9a172b3c8568cdf2029350e5678cf91a86342c81b8fdaa2cf29dc4d089bd22cd343640c8d0ca2cf07945508e3c967333445678cf9167242ec8568d51237616e45c68a1721a2327c8b34b3999be334467c8b3919e242ec59d8acf17b2314466a8c1319a2308c85d8b3b21a23efc61a88791d7616144538af5244633cc9178aab1cda35644468c5d196e33ec3d381c916d131463738cc31926488c772c2f51dc92f6667c8b3913ae304c5ec8cd518a2308c5678c4319f2328c3738d2f0dca387c50b8d951a162cec7358f0500ee3eca5eccfbf159621e46a18b3b1d76326417a4e1f99860bd43738c2319f22d0c8b38fb31a8630fc03c8a871a56153c70f4b3999aa275c5678cf719523e842dc91bb196e434466182f522ce342e6ab8d0b134226f427c8cb29a972ce46a54fad99ee16e46a88cdf1f5d3a6e08d8e9a9c4f2f8c7138b34997f42ec59f8cbe99ab33547d64ef38a0a3bca635c68118d632cc5ec8a971ce9370e2ef8a7b137a370c55185df1d453fbe3c48fee9b87370c67f4f979546419467f4ee59dca3aea51cca791589350e63d8d571a8633e258bcbef16862c5a8f3cd0b23ce2cf451c4f8795563e1c7cb8fc89b9320442948e6b1cda1e646aa4e5796760bd470c4caf9f5e3b34507921b195e2bd290dcaf115de486a556ca8d19a132c66588f8715592b3e6058df9216e00326a1c9a109f2435c5508cff0b26350a86bca7b1d463924779c3a119fd3eee63d89a1210626f467f8d2520ca419c2f382f314e20e948b18de71dd63eea6e7caa314f6373c7248cff21ae3bca658cc23196145ce2dc8d5119bd42ee2848cd09cdf34bc3728e6b184633428b3c509167e3862917ca431bba48bc8b34c7f942e149468e4b83903e3342874c35519a12f8e0138cd09adb01946b68be2a073431c86c4feda07a30e40118c6e967b079440c8cfe96db36546ac8ca9142e33d465b8079086e35cc6954d83a15a42c45c64cb583fe32d2844cd832111307e5b68c1e94b32cf452c5163a2c642226cbcfed1b2d350e6a190389a7b34f484450659a864192692cd431a4942c659e90b0993343a464c4f89a1d23e2257ad0e915e9436687490d8a0332cf480c5167967a459a69dd0e91a75449e8939088a3e747cc8444dd99a8637628cfcb3d233d419e5c19066979342242908bc9044619d463f8bb11cdd43b687490eca107350c84151bb967a46ea81acb3d20693ce67f68f38958b3fb45624db39b6642ea8bad175211145de8bb90889d47350c75150cda1d24332861d0e92185446e59e911a98f331e484450b7a1d242da7d1cfa322e53dd68748f749dd73bac844516da2da4222686cb3d1a19405687490149f433e845674e039c062b3a76fd0e91dbd3c4e8748f12966b43a459a4ed7a1d23b5a5f1d0e917c534166828ace9e1b43a47864fafa1d23eba843cd43210d347686b8d1c9b6f3fb46db4cad9fda32b25c5cb831715379e5c18de69b87350c6e14dcf9a86373a6f1d0d71bc52da66d98b689d333e8c74c4fd1967a3f426dccb831b7139d65c18e749c3f2db470f4e5b9706396a7dccfb91cad39567dc8e549ca33ee47284e4b9a86392a724cd431c9138fe7dc8e3e9967350c6594e3d9a8638f2664cd43199138c67f68e30995f3fb46574acb95963f6a7c3c00d1f0e37226a7cb3d17a229dc52c8cf70b72354466f8b5da1d243627e9d0e916763c4a772c2891dc93d966d980371ec935ce5c18bdd09060eec72d4d0ba45e1e6c6854cff9ae633fa7e7cb3d1f9e3f4c5e88b5d23ce0d2c2aa8d4e96bb2d7467f4e419f7214947204acba1d2290c5654fa997062f647d44c6b9a8634926b9cc6b1ae5415e6a190569deb42244de89a11de931ae6378c6aa00343a45788aef1e192a7e8448a9f0db24002572d0e915ca2bc47864b83870642226a1c84f21112db614d9088981f1dcc84450d788ae42227dcc0e121112cf64cc90889b6719d48444fa3844642227f6c70b21113eb68748fac9ecb10dc7b24b41a17e21e475d4fef95c63fba567d0e9159d360e1dd838301c2246c5ee84831b053e1e8748b411f0d30e684489991ae6) (ReplayFast.packedGroup 6 0x308c7354dc3897239ba7e8cfb51aae1a047e84a4f9aa2337c51f8a4f19aa33447da8d571946350c4eb8c431b2a33d47d78ecd1f6a355c53d8acb18f6370c67c8cbf0d0e2caa527d03d17062b2c63d4b2ba436061c5148cad15e92e0e7da8d570d0241945c18cfe997f2f8c60984b9197d356e6ad8cc31656302c5274b2b99aa3ed46ab8ca3188636525c1cfb52106355a7dacd431f6a380c50b8b830b72354466f8b2b16760bd46618b6914ed2cee7da8cd11a86380c5c18b3b1c313ed67da8b2b9632334459d8b2b06aa302c7118f869f6b33546688ca31a863ed47f690bb207a40645e88cf918f233fc63d848719a20d545658cdf1b063cf48684fed9b2a42b467a8cdf17063cf453bca3b1ca92f4685d903d20322f4453b8fb519a23fb46a78b3b1a8633d45c18e1905ea330c58d90ca9a9f16e46a88cdf15953fb66ee8c7b1fda33fc6a78a59224e34ac5ae8cdf06aa3cc27daccd116760d547da8cc305ea38627daccd106aa2cec7da88791d76326417a4fb599a20d5459d8d431f7e2fe47da8cd519a20d5486890bb207a36cc66f90391ab232dc7b290d89f6b3ed45b48cf719ea24b46958e1922da430a7dacb3b1f6a229c70c50c3a1860bd25b4ccd5194616e46ca8d51218e337c57a4db3a15a2f448688b8d1b0627941ba83b11b662da45d887ad1d3142ee66890bb1676386464c82f49e7b2cec66182f51e79310e6218cd11a862a8c6ec8cf9210e40f46118c131c922ab453f8cc31cde12e46828ffd211129fe66a8c7b1bb233e46a190d114fe304c25c8e6b216e1b9253fcd0519ea34ac2dc8a7f196e33fc40c90b0a027308c5a1861b0972404a844cd2b14fe2dba556cc131846350c5658cdf1aa216e467a84b91cd642dc3724e49982633446118c431bb233e43798e6b216e1b926eccaa30bbe1e6c6ec8a911c91421e084908694ff07948934c4399a229ec6ab8b3b1e7a326417a4acf99463352637ca3f19ee16e251fca3f1aa2337a51fca3f21b129065208d5119bd30e661c8fd1154231ba6a1ccd11a862b3c39d8d5716763cf464c82f4959f2b3c621903d077629fc59d90e9155a35442dc8cf71a8642b45e890891a5630ac63383bb0c5e121c7dc8a9b1b71319e67c8f3118ce06540118cff18f62a145218a45148e2a2468e8c7f241e3b2c61f8c0f1c2d30fe61f8b631f66311a53fcaad1a862b3c6ab8a7f21593cc659d8f3121a2360a633cb3b185601e46338c769e631b9c6618c931e623b9253fcaa314fe04247244c43955a35442dc8cf71a86310c5678c1313ae42b489989d71826350c72b90bf186a2cec6118b2b155a35442dc8cf719e243445c691851f6630fc43c8ebb05ea229c6798e6d1cd631743cc8c4f19f639445568acf215a14d41d88b689ca3056c8618e5122da106c59c8d2aa267355c4d08aa30e7644cc53f8cc91c922a643cd8cf9173a34ac48d8e3ea30b16148c28dc89caf330c72b4aad955a313c68c917719be3ebc7668f8914823b2c6a187eb1f712ab65568c131a86334482b8b811aad34665568c131a32337c6a190151a0e310c62b89a11aae33445958c231e2642fc43c8ebb0b0a229c7828cf31f4639aa68ccd191a853e8e627917719be3ebc7668f8914823b2c55686f3027e33e469d90d901fa3e8a8bbcd4322ee355c6f1904f153e2efc8ba4de399aa350c8bb8d571bc631ec4d08a2b0a4a1cec6e78aad18262b3c66889d719663bcc67c8fb1173a2dbc0f28ca922da34aa659ccd51846350c6f18c7b134228ac292873b1b9e2a8c5678cb31c920ccc54c8a7f19fe39046549127189e3eda65fce6f1f813ede6958e6b1f6e1b928bbcaad1a8645dc6098cbf1b6e43a45078cdf1f5e3b346218f131f8239543fa921b14722bd2789c6e71a5e1b947898fd318463ecc7828c5100ee39aa6dbcb2b19a132fe6688aad21d2350c8bb8c131456283c66f8faf1d9a308c72b8cbf19863f0472a87f505f6486c67c8db715e92ab66a18aad0a4a45dc515903d0776337c5658c7b1caa30446578cdf1a862ab48bb8e55141e3ebc7668af516f629e45624caf959e355c657873b0fea373c6928ae10d6e366c6358259179539567d7918a955b2ab46ab8cdf202a350c81e8d0719a20d547c483bb1f5e3b3472a825514f2365c5148a231c6139565bd8d3b1c32101c17a8e552185290652090d89cab1fac7dccfb908c63952511ca231d952dee5bd921a955b415c6a1caad1a853f4653d8bd102123f440c88e3c96731bcc67c4d4399a2350c1aa8b3921a240043734b3999aa2b3c59c8ca31b3e335459c903d22c233e43178acf17960eec6688d4306aa2cec6218ca31f52458467c8b39168e2db48dd8c39171a377466f8aca96db33546688c27159e2ce481e8bcb1a860d5459d8c43194632a46ac8b6d196e3ed421b8fff1ae618a46954fa995560a2475d85851f5235645b68cb71f6610dc5e28e5a9b3f285c2dc8d951aa232dc66f90b11fda2b2c6ee4fa9a3763ea45c68b6f19be2b2a8b0ccd11a860d548b08d431556367c64c82f4979733545e88bcb1ab232da59cccd11a860d5459d8bef1886308c59c8c132062285473586f31cc22aac1448da71d760bd42c28cc319063d4457290bf1f822ebc2a68be516223aba6a1ccd519a22b3c6218ca31aae350c6868d571a16459c5bf8cf70b72354466f8bc71aae350c685916716fe)))) (q (q (ReplayFast.packedGroup 5 0xbec4008ee315ce1a8c74d50d199aa350c5f18cf50b722c646518d9521d2355c6a88cdf159631ec59e90b121a232da874cfb521d231dc64c82f497c72f8c7da8c131976355c63b8c9905e9304e5f18cf91f6a304c8098cd099772f8c65d90d1163240f48568cd517c632ec8688b19207a31b461c8c7b1ab232dc8328681154234f467f50658d0241948418cfea15b37745658cdf215a04246c14d3d8bce34f261cd03d0d0230e265dd0010dcd33e658c8fb51a8633e465d8bf919ee33d48dd90ad19be2b2c63d8faf15c23f0434386e71986324c17a80131cc638846ab80a514f6361c5b186451de53ebe66a8b19237642b466f8faf1d9a356451f8a411a862fe467a8cbb19f2486c5e48a79163246ec8568cdf159631ec6a18bf919ea32ec67c8fb521a21b9c66182f51cc6355c3568b6f1de52f2665b8bc914ee29e458c91bb215a337c5658c7b1a862fe467a8cbb19f21b9c66182f51cc6355c3568d871de52f267d78ecd11ae2f247658f3915e92f264f28bc915e9361e7da8b6f95422dbc6c38cd09de73bcc86b8a911c9546ee65d8cf9237648bc66f8b8d21a24004373522f99f248bc57a4e639cc63ed25fcccd519f22c6465185b91b2a35449178cdf15e932ee66a8cf91632328c6a18be319ea16e46ca8d51245e337c57a4fc19f6a2b843438fc119762fe44798e2703a22832546c9d719a12c6658c8a8d19a12c666688c0b1632309c6a58df8984f3ed46688c0b1a86309c7e490b700193f266688c0b1f6a3f2485c839915563efc6c386e6984f33d42dc8d5119be309c7da8cd11686413c6058b19001a34bc65e8fbf159621e46588ebb1aad309e7e490b907322aac7df8c27163e1b9a7dacd431f6a355c5858cf51c0616e45518d5119be2e0c65f8d43161633d46058e0318462a346684c23a09e334461189d72302356c03780071cd639b43cc8d551f36400436a4b83a07a2e0c5658c7a961732fc6058b0b1a5e00346fc4b0b98162c2c1cc8fc9216e003265fcfb51aae350c65f8aa31c06285c2dc8d5119be2f8c5b48cd51a863ed46ab8cbf1546380c50b85b917c6328c6ca8cd117de2a8453a8c23182630647da8d57197e2a8c50b85b91aa2337c5654c1998f62dbc59e8c19216232dc86886e715b62ba47864b69a07a2da480086e696d33ed46ab8681210629dc5658b6918f63e5c50b4cbf99aa328c6a18cbf1f6a355c6a18a4f0b72356467a8fd1207a364c6214cbf9c06285c2dc8d951aa2337c65f8cd51fa240f46a88c1317c6337c7da8d57167a42c465b90d11b8633e48cf90c50cc634ea862cfd1207a2f8c60990d11a5e1b9486290a2997f2b2c63d50a3a146) (ReplayFast.packedGroup 3 0x2b8c7d08dc11a6a3efc6828d511dbe337c59b8a7917da2b7c90d4dc1981600341cc8dc0962f302c85b800d09fe3702571cc1715c62c5c76f5035a06a2bd253cca79158932b653e8255195a2bd2678ccf11f59486e637921a98cb33c46324fa199e23e826e6cc6f1b9933de6788cf69a0b33c46824ac5958a2bd272accf119ee16e472a8d5119bd31be6378cf199e20f7c66a90e91aae350c5f18cf50b72354466f8b19194636545658ddd18f62a3461c4c7b99aa350c5f18cf50b722c646518d9521d2355c6a88cdf159631ec59e90b1196e30146ee8cf91f6a434437383811a5e330c8668d771e8230e412c8e6f168a)) (q (ReplayFast.packedGroup 2 0x2cd2682cd051f422bc45678a1118ca28a46e68cac9f433e845f39173159e29f423a888722363f3c8f381e7167e2d028b9ccf722e62bd26e6ccf722e531965778c651b9a16e48768ecc97cf2f9c7f751e7a3ce2b3e67b8acf1b2a2bbc5788c17181640043738f751dae326485b8cf70b7243b47668a8f162e) (q (ReplayFast.packedGroup 1 0x36b43fa825920b92bc65788acf19ee16e45778a1119e231946a8918b19be2f3c81a4aef95de2bc480085850dce3dd476b8a1118ca341451d8199004e) (ReplayFast.packedGroup 0 0x15e22b3c8008e55218e45ca800d0010dce42dc40385ed1822)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040182012000004000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040182012000004000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
  exact peel_all [8,34,47,58,66,103,106,114,134,157,160,169,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
