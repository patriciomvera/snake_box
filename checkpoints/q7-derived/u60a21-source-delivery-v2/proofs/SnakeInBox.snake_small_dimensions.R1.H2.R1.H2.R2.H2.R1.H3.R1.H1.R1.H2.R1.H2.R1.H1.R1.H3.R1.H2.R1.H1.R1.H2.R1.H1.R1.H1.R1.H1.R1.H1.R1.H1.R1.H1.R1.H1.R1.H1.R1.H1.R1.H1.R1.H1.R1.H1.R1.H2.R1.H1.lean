import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 95119232573485)) (leaf 4506001)) (.fork (.fork (leaf 4538769) (leaf 4538849)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 452503003883) (leaf 56695539)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4276565) (leaf 135805726941411)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4211027)) (leaf 4522421)) (.fork (.fork (leaf 51407077454) (leaf 72018481422339)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 58384753)) (leaf 822024830477183337389646970892)) (.fork (leaf 56630687948871) (leaf 62129856897103))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4456911)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 42682916941) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4227357))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 931005867666333557035696324664)) (leaf 140202833862815)) (.fork (.fork (leaf 53332690018391) (leaf 85218258296859)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 679)) (leaf 53778831)) (.fork (.fork (leaf 4391295) (leaf 4211031)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 62127843434573)) (leaf 861672762837928402911926845468)) (.fork (leaf 70926621089897) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 53188935)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1178586625400023222798062420060)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4456889) (leaf 42280214599)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 66526426865689) (leaf 132507057823917)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 432904823479)) (leaf 5014110)) (.fork (.fork (leaf 62125695672361) (leaf 57219891)) (leaf 4506063))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 35736342749209)) (leaf 4399639)) (.fork (leaf 69826572574823) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 66528440148023)) (leaf 4309265)) (.fork (.fork (leaf 56548065) (leaf 30239724216359)) (leaf 4407803))) (.fork (.fork (.fork (leaf 56679153) (leaf 39058595863)) (leaf 4276521)) (.fork (.fork (leaf 136904298930329) (leaf 56924943)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 53689057392)) (leaf 54876693)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 140203907735783)) (leaf 4325717))) (.fork (.fork (.fork (leaf 48453926946) (leaf 970595771292620742025836265480)) (leaf 841863303177095435342177665044)) (.fork (leaf 4210975) (leaf 1228113899115955198964373520496))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 55417431)) (leaf 37934560485379)) (.fork (.fork (leaf 112706183635021) (leaf 4342039)) (leaf 671))) (.fork (.fork (.fork (leaf 467537224469) (leaf 72019286777859)) (leaf 4588031)) (.fork (.fork (leaf 53332689936415) (leaf 4489631)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 65428391780451)) (leaf 66526426767385)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 134705544192197)) (leaf 4243821))) (.fork (.fork (.fork (leaf 57285435) (leaf 50064736314)) (leaf 461765157637)) (.fork (leaf 1228113899115946189564484649072) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 54628696190)) (leaf 4243763)) (.fork (.fork (leaf 67626206978075) (leaf 4342041)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 470893077275) (leaf 16084238292916330507)) (leaf 4325661)) (.fork (.fork (leaf 31339638497305) (leaf 473711993635)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 475188568873)) (leaf 99509627953173)) (.fork (.fork (leaf 55528894341157) (leaf 4440525)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 66528037642341)) (leaf 1109271653573455062324326301760)) (.fork (leaf 131405532717255) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 950815326183454880137596502112)) (leaf 4424149)) (.fork (.fork (leaf 69827243728991) (leaf 4292891)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 4506029) (leaf 70926620958809)) (leaf 4587989)) (.fork (.fork (leaf 113809185431687) (leaf 931005867666333557036501762104)) (leaf 70925010329681)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 26941189365801)) (leaf 4227353)) (.fork (.fork (leaf 106115691372719) (leaf 4366867)) (leaf 4522391))) (.fork (.fork (.fork (leaf 54352341) (leaf 70926621089889)) (leaf 55958169)) (.fork (leaf 62127843385361) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 1168690358751333830316596068440)) (leaf 72019286728707)) (.fork (.fork (leaf 136905775554777) (leaf 4522395)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4489723) (leaf 140203773255855)) (leaf 51944013910)) (.fork (.fork (leaf 4358441) (leaf 841863304062557166928214392852)) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 1138976170883411369896697168012)) (leaf 124808194449539)) (.fork (.fork (leaf 48051224604) (leaf 137997098901595)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4243741)) (leaf 452368769771)) (.fork (leaf 4497955) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 886434585716887172541300916262)) (leaf 4276533)) (.fork (.fork (leaf 40132468775) (leaf 72019286745091)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 54712833)) (leaf 57088803)) (.fork (.fork (leaf 117111747322053) (leaf 437468783299)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4243797)) (leaf 434515632827)) (.fork (.fork (leaf 453979579121) (leaf 48934106112023)) (leaf 57269049))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4358523)) (leaf 123709622509769)) (.fork (leaf 110511187435657) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 476665144109)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 53565813) (leaf 53332287348821)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 53598585) (leaf 48934106603545)) (leaf 4530727)) (.fork (.fork (leaf 127007083520135) (leaf 657)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 1143923699357457876775989264462)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4522423) (leaf 643)) (leaf 4538755))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4489645)) (leaf 4489675)) (.fork (leaf 136901614297269) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 87421577519247)) (leaf 473846227747)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 105014032031887)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 121509793800333)) (leaf 4555181)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 1105924)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 467671458581)) (leaf 53331750395977)) (.fork (.fork (leaf 4473321) (leaf 812149115899509319876720754696)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 56367819) (leaf 131403384938543)) (leaf 70927023743073)) (.fork (leaf 53331750035473) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4440499)) (leaf 54532587)) (.fork (.fork (leaf 4489697) (leaf 577)) (leaf 4325655))) (.fork (.fork (.fork (leaf 54696447) (leaf 708149458509379421723259224078)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 120406926319643) (leaf 4407779)) (leaf 4325687)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1084492905179650891422031331382)) (leaf 98)) (.fork (.fork (leaf 140203907735727) (leaf 47380054034)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4424185) (leaf 4489713)) (leaf 4596271)) (.fork (leaf 46734143692805) (leaf 89619526868995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 41743278143)) (leaf 85214231748619)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 42334217674757)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 56629748359175)) (leaf 4260193)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 89619258433539)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 452637237995)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4358513) (leaf 5021876)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 53332690001999)) (leaf 931005867666333555936184696888)) (.fork (leaf 4227417) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 43354087511)) (leaf 69826572574767)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 44535522664463)) (leaf 4301323))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 43891023967)) (leaf 45631544647683)) (.fork (.fork (leaf 4588017) (leaf 138003542139035)) (leaf 4342097)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 945862961526514563876414799934)) (leaf 132507192058031)) (.fork (.fork (leaf 57662313) (leaf 99509896421429)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4538779) (leaf 55630449)) (leaf 55056939)) (.fork (leaf 861672762837928402911926845516) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 1010224359954776731096469012504)) (leaf 455456154355)) (.fork (.fork (leaf 118208171532423) (leaf 4424089)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 673482904471784551806394269704)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 136905775308983) (leaf 53332287348761)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129722662957)) (leaf 457066963705)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 140204310323383)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 476933612333) (leaf 45099130993)) (leaf 56628003282983)) (.fork (leaf 96218744217647) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4407707)) (leaf 4309317)) (.fork (.fork (leaf 4292909) (leaf 990414902064898750246649167888)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 990405230067978467210733617168)) (leaf 629)) (.fork (leaf 70927023825015) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 123709622395033)) (leaf 98416693764227)) (.fork (.fork (leaf 4243795) (leaf 34637770743847)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4391269) (leaf 87421577420827)) (leaf 123709890928845)) (.fork (leaf 4243835) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4260119)) (leaf 101716973494325)) (.fork (.fork (leaf 134702591025205) (leaf 4325753)) (leaf 4210991))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4292929)) (leaf 35736342749201)) (.fork (.fork (leaf 95115071037453) (leaf 455321920243)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 58384719)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4473317) (leaf 4587987)) (leaf 4391281))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 841863304062557166928214507588)) (leaf 39035280089091)) (.fork (leaf 95117218521101) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1242968575345848894931856703606)) (leaf 68727329169461)) (.fork (.fork (leaf 140202833862871) (leaf 53331750395921)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4456951)) (leaf 4342049)) (.fork (.fork (leaf 96214716899371) (leaf 106115288703129)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 96216999387271)) (leaf 4506061)) (.fork (.fork (leaf 4473239) (leaf 693292363247137775041065943048)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 55941783) (leaf 57990033)) (leaf 4596271)) (.fork (leaf 119307280507029) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(monoC true 29 8 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4334095)) (leaf 35738356211759)) (.fork (.fork (leaf 44535523156041) (leaf 53328528744465)) (leaf 4473301))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 53385567)) (leaf 136905775440087)) (.fork (.fork (leaf 4407767) (leaf 4260113)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 911196409186092210184164016176)) (leaf 54303183)) (.fork (.fork (leaf 4210971) (leaf 62125695688749)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4588009) (leaf 57072417)) (leaf 66526426882133)) (.fork (leaf 4538777) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 139104933028021)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 7194383321030331514884) (leaf 827006209981051255601953849414)) (leaf 119311307415701))) (.fork (.fork (.fork (leaf 4227393) (leaf 4473305)) (leaf 58384685)) (.fork (.fork (leaf 4374813) (leaf 4489665)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 455858856691)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 34636696870935) (leaf 464584073995)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 1138976170440675999679115264076)) (leaf 1153833264669796396540917596242)) (.fork (leaf 56908557) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4555189)) (leaf 4432411)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4555237)) (leaf 54122937))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 1158785629216065251710269030484)) (leaf 70926620958785)) (.fork (.fork (leaf 53008689) (leaf 99517815234611)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 128108474425541)) (leaf 4538839)) (.fork (.fork (leaf 53205321) (leaf 4440501)) (leaf 56351433))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 55237185)) (leaf 140200686117039)) (.fork (leaf 4210951) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 55810695)) (leaf 80823433846787)) (.fork (.fork (leaf 123709622493337) (leaf 48933166964805)) (leaf 54680061))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 55974555)) (leaf 120407194820635)) (.fork (.fork (leaf 439213826761) (leaf 4243805)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4465183)) (leaf 52229017165851)) (.fork (.fork (leaf 69826975162455) (leaf 57629541)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 807196750615330164414538596358)) (leaf 42336097181701)) (.fork (leaf 473577759523) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 901291679798411096616602468428)) (leaf 52883652708)) (.fork (.fork (leaf 66527500754985) (leaf 4292973)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4391297)) (leaf 62129454227497)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 127005338427527)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 70926084087873)) (leaf 62129453998121)) (.fork (.fork (leaf 113811198697607) (leaf 443777786579)) (leaf 4555191))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 56154801)) (leaf 111610833232003)) (.fork (leaf 100617059360903) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1134023806189564056888371396682)) (leaf 4210967)) (.fork (.fork (leaf 130303739125805) (leaf 1109271653573455062323789299776)) (leaf 55433817))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 1109252612881106658073752371264)) (leaf 87421443301511)) (.fork (leaf 4588027) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4555249)) (leaf 44535388905541)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 58384705)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4292987) (leaf 4211019)) (leaf 599)) (.fork (leaf 130) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4440549)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 138003407790235) (leaf 4358445)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 137997233135739)) (leaf 105015105675311)) (.fork (.fork (leaf 50601672770) (leaf 4292941)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 688339999733882083300511727622)) (leaf 4309361)) (.fork (.fork (leaf 4571573) (leaf 65427854876743)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 124807791796355)) (leaf 4358509)) (.fork (leaf 713101823203226734181224742928) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4260121)) (leaf 57449295)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 96211495673871)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 70927023743041)) (leaf 136904298930377)) (.fork (.fork (leaf 53823291506) (leaf 980510172086854270676569718796)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 62127843434569)) (leaf 4407731)) (.fork (.fork (leaf 4571529) (leaf 140202699514015)) (leaf 56859399))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 61027123585067)) (leaf 56892171)) (.fork (leaf 112711552868493) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 26941055115281)) (leaf 139105067245805)) (.fork (.fork (leaf 96210421899303) (leaf 62126769446957)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1025081454921766890906921844766)) (leaf 4440573)) (.fork (.fork (leaf 45636067449) (leaf 54499815)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 131404458745903)) (leaf 58186665)) (.fork (.fork (leaf 461496689413) (leaf 56302275)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4522495)) (leaf 48933703852103)) (.fork (leaf 1188499817268455153417153937504) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 38521659407)) (leaf 4227449)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4563499)) (leaf 4211047))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 70926084202577)) (leaf 121510330736837)) (.fork (.fork (leaf 29138736029701) (leaf 95115071037483)) (leaf 713101823203226734181224775696)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 140202699579599)) (leaf 4440531)) (.fork (.fork (leaf 464852542219) (leaf 125909316690019)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 122) (leaf 119311307448473)) (leaf 4555235)) (.fork (leaf 935920755438411884356153589818) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 1178595087880760525202285363292)) (leaf 136905372803273)) (.fork (.fork (leaf 57729796874309) (leaf 625)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 100615985504407)) (leaf 87420906365063)) (.fork (.fork (leaf 4374789) (leaf 1129071441495734758279226654792)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 69825498701903)) (leaf 139100905971885)) (.fork (.fork (leaf 21441483431939) (leaf 35736342732825)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 109411541508227)) (leaf 4407799)) (.fork (leaf 76425118900227) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 29140078338053)) (leaf 132507057627309)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 649)) (leaf 58384669))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 30239321546759)) (leaf 4260161)) (.fork (.fork (leaf 53332555767837) (leaf 62129722695761)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 118210990497927)) (leaf 464718308107)) (.fork (.fork (leaf 68725718556701) (leaf 18144022454287)) (leaf 58384727))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 66524279136309)) (leaf 58384743)) (.fork (leaf 101716972740661) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 5014111)) (leaf 35737953558581)) (.fork (.fork (leaf 17043571204103) (leaf 673482905652448238364382052364)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1188499817268455151218130681952)) (leaf 639)) (.fork (.fork (leaf 58022805) (leaf 135804116066455)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 460154348287)) (leaf 645)) (.fork (.fork (leaf 4334095) (leaf 58039191)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 443375084243)) (leaf 134705544077493)) (.fork (leaf 70927023611969) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 47782756376)) (leaf 55401045)) (.fork (.fork (leaf 4243837) (leaf 1247920940039705221737177874552)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 4571541) (leaf 51133264076869)) (leaf 436126442177)) (.fork (leaf 4391271) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4342045)) (leaf 40669405231)) (.fork (.fork (leaf 58384725) (leaf 70927023824991)) (leaf 4473223))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 127008827564131)) (leaf 911196409186092209084383756336)) (.fork (leaf 55530505150469) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4243757)) (leaf 55204413)) (.fork (.fork (leaf 55220799) (leaf 4227369)) (leaf 4489727))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 29139004497941)) (leaf 52822711)) (.fork (.fork (leaf 140204578660475) (leaf 118207768879239)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1247918824308831417896466317432)) (leaf 615)) (.fork (.fork (leaf 47834058006599) (leaf 4342101)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 42145980485) (leaf 26)) (leaf 122608365592731)) (.fork (leaf 118208171548823) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 62127843418185)) (leaf 437603017411)) (.fork (.fork (leaf 31339772813353) (leaf 4538831)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 42817151055) (leaf 53331750363153)) (leaf 439079592649)) (.fork (.fork (leaf 4489725) (leaf 458677773053)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 34638307647519)) (leaf 29140078370853)) (.fork (.fork (leaf 4276505) (leaf 4555261)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 140204444672215)) (leaf 99513654485013)) (.fork (leaf 16079734143533146123) (leaf 47830433718279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 14 3 (by decide))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 53328528777233)) (leaf 665)) (.fork (.fork (leaf 44964896879) (leaf 53221707)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 673) (leaf 4440541)) (leaf 53331750412361)) (.fork (.fork (leaf 35737416622125) (leaf 56515293)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 53328528793617)) (leaf 96217938911367)) (.fork (.fork (leaf 123709622509781) (leaf 53332287234073)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 911196409186092210183895384112)) (leaf 105015105904687)) (.fork (leaf 4260169) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 827006209981051255601953849358)) (leaf 80814775779332)) (.fork (.fork (leaf 4374801) (leaf 69826975031351)) (leaf 4309293))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 762606125262424593148619816980)) (leaf 4391289)) (.fork (.fork (leaf 4432411) (leaf 47832447000599)) (leaf 66528037642343)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 48934106505287)) (leaf 48934106603603)) (.fork (.fork (leaf 4530727) (leaf 120406926254107)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 438945358537)) (leaf 95115071070253)) (.fork (leaf 59928820162629) (leaf 4571551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 24740957921293)) (leaf 48934106505241)) (.fork (.fork (leaf 57056031) (leaf 43435608825863)) (leaf 4505997))) (.fork (.fork (.fork (leaf 4276485) (leaf 4555259)) (leaf 123710025179351)) (.fork (.fork (leaf 4456839) (leaf 4276569)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 50467438656)) (leaf 35737416605737)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 23641312026627)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4407727) (leaf 85222151577731)) (leaf 673482905652376172523805573128)) (.fork (leaf 4407711) (leaf 131405532487823))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 132506789404873)) (leaf 123709622493385)) (.fork (.fork (leaf 4325683) (leaf 15971647750865510403)) (leaf 4522465))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 132506789388489)) (leaf 136904835801289)) (.fork (.fork (leaf 122609976598687) (leaf 103916265447477)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 846815668756404478836625522758)) (leaf 4497955)) (.fork (.fork (leaf 4587981) (leaf 69827109511223)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 53286355050)) (leaf 64328209031237)) (.fork (leaf 4211023) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 120406925860891)) (leaf 66527500755017)) (.fork (.fork (leaf 4587973) (leaf 128107668906181)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4424189) (leaf 136904298930391)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 443643552467) (leaf 4555255)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 136905775325399)) (leaf 127008023044231)) (.fork (.fork (leaf 70927023349823) (leaf 113810124972175)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4587983) (leaf 57730333745221)) (leaf 653)) (.fork (leaf 4473335) (leaf 56627600613383))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4505987)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 58384665) (leaf 56875785)) (leaf 4522389))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 466060649233)) (leaf 131407277777123)) (.fork (.fork (leaf 130303739076653) (leaf 4555257)) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4391285)) (leaf 57731273482279)) (.fork (.fork (leaf 127008828317795) (leaf 836910939368709853920291733522)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 61029808201775)) (leaf 103915996749877)) (.fork (leaf 58384761) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 51272843340)) (leaf 138003407855771)) (.fork (.fork (leaf 4325685) (leaf 4440571)) (leaf 56138415))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 4309289)) (leaf 4309253)) (.fork (.fork (leaf 61029808365639) (leaf 66528305913909)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 70926889607277)) (leaf 35736342732817)) (.fork (.fork (leaf 42334217707533) (leaf 125908377215173)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 688339999733990172990103502854)) (leaf 4342043)) (.fork (leaf 437334549187) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 96210421866511)) (leaf 4538783)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 140204578889967)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4325665) (leaf 140204578824415)) (leaf 53332555767885)) (.fork (.fork (leaf 66527500738601) (leaf 33538661785629)) (leaf 70927023743087)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 70926621139033)) (leaf 57645927)) (.fork (.fork (leaf 647) (leaf 66524279119897)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4407775) (leaf 1257824460501553204927940493436)) (leaf 4571547)) (.fork (leaf 655) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 57252663)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 139105067245789) (leaf 851768033450251791294591041560)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53332555735117)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 56187573) (leaf 1188490447982663666200514658400)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4342021)) (leaf 135805189939383)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320742936)) (leaf 4325657))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 66526963769429)) (leaf 85214231765019)) (.fork (leaf 105015642808479) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 51132995575837)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 54663675) (leaf 99509359386645)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4260137) (leaf 4506059)) (leaf 4358525)) (.fork (.fork (leaf 464449839883) (leaf 4456849)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 66524816023605)) (leaf 95111849811981)) (.fork (.fork (leaf 4440475) (leaf 4374849)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 58384741) (leaf 67626072694811)) (leaf 61029942616163)) (.fork (leaf 55073325) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 767577834835439091427274178582)) (leaf 48933703852101)) (.fork (.fork (leaf 70926889525313) (leaf 866625127531766708720460546078)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 135805324288227)) (leaf 45501833335)) (.fork (.fork (leaf 57105189) (leaf 51129505521691)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 134702322327605)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 53025075)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4325659) (leaf 139103322218709)) (leaf 62128917192777)) (.fork (leaf 123709622509721) (leaf 4522487))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 440556167885)) (leaf 4391241)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4571575)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 4292893) (leaf 441898509007)) (leaf 46843117578)) (.fork (.fork (leaf 57613155) (leaf 109410601984131)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 693292364427837482149534138376)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4473267) (leaf 4465183)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 1084509830141125496230477217846)) (leaf 4456953)) (.fork (leaf 583) (leaf 1138976170883411369896294056012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 56335047)) (leaf 635)) (.fork (.fork (leaf 55614063) (leaf 461630923525)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 140200686117023)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 124805644050563) (leaf 1262776220732490710621275799678)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1208304440340565946931072008296)) (leaf 70925010313305)) (.fork (.fork (leaf 58203051) (leaf 124806046703747)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 35738356146207)) (leaf 53332689952847)) (.fork (leaf 53332287348809) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 59930430972003)) (leaf 4424165)) (.fork (.fork (leaf 134704738771141) (leaf 55040553)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 4588005) (leaf 451026428647)) (leaf 4210999)) (.fork (leaf 4424133) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4407683)) (leaf 53332690001951)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1158785629363652716749034913876)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 49796268086) (leaf 14844950634499)) (leaf 18144022437905)) (.fork (leaf 4555201) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1119166712108022117865006071876)) (leaf 4325725)) (.fork (.fork (leaf 4342109) (leaf 70926084087889)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 52828443) (leaf 127008962797667)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 70926889607261) (leaf 633)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 226)) (leaf 4571527)) (.fork (.fork (leaf 4473237) (leaf 68727732084829)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 139105067032699)) (leaf 851768033450251791294591041608)) (.fork (leaf 631) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 125906229502117)) (leaf 4342093)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 58219437)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 478275953455)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 4211071) (leaf 871577492225609516479219892256)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 54155709)) (leaf 66528440279095)) (.fork (.fork (leaf 457201197817) (leaf 43433863536647)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 76424849481731)) (leaf 52231030431771)) (.fork (leaf 458543538941) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 822053845287203942044074016780)) (leaf 56628003266567)) (.fork (.fork (leaf 4424109) (leaf 822053844696854088489839919116)) (leaf 57731273269289))) (.fork (.fork (.fork (leaf 54139323) (leaf 713101823203226734181090525200)) (leaf 58006419)) (.fork (.fork (leaf 68727060930605) (leaf 140200551833759)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 112706183602245)) (leaf 4407759)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4473303)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4456857) (leaf 4243717)) (leaf 96214716899343)) (.fork (leaf 56482521) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 472235418401)) (leaf 4424161)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 139104664461493)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4563499) (leaf 78624276406403)) (leaf 4522491)) (.fork (.fork (leaf 4456905) (leaf 55531042086981)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 43433863553039)) (leaf 58384717)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 29139004465157)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 450892194535) (leaf 61029271347279)) (leaf 4325755)) (.fork (leaf 4424129) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 69825364353055)) (leaf 70926889525345)) (.fork (.fork (leaf 66526426882073) (leaf 454113813233)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4391293)) (leaf 56171187)) (.fork (.fork (leaf 53330676293663) (leaf 119311441666201)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 116008879808643)) (leaf 68726792233005)) (.fork (.fork (leaf 53330676293661) (leaf 69825364418639)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 134702859460661)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4506031) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4473271)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 107211712913411) (leaf 457335431929)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 101717107974297)) (leaf 464315605771)) (.fork (.fork (leaf 69827109511271) (leaf 585)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 96210421899279)) (leaf 4587977)) (.fork (.fork (leaf 136905641205941) (leaf 53332555702301)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4571523) (leaf 118209782145159)) (leaf 990414901474535384244131266576)) (.fork (leaf 99517816021045) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 812149115899473287231209766920)) (leaf 100615985488007)) (.fork (.fork (leaf 135805190037703) (leaf 16084304263614980227)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4538837) (leaf 4522393)) (leaf 44535523123271)) (.fork (.fork (leaf 44535523123217) (leaf 7129)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 85218258280459)) (leaf 54494462076)) (.fork (.fork (leaf 44535388905489) (leaf 53331750412305)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1089462195056333739222426124344)) (leaf 53942691)) (.fork (leaf 58399683) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 140203907735759)) (leaf 56631493189671)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 46734412161093)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 51809779796) (leaf 881482221023039860632889884708)) (leaf 454248047345)) (.fork (leaf 1158785629363652716749034520660) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 57596769)) (leaf 134705812644067)) (.fork (.fork (leaf 137997233119323) (leaf 130304812884013)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4571585) (leaf 1218209169838954549289179250796)) (leaf 4358453)) (.fork (leaf 140204713140347) (leaf 734096635537178628))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4440469)) (leaf 57039645)) (.fork (.fork (leaf 70926083956785) (leaf 121510330671253)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 4506095) (leaf 4292945)) (leaf 66526426865737)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 1228113899115955198962762645616)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 124808731320451)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 623) (leaf 4243781)) (leaf 4243739))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 65427989127267)) (leaf 4473241)) (.fork (leaf 68727597867061) (leaf 70922862583841))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 66527500509225)) (leaf 4342105)) (.fork (.fork (leaf 4424177) (leaf 70927023808609)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4506097) (leaf 85214097530899)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 55761537) (leaf 53975463)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 136905775440055)) (leaf 68725718556749)) (.fork (.fork (leaf 53795217) (leaf 53762445)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 53926305) (leaf 4522453)) (leaf 30238650343447)) (.fork (leaf 53959077) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [64, 40, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(monoC true 7 5 (by decide))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4587991)) (leaf 61026049810471)) (.fork (.fork (leaf 4440533) (leaf 136903762043093)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 475054334761) (leaf 648721082183211673325238550535)) (leaf 61026049810447)) (.fork (.fork (leaf 69823216672815) (leaf 732911281978543932467369508872)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 48933972287513)) (leaf 4301323)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 106115557138605)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 1163730740281207899548793618518)) (leaf 136905372803301)) (.fork (leaf 931005867408065628105368862776) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 99513654517813)) (leaf 831958574674898568059919368208)) (.fork (.fork (leaf 4276601) (leaf 4407755)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 58384681) (leaf 51132727140421)) (leaf 4309351)) (.fork (.fork (leaf 4325697) (leaf 140204577906811)) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 119310501748873)) (leaf 70926889607285)) (.fork (.fork (leaf 99515801968661) (leaf 54843921)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 107212249784323)) (leaf 4571537)) (.fork (leaf 64327403610181) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 84122371432583)) (leaf 458812007165)) (.fork (.fork (leaf 56122029) (leaf 767577834835439091427274276902)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4211039)) (leaf 443509318355)) (.fork (.fork (leaf 131403384741935) (leaf 62129856897071)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 4407687)) (leaf 124801482793059)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4260209)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4309357) (leaf 52642485)) (leaf 58383297)) (.fork (leaf 18143888236565) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4538829)) (leaf 56531679)) (.fork (.fork (leaf 130307497500845) (leaf 85221748859011)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4243787) (leaf 62129856716879)) (leaf 4588001)) (.fork (.fork (leaf 99509359501333) (leaf 112705378295877)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 66527500738633)) (leaf 46732801122309)) (.fork (.fork (leaf 575) (leaf 4506057)) (leaf 172))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 140202833862863)) (leaf 250)) (.fork (leaf 83022322917507) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 54319569)) (leaf 123710025162959)) (.fork (.fork (leaf 53332690051161) (leaf 140200686117047)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 57728186064937)) (leaf 35737953542169)) (.fork (.fork (leaf 4235779) (leaf 70926889590881)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4292961)) (leaf 4505993)) (.fork (.fork (leaf 96214716899367) (leaf 4268551)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1143928535577249675704961974350)) (leaf 473443525411)) (.fork (leaf 85214097530891) (leaf 4587979))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 54893079)) (leaf 24740152582149)) (.fork (.fork (leaf 4276503) (leaf 58384737)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 55450203) (leaf 4473337)) (leaf 53330676293649)) (.fork (leaf 52212482138) (leaf 128107668906121)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4424137)) (leaf 139103322218701)) (.fork (.fork (leaf 44) (leaf 62129454243913)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4506083) (leaf 46574649350)) (leaf 96218475782191)) (.fork (leaf 4473315) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x341a6aec0e31a0d356e5738d069ab31d446834d5786da341a6aac9031a0d354e3c682149aa32b2439980ec9a9f1cbc2d8860b10760ab44da817712aa27b425c80829a27344c0a44d4d91ca0c326a5c00f1a930fc42c74cfd99fa18741a64d47916a341c5fc8bf51a1134b61e78c5b18ae3144694885b15d218cc5bf8d1b0ed634b42ad4d439a3e34642db895b159e032c3198b091a0535164e9874f0b9a350431c84cb1a8a33f465d8d3506fe13741a683e50c3a0b640a881911a85351619e84290699350e3828d369a8332ec3448d389a7f0b2c42c8cab195e26ba69ec82b022234da69dc689197a34e64548d37980610d269accf9166e30bc61682bb03721e7467f4d339a322ecc5d88bab1a662ec45d58d2905e134ce5748c7d05e21b4c3d880ca9a632b3c697c633161134b651184889a572d3c5d586bd05e134a668c83cf0196216c3d886330da62c2463f8d27852a342a692c8a511c1348e53486c705e9342e54d8d0b16ea2ddc4ff855b0126140a685ccf7133e041c450809313fe2dec2ad4d219a3234842db80cb1a162e941784d0b8e7216dc56786330196256c6854d219a3216dc0658ba905e1347e39c8d198492347649282951536346c68e8b7716f6346268ecd1d062a2084492838b052a2ba40498c530ab534760838503133e33dc5ba89ff189631342ad8ae90dfe0e2c4104d1b96f22df468ccb2919ee27fc68bc8a1133d345619e84290995344e26083cf024e20fc596865501d229ec08089909a2313046408b4f005e1af4687c6d3174a0bc2686c4890ab5342e3698d0318fe2c242ad82950125342614b80689a0b2a646824d078dee341641e84a09a07340c5d282f09a071b4c63e82f1174e2ba2680c4b71856214267fc4b719c6214267ecabd19f7291c67ccb37076d33de3c6864e99eb252c2ef4cf38376177a678ca4b0bbd33be31185de99db08ac2ef4ceb885a177a674c2770bbd339e2ef830303d933962ef898703d9338e2ef83f703d9338632386de99bf097c36f4cdd8fe21b7a66dc45d0dbd336602f86de99af2c8436f4cd5846e221a669cb01110d334648d8886999f15cc4434ccd9522221a665c6ed110d332644a8886998f13dc4434cc581fa221a661c7cb110d330644386d509d132fe44382f309d132f644380e709d132ee4438aed09d132e6443890709d132de2ef820d01e532d62ef840b01e532ce2ef801501e532c62ef8b5901e532be443888f07e932b644384f107e932ae44380f907e932a6443898d07e9329e55786de994b10ac36f4ca38dbe00cc17f4ca18dbe2bdc17f4c9f8dbe0dcc17f4c9d8dbe09d417f4c9b8dbe200417f4c9987ea02bc4434c9787ea2aec4434c9587ea1c7c4434c9387ea0cec4434c918b0603ca647c18f01e5323651480f299171a1c0794c89905203ca643c4db01e532160798ae31305320e0798369130532060798555130531fe07989f9130531f60798649130531ee079889707e931e607984f907e931de07980ff07e931d6079899307e931ce1e686de98e30fd42da80f298df0fd40e680f298db0fd452f80f298d70fd435d80f298d304141fa4c67933a0fd2632cb5b07e9318e3de83f498c30f7c1fa4c5f92ce0fd262ec3f502b2000262dc3f513de000262cc3f50c7e000262bc3f504ae000262ac3f50fd20002629c3f508aa0002628c3f500b20002627c3f516320002626c3f50ef60002625c3f5073a0002624c23103d9311e57e81ec988b1d7c0f64c4386f207b2620c07d03d930fe54381ec987b1b940f64c3b860e07b261cc88b03d930de27781ec986b07b45b785de986707b43e985de98630fb40f64c2f83da0bdc2ef4c2d83da2bc42ef4c2b83da24342ef4c29892e0bfa613c0a105fd309638782fe98470c9c17f4c2191720bfa60fc47709d1307654684e898371bac2744c19861613a260bc89109d1305627984e89827263c2744c118bd613a2607c5d309d130360ef84e898171b442744c0990f613a2603c4e913fa221a602c4e90c9a221a601c4e9093e221a600c1ed02a6260a5ffc1ed13d6260a5fec1ed0c76260a5fdc1ed04a2260a5fccb4b05fd2fde0cb82fe97eb28b417f4bf38d1a0bfa5f8c2a105fd2fbe41682fe97db124c17f4beb954a0bfa5f4c70905fd2f9e19182fe97cb22c417f4be385fe01e436f4be18dc60bfa5efc2ff060a1b7a5eec2ff09d61b7a5edc2ff01ea1b7a5ecc2ff0bc61b7a5ebc2ff03e21b7a5eac2ff16da1b7a5e9c2ff0fa21b7a5e8c2ff01d61b7a5e7c4c305fd2f362e3898297970b944c14bc989aa260a5e3c0dd13052f1656e898297871d1c4c14bc19636260a5dfc77d13052ef61cf89829777260c41980f29773260c04e80f2976f1c344c14bb5930622dc0794bb39306046c0794bb1930618240794baf930610640794bad9306008c0794bab93062d040794ba993060efc0794ba79306253c0794ba5930616ac0794ba3930615640004ba19306058c0004b9f930627ec0004b9d85fe0e1436f4b9b83020bfa5ccca1905fd2e5e33b82fe972b0a2c17f4b9390260bfa5c8c47f05fd2e3e0008a9313052e3600086f313052e2e2c2800097130a740004b87882200025c2c01b00012e0e00089c707e92e06000861f07e92dfe000891107e92df60008a0907e92dee000865f07e92de6000847107e92dde000807507e92dd60008a8107e9) (q (ReplayFast.packedGroup 6 0x274c1a6811116a220ac56a87e49e030c3477fc62b102139466e78ce11bba272c72883431dfb0fc43124efb817a25544da883b1646240453982130132339477984b7069a274c41586a5009e26941ad85cd12e60f543a7803b11a2117c05d86950a9a145c7554c479c0e1eac62382209df3129c20a84669def0d344e98ef588523b2a779cce5096e0d344e986a50fca149c5a88ad49de3255425c4e1d9a8238741a64ec79d8e2032777c59111793ac675880bc9ddb2144775c947109131ee6fd8c7a9dd313f434d82409dcf0fc43a44ee58a4e33fe25686a5128e33fa771c2e30e4939d66d58e749dc337dc3f74ed395163b4a76fc3f1154d36966358da49dbb38741a64edb9c3a0d3276cc86711c13b5e19987b09d333a641a64ed58b22145a769cdab1bbe254c73a4ed191aa1fe2755c7a91d553b3e1718ade9d9b1f944154ecb899618e2729ce5314f53b266e789ca9d8f235431b4e8999fa1b0c7444ec5882a0c92761c33302d201b434f4d079bd6341a682cae51645341e242881b1a0e05546824ec19bfe08a275fcb611d7b0c6c746c1911d1a33f416c4ea5817a255475289b49d771ea442a4eb989820f3c1998e9f9d3e1a7a757c7a91d5d3ade3d4845f1d6b1a5428b4eb39ce21d22758c9550b9a26d43a7883b08be2c8c34a8a3b1202145c0bb89730f5200ec757c2c708a6020a756cd3912e600ea755c2c701053aa62148cfb01753a9e53688f49d4b1a5451d851702ee1ea475082c70612020a751c5c50f093a8657d8dbf0eb93a7e036899102d222642ec84e09d3b13840b4806c9d3710540c94e9999ca12dc68ac9d319f2345431c4c7b98f632bc65a81f29d2f04445394e959a9209a2749ca7b1d2320fc074865516593a3e45485cc9d1b05444e94e8b882a0f9a73ac087163a39d44064e898c72274a743ce0d0a0d3a1604584031d071b64713caef04d61e542528e269d032ca44ff4e7f82ee020c51d84b91cfb26d44aa4e7b9ac6361473ccb2f182a195a73bc5b91b0a195a73ac8d506cd39ce71887c49cd731cc65b8cb11cd539c61f889e89cdf15240a74e6d98e60792735c6351c6e0792734c2b11ccf26440fd889912f5397672e8b7513fe140c690851f107e2cb432a80e914f604044c84e65986611ca5ecc9a317b20c62731cdab197a32ec1f387c506c62b6c47d86211b3e31ac6378ca49a53346469487b115d231f43694e619722378c1d88e5f83562f141574e5d99ee267c0838d210a3e20fc596865501d229ec08089909cb7347c5744e59907e264459681010caa29ec0744e579896156a72ac63310b60bc2729c101132139466fe830913da369c0b94e4f87f6059c5004e4d9c1a1b2c5874d0d96fe343468d4d03879e1dac2218633159e216c3d88d029c7f37bc71f4e4b98a2315c6854e4994da0802723cc731c8a38dc53c4e4598e6338427f88f09c8731cc6568ca914f238dc4f24e4191aa2b4271fc1ad12e938f60a785490ca538ee20a84a69c7329b41fd4e3795a223545b54e358b8a17ba719c3671c6323541174e2f8e920fc40074e2d880215240044d2d98b6315c5748b7f175a346c2ad8d2d0912340c51187b11c561daa698cba5174e1b4c57487b11a6138ae56786329c53049c1e78d1910b616dc3d886330a3e1b4c0f08bad189e2ba46858d1f96120a52713c6151c4e26f40e78d1e9c4f350c0f082951c4b313c62a8d0a9a731a2469c4e23896e0d3467c8e21867a10a270fce1710a1387615d833d0852132c31c89d29c37149c35284b69c3308ec05e8955136a20ec5918ae50b9a1a246a0850907ca137422f86950a2e1ea442a813d0619385e59b879c99f333e40dc4cfb99f602c270ac95b1a3d34660658d189a3b278c68e4e138f1a2902708c7190659383e460851a9c1b048c4dc4e0b8c22088a704c4230055381e5a487ac9c0b0f2c4ac4e038b660722700ca5d0d6d37fe16588589bfb12f40624dfb95921cca6fcc53d028537de21d80409beb2c1c3b34df3870e24826f8c579030537be50e86789bdb0a3c40c4deb8906023a6f4c5f50411379e5ab87b89bcb0f6c4b04de394d21b1a6f0c2df10d9377e2de8d049bbb07546824ddb94ce34126ecc6c11a09375e16b8d049bab21946824dd38f1a19aa6e8c78d100d373e682849d0dbd329e6538d049b9b18346824dcb804e34126e4cb451a09371e1e48d049b8b255c6824dc3838e34126e0c30f1a0936fe682889b1a0d36f668281031a0d36ee68289971a0d36e668285f31a0d36de68282051a0d36d668284051a0d36ce68280111a0d36c66828b531a0d36be68287b71a0d36b668283d71a0d36ae68288470dbd36a63c680889b4f1bbc6824da58f1a2d326d1c78d13c136863c684409b3f1e342a783f49b3b1f746834d9b888a341a6cccb0b1a0d365e3b78d069b2b0e3c6834d939a0e00b417f4bf997f2341a6c8cd070f5e0bfa6c7cacb1a0d363639a8d069b170d446834d8991d6341a6c3c53f1a0d36160a28d069b0727746834d818486341a6bfc43d1a0d35f668287bb1a0d35ee68283dd1a0d35e64b18d069aef341c2e18d049aeb341c5358d049ae7341c4378d049ae334142688d069adf341c06c8d049adb341c56c8d049ad7341c3a08d049ad3341c1af8d049acf341c58a8d049acb341c16882fe9ac7341c42e82fe979f2f3c6834d619a0e0bbc6824d5f89be) (ReplayFast.packedGroup 6 0xf0c079502b81e606841fa50299bd60cbc50f50278d560af4485902597ca2f3c5308d810cad408e704836111f222ea810ce1105f53436725829518b6315c3b58b0914463434574501f98a23f6c6908c5d0a3e078280ecd990642166280dcdef0d9d3f8e6568ca91fc540666568cab1bf2185a80bcdfd195e32a40ab8dd912294056213891910113b6e7068de30d9602ac02590110dad3fd66f1800f13d21b5c18f804a9c2b1bc41f54fd9985e30b47ec4d0f9bd6287a68ccd1905e138a66f382aaa00f30146b18d73200d3b1e6c8812517ce099a7dfcfbf1d8e0e42609ce110b32304c3cb4d27824e0f3c2608149190a349c62781e1190a320c640851f1c5238546874d279a62349a7eec4590a0d3f5662e830d1faa04f46168c2f10aa3f7469d8ff510a2385c76d4fdd9fba1ea2713c1011c4d404e7088d771ae22cc2808cea70401386670c837e9f372bfc7cd500f907236d4555500d879e34a4260855b029212246818a22a01730045fd8c250baa1602804cb090d01401e4bb8d7103f2354c2d0831c9a532ddc5bf8b2917522ebc69482f0a00b2afc4018be0a007280c2b0833f095e0a94482826700d22f1c5df8bb6a003025c7ffc6590ac13ff62b0865912093fee6f5867a9ff32f840b5866710053fde48e849a9feb3dbc69d4ff392022c8a7f8cd3313223a4c0934fef907626d27f6cbcf04d93aa6754834c9fd71e341234e7d817a20ec73e4fcb8e9e117c34a85170f5221546738b81061a04f40f086751cba204431580bd12aa26d441d8b2315ca0dfc6998fcb13213fa66fc8cab195a0cd27f3cc2d185e33fa7f2c5331ae21ca27f1ccdb11e13ce61a68c33185621446748e170cc20aec1b1833d044e10a465288671e713f865d48fc3024e20fc596865501d229ec08089909fbf1a2428483e501c209840d4832b004a1acc4ec88e510aa0c343d48d411fbb145c2e686950e9e117a7edc1070a06267c4ff8b7519ed3f6676e8fd79ede387a7eacc5d197a34dc18683e5027a21543d485170d2a117c3a784dd0b9a0dfc74c8d389fa720942304fd18c560a227e7cc051ac62cbc0b58abf134e1f1c6a98d7712ed3f362938bfb17fe30b46178d3519fe1c8417e80bb1b3207ba7e5c8991f930ccc7e3c5d91d3b3a7434f4fc59bea2c7463286429f870f3c42d82f09cf32f3c73c4fc1979e08d46c6826c9f7f36ac37480869deb0d3477a8d409f7b308c20b810c9f7731fc38d84a30ea606246854fb9994e37bc4ba4fb7995a32a467086fb11e1388669a8e2106993ed64808b23107626d44c88955113202f47d9c23b0ce93ec66288e5d03c13ebe6538def14e934be53a88929a6332146418c81079e340c6988a2305e2343442d8d2f15d134060378d73128133e66738ce5057633e470b8d009f5b378c09f88a312713a4e0808e929f573a0c4c84fa99d361f327d3c54908013e964218e869f472e4c38089389f4301947cfc9710d1534265fc8def17ce362428a8d089f3b13946db8a7c979b37bc6c88bc9179a19427c9cdef1b223e4a7cdc8430a0d3e6646d86e702713e5e7068cdb05d22c3a7cace0d19b60ba45874f939342361c3284e8b9d16129a7c8cf831c5e348a724c3fb1c92348a7c7cde702713e366fe8caf19523a845958ed19da208ba7c5cde317d218b40d54f89942e224a7c3c2bb0e413e1665386ce9f0732a4655825a9f030b1c52b87a9027a145c18686951a8a117a7bfcdcf09fe33844e54f7d86c62da46614f7b992224f27bcc1471e4d3dde653893b03b93dd60d88ab49ee737bc6538b6513d217444568b0e9ee337bc65389749d6f0fc44bf4d4d86fe3afc13081a90656009435989d91a9a21546a28eb69edf338c68ac4b71a2a0d327b6c461104a0dba738ce7112fd3dae20a83929ed306b479d4f239bde329c79185969ecf37bc653859505d217445878f659cde00227b1c51f1c2a1b4a7b0c2ab1ebf35245b24f259bde329c27f8f249ebb19641804e9993a618e474c84ca9e7b37ac79e4f5b90aa04f27acc41501813a666738e989eaf369c4f687129d333a646158851069a385c7aac42905760cf27a9cd9b16e13d4629384ad0d4a251c6804f4f9bee09727a6c8f915553d2e678868a9e93167c70e4f0398063c0a7a3c83b023d3d1611d8a17051239743158c5106193d0e174868a9e830cfc0038c309e7f26942e64f3b994e3cea79ec91d11d13cee6f789749e2f1b2c78b4f3999b6238279bcf09099618e44e94f358dd23c7269bccbd1d1a34da799cdfd16e13cc65a880d29e5f17140fb4f2d8aee224a78bcca9195632b47838f170a413c667068f189e5735042e64f198ec63c62794ce0f10893c9e34a88bd05013b2e76589d29e4b165c791ce4f0d9d3c864c888990bb13c7e05d84b719f21c8278ecdd70f4e39d278dc8151b813c663548bd89e2f38ec39d4f158d2a145c3d482c7010602f45a1880b12aa26d451d8ea502ee189418484d3019a3c1a789c6e9196e32cc7838ad115b61fe45954f118c4a0fc40664f0f9a761732786c52710a23c2e4a384ac9e13167c15d833d08520d3277bc5091dee1a22779cedd0d1214241f2874f09ba17341bf89a51de620aa783c54719460532741c5f11d05389e0f38e269d7b3af400c4cfd99fa1b0a75fcebf05d93a36746870499ff167c67f4eed9dda2712782cad516a20d32781ccbb086a))) (q (ReplayFast.packedGroup 6 0x78481d83eb10fe242423481b1156a32044e98d0d195632a46288cbb1a6a3f646998d2b13220d3419e8d410666150c214869f00da05a427085d91a223ed444c852714e619d47f38d3d04763e040b787e50106219c69c8cab1952379c1c488f904b6135c2f48785201e322482b4d3990fa34e45f580391de934e64708cd91a72381c70084530a9a3ac269ccbe51dea38241c88eb30c853bd65e78d8b165d3ac67588d591f99385e6f18cad19521c6c7234e1d9c1a26046718e1d1c2e214457f8ef51a7230944218459063134e67418fab18ba078465d8d39130234b405e823b0cea3ae40a4899111321764270816900da1a7c1998d031e8a3bd457f8ce31c3a385c4288e891c1a05bc6408d4508be1a5482883c717d6116438d88bd1e9233fc5ec4d2d9902351422f86950a2e2d0c6968ef515fe3834612884317d617f277acaff19c6387470b885113a63bd467d8c811a8a117c34a85170d521d2c05d8dd51efe2fac69780bd1686202c6128fa49a5f3a0c7d589d31dea33ec6718c331c3a385c42886a9017637547bf894d197634e44c88e891c1a373c7038c811a8a117c62e81e104763d1433a8d2f11321f142ec88d509c214b40b4806d0d3e0ccc7e18f0317c630944e5880b133638641e34f039f56338c70e8e1710a21c6c5f5874b15fe32ec69c8e891c1a32046a2845f0d2a3a1c7a48843117a0f1c6964e1982ee28ec4da4ee38fda2fac7068981184a3e6a7bfcc33195a32a47228f7f1dc61312696cde31016338438d8e429f9335346408d4508be1a5462e81e118a2047c45e883b12aa2c8c05e8ae5047626441bf867511323f246994fc39f5634844708ce319023144699837f1a1a18cc7e18d2d079e13040a4844313a6386478184e71a52348469683cf098205242218c8118a234cc1bf88e11c323c0c2738beb1bc63eec68686331f86351422f86951f6232ac65684591a3600e44704d1b9a3641445cd8c2510d6141c69290551382253404184b91f02255450b88bd1a5e0a041fd814702ce290c4644d2990a2385c15d833d1dea17345728b23107626d44aa83c7097241440418b9b10d6415268dcfab1a423a0c47084591a5a0f3c2608149088632046288d3306fe3c0c2ee816f00e634343198fc31aba2fac6f18fbb1a8a117c34a85171a3634a462e81e1197e0f1c5a188bd017a12e47a280831e922f6c5ef8cff17b2310c80a826507d2354a67fcbdb17d632ac65688cd0502051c46484a7082a0f9c73b8d2f9b9e224c0d68d2e9e9323846e78cab195a141c69288cd129a0a044498147035a23247458d2e9e0740dc7d58d2117d630cc1b58a731e06149c7a48cff0b9a11645728b23107626d44aa83c7097241440418c251f35386681b8d4d1f5623845f58de31a5a0f3c260814908863eec6198dcf19023144699837f06d629cc78185271f62386468683cf0982150c6f18d2d0292110c7dd905710fa2fac0b78d8b1cf138667a48cff1c32173422c8a1715ca2c8c41d89b5023e0f1c828803911c230946558cad0a0e34944e0894d0d520a0405d81470a9a232482c80090ca63dec69750598a921a8282bcdf51bc632ac654838911f21b5c717825aa0ab309453b8843091d414e6f386d7001e10041f885490b1e194c5558c8b127941466f1880b19c23eec721504f9bde01a41598650a09b382445d50179b4e405a825cd0d0c6631747e1833303c13866672859f1fce3b7470c5049997e3ca2823cdeb11d134ee6398d229d8737ac29d4d319bc60c7c36b4d119e0629cc4808b23107626d44aa80bd047619d444c8990a01b2d94653901aa05b3a4c4088991047618ac33a902d201a344444c82950292176469884e11d8607827e3ccdb13c934464c88d1111323f1c4634d379a6e0f943a784dd0b9a0dfc74c8d3a9f0340f47c0823aa08b2d94821c3f110ad410620f82c6a07f26ec5f38f929caf15c44da87f310753a066cf841511f52dee6fc81289f7f254c7068cdf180a376c7df4fdb8dfe0c542818fdb16f62ddc7404fdb9cae3f6a7bac87f121211a47ba503d804a3a161958cf983523bde1308ebf9d7e03841f28ef7067a33e42848e850d1140ee7ef86f113213a0e7418990a0730f9426e4e9393223a4c6934eff9dfe1dd44e94eff95423bfa81bc787206b029c819c60b1a9b16c47d5c72f1a43348423e8faa9fbf05fc6a1cd431fbe3f646a64e859fb20dfa6a1ce991fbd3bfe20786cd1dfe05843c380a70c1616c43978d43189e348423e820314f603a432a8b2d107e049c6994eff82c21e1c053860b0b621cbc690847d040629ec0748655165a20fc693837f02c21e1c053860b0b621cbc01f88111dfe3a141a781c5043e2ab42ab83a69d0b2c147424d4383c2348423e820314f603a432a8b2d107e147c6a18295201a2644741843908f9348601f881108723bfa72ece5d102218ac62d830c97072e0c6268d209cbb2e0c6268e5c970731640f04eff9f620c32806ce4b0619347e68f8eff2019347e62b830c99ef33dc6258d219fb6147c690500d99ee312c72e4cf798aa078268bcd1719ed346e68d900d16f22df40334fe1a0623f843195031a062347c5c18b77205d40c65bf902b15d140be5948d0aa05b31741864fb198ba3ec2815d02b205a03cc51b83f4a05b40b44c1895101e540b60008a5307e940ae815902d00021ab41fa502d9306) (q (ReplayFast.packedGroup 6 0x2628f6c03b0a121f026a1c03b134a25ca796cd431e592f86412866317c1354e412850b1aa547ae4128478a3d3209424651e7904a242a6bcc659081235e28f2c6590226354a8f1c65904dd478632c8b12a3bf19643c151dd8cb202128edc6590585476632c827e99d3059c4898ce89987059c2f68cc29e37059c78d4ca582ce14a465251d782ce2dca8eac1671665474e0b386b4a3a315240ff8cc2a39f15240988ca49b3f15244398d9ea39b152408751cb8a921a4a8e4c54912d5471e2a48036a38b15241cb51c38a9212fa8e0c549098946fe1f883ff198537061f8808d1b812e061f886fd170146f61f880db1b3d46ee1f883b2a3730fc415451b787e225928dac3f1058946ce1f880c89f6b03941b28fb4a363039418e8d52a35f039457551ad81ca1d5a8d5c0e504c530c65588989186146a655885f71af1469e5588a0d17c13996558856b1cc946965588298a3472ac43aa51a195620dc28cfc5e9051a3702858c5e90fc642c2643c5e90b96321a8cec5e9090e2e028cdc5e903ae367a8ccc5e90599465e2f48a5a9f03105400f8f80a32b10543308ce8a32710541c990b0a323105443c8c86a31f105444f8b80a31b10542ce518b882a072a8c4c41501ed461e20a8a6ea30b10543d250518e4e0d1c82851838e4e19b483e4d2f8e4e0f846974bb78e4e0a945db4fa58e4e0e547d251818e4e247a8bfc727158145f639383d2a2f71c9c4fa51798e4e1cb28bbc72708e945d63938880a2e71c9c2bd51718e4e18128b7c66707f230c28b6c667002635e28b5c6670d1e2eda8b4c66704fa39928b3c66713e23ed28b2c667134e354a8b1c66716a945863338888a2bf199c17c515d8cce1dc28adc66702bd45663338a8ea2af21f41678354a2ab21f42608542a2a721f45678d1c9fb72ba43a9844303114026574875320123f6a8a8c8d5141633a28a7c8d5001a330a8a6c8d5152a37028a5c8d50c4232928a4c8d505d6321a8a3c8d50e8a367a8a2c8d51245450e46a84eca28323543b0513f8582414289ec9171cc944ee3eb8e64a27307d461851378bce30c289ac37d20f944ce2ee907ca263082c6bc512f84f22f82896c56517c144ae0ad8fb4a25315447da512791fa3ed2892c6411f69448e32e8fb4a24328c45db511f83362eda88ec58b176d446e0288fa4a23322ac6a9511780e6354a88ac6031f01444e2888f80a22326b47c0510f82e233a2886c37519d1442e2b38ce8a21312046e0510793923292882c44b2161440e58890b0a203013485850ff83b2321a87eca71190d43ee0488b80a1f30c4c5c050f78d92367a87ac21314e543ce4aa80bca1e326542ec50ef824e0f3a876c4c10291345e2be8d16a1d7288c68bc4891a2d3b7670f8edc9f9f378c3a484d3001e175a7face0d1fe93e466fa8f90a00f401c7e74f259c0e3c927b4ce071e493dce7068f729df73bec8164e479bc6391a7c6ce071f193d366f38f4c9c87378c7214f619bce36fc6db8f611ed13cd66fa8c0519be3cd27cccde71f314076708901c9f47378c7d14e5f9bc6397a7dece0d1f7937e67038b2a9eaf379c7ab4f179bf23c5a7a9cdfd1ea543a66ff852aa1cf37fc46950e59bfa000a871ce0110e143867068b0ea1bf38343f050dd9c1a1dca86dce0d08914366703806aa1af381c1d650d59bf20cd2869cdf90a4143466fc88c8a19f37e44df50cd9bce2b12865ce0105c143266f185d6a18f378c53c50c59bc61b5a861cde312f143065f189f6a17f382438850bd9c120ca285dce010b0d42e67008a2aa16f380414f50b59c020652859cdeb028142c65dc892ca15f378c49c50ad9bd6276a855cdeb0c5d42a66f388daa14f38442cc50a59bfa15a2851ce11110542866fe8914a13f37f40b9509d9bfa0dda84dce070f214266703893ca12f379c24d50959bce0292849ce070b2d42467038b2aa11f37fc4d7508d9bfe045a845cdf508ad42266fa8b1ca10f37d412d50859bea016a841cde70e2542066fa864297032e04280507f9c222cc283ecc07101141ee64c80d4a0f337ac14850779bd6061283ace110db541ce70880eea0e3381c5a3506f9bce04e2836ce07044141ae703860ea0d3381c21050679bfa07ba832ce11075d418e7088796a0c337d4051505f9bea126282ecdf51551416e6fa82a69ef737e426450159c1a04325edce0d0bf9415670387aa9a4b381c0144d1b9bc60aba7ddcdf5106d34a670688a49e0730144bb4fc39bc628f27d2cb81125d34be5dc896899f7378c2c94cff9bc61a5a7a4cde30355414661a88d89d1337e40684f459bf21afa681cdf914c93ae66fc88629a5b36ac0434eb19bea1faa82bce0d009534e66f181e49f0330d459d504f9b22413a69eccb11c0628827b5cbb90aea372425181ad1ed224b47b583e6a037329c80d4ec79bde3b1a7f3cbef1cf13ed65fc82589f9b37f47e64f3b9b923cea7c1cdf51f053e166f78f849e330e8478c4e7b97de39ea6a3cdef1a8d3a866fe8ea09f3b38447ce4d119bce403a6d4cc751b51354e6b18d529ccb364c7324d019c2234027f2cde71fc935066fe89851aee17825ecce0d17b139865fb8e609c7f329c71f4fc197ca16e47e04d2b9b923da2815d02b08c53f266fe8bfb17fe0fa46af85e09dc7329c6e4901a9c3b387477185cd1f920a02699ce0d072134d66fc8ac71426089435f503b98ba) (ReplayFast.packedGroup 6 0x48d2980c1d1246943c68788e9d25ff480472a52fd86c22c9c09692cf1eb228e40f48ff71b7e408297dd0ef0916395297cd0af149a48e297bc50509164bc297aceb521e647c497992db1c314bce75a90f323e2002c70c52f1a3f23952976d20125d94bbe7b191ff174a3462976cd1d25ca454a975d0ed169e47e45d28efea5d32de45be92e79652486a972cba51dad40de7f990371fde4b8e879902ca5c3274493252df963e1d8c6944e658d8a399296ecd9d24c94b6e5cc8d5f222d34de3a78d371fb23c3a96cd0f31fde117c8fa8eb51c323c9c8f88eab14ee08941418fbaa5af3fbc7a38fab044a3bc296acf8125a7119c84c52d18156431a967cc99192a04b47614f518b3e3d42966ccbd2597300c7ad52c9a1ca3d4c2718ba2a58b4b1495552c79d963c24962c16f20494b0e87792c19ca63a42946cc4f20624a345bc8b7d24354afe65e8689257b300c81c52bb9ede3b2c0108ea8a57332f49584ff1989e3fcc81b8fef1fe24ade87992a2a5633b3495852b595ea167c8d78e1b1f0e00846ca913ca56732f495692b198063a5a957c8dd211d4ab676692aba4ea3c12954d1f1163e3e6a953d289169e2ecc5d592a723fa4a32953d2011756347293ecddf010217e484f527998022fec93c91f0a54b2fec5fe906d0fb241aa93dcbb3176249ec9528bab1a3231f45d991ff24f649f2952d28d1ec54a8e11d8f010cea4a8674f904aa53f3434946914ea53b3b647aa928fa51e388a94dcbab1a324a245d98bb123f23954686928d1d763b5c94cc6751d3d4a5e9448bb123f2454c8aa8ed71a1a4a5674e8ebb25094a4e6178c2d25233e1c78f928f99c6387a946cc5924f9314e7968f211d3a2eac93d8e911ca63e247ea9276a013402462987530ed60622629cc4d18a6342a945d1f91a394a2670a88c71eea3a74943cfd5250b19d47905283a3f24552940cbb317563f5471286751fb63c8477f8e9d118e2d3a93fc51d0aea430c6a58e28a4fb396c712527b975643bc72a5279831a2f7c513504b9756412a93bd2011ca9384e5da8bb320561fdc1328e12a4eb30bc616859f1dc949ce9398bb317622eac9008ed718fe31f48178e551cb549ce5d58d18a0a7381c8294f1399623c4a73acc051bea39d2709cb2900ce384a938c6831bc62fcc7c98f6d12713c8e7038f229e3b37d46028f1c9da7301466b8ed2a1d7019c2ad89ff15d2110c8754d1780ce156c4ff8753008a345a7fbcde71b8a3fda937cd911bde10943284f9b9c1a30947cd4f679c1a3d9a735cde319b639aa726ccd91c993b26619816715863b22936c415099a41ea781cd670e4e01543bb4d659aca199c3e38f02a4d7359c33384510eed49a661988d50a5a3b22933c8d510d241ea932cd6503d63c0a931cd6704a61dda930cc3302663b2292fcc3306863b2292ecc3301663b2292dcc330e4a3b22860c74d2181403e6f3881f0aea403a80ecd8f2039402e4218b9920153dde6f78f769cef2f3c5f68e769ca330cc37d8e50a4b3383c15c52579c1e06da92acdf319560702929cbcf08d549465e787faa49f2f3c597524d9c0a32cc063524b9be62752924cdf101f53b866008ee09e9f30047a7524797f6380c2e0524597f6380c1ec52439c0a2ff450d52419c0632c433e523f9bca2e7c4c5523d9bca2e7c446523b9b2237bc03452399b2237bc2325237979e2cba91acbcf0cad48ce6c88def04cd48c66c88def0ca148be63b8de50a7137ee6fd8cb50bc948b66f78ca70ba148ae6f78ca714e948a66f78ca703b9489e705840ca44b381465986b89cdb378c73652239c0632c414952219962380c40e4df7995a37dc65b8874a43f32b46fb8cb705cd2e8e6fd8ba315e536965ce85490c2636926d4cd6107e20a1c6d4521d9ac217a40be8da8a437019c2ad89ff0ed643aa90ccd6111aa203c6d452179ac219cc6d44d51974635426e8cdf1195237426e9cdf11952374a90acbe3104a067c41a521397c62ac42c68834a4232f8c33386911069483e5f18a35106948366be88f3049934b66028167142a34b2905cc050a9219c46965209980a0fc41428d2ca40f301446a880d1a594816602847b1a59480e602817b1a593f7e4c881fb1fbe1bc43e74e279322389c0fd4e1593223f7c70a4ed783c23b5c3694f639ec607827bacf7503c148060f08333079d47fe0f0851f0b6d47f6178887d0d7a150a68ec2f110fa216c68e4eff85e21af40a44eeb869a12dc05d88511dd63bfc09785be9dff23dc77f4f31869a3cc44704f559eaa0d32741c34d07aa0d6a81cc435007622a44b94e8d886a0dfc74690389eb710d401d8e8d0f813a3e74784349d2f3a5c21a503586fe15c481a8ae500c13af61bf803b1d7a137277bc37f0a1240e2682cd0506fd40de81b836b06fd3bbe0bb82811dee3bba6a6c1770502353451d811ea06740cc15681769dab05dc77b8ed499f333e438a82809e8f0a047a38d4c9d0b0c344058e85083e3d6a81ec30d010640f452b813c9fa30c344498fd11d053aee1868ebb027947ee36981270f6147e601786d2a3ef12dc05d86a511a13bb677684b69e1702ec4288f0b11a13e1e7c380ba9d7f3afc3258570a3eb1fcc2b850419016020c7429040a3e7202c0418d21168612e28f8c80b168602f27d5cfab078e202a778c0831de2348267ec9d311c233f431c4ecd9d9a274a8f7c9d3009e)))) (q (q (ReplayFast.packedGroup 6 0x3a7497f5437a7a6424aa1ad22b204a39a2a19cbe9286304fc857542f9e5e406aa16cd0d18ba4bfaa15cf210cea08ec8798fef1a0a33946739376a8533c8433a823b21e63fbc6828ce519ce508271bce371a71509e2d484171fad4efe6c393bea5c74adc79392e2a84b2eaca0fcf210cea08ec8798fef1a0a3394a0f54238d8a3dbaa10c5a9082e4dda94ed35925620ef445a86072539507e6739378a83b4e449e7541ba402455295bc74f08be3ec47a38f27256d50660b291a30e2e41c482a86f50e7e3d02a0bc1bf1baa3aa29d9ccab195a02ac9d9541597ce361c91d4fc798e632b46548fc6a82735549848a5127862132a08c7ff17d22e4c8578ecb1eaa2bd45f48fef1f5629645268f4724723c5ca07d32919f94e863e2922c9e2f2e4c5d48ba71bc218b478b82651c06356c89153ef975e2eb43ff827327de42ba86cccb1196640b486c93d32741503615191f4a817336c99554099aba21ac89154078c5a3e8aa02cdd9026e475c83954038a963ccaa00c74f08be32ac6568fef1e4e341465990d10f2643529c7cfb11e5a3e2411d90f3271e3fba9ffd3b923323c829fed3b7169e3bfa9fdcf270a463aaa9fccd8b20dd4fde6aa9382a7eb0ba486d53f3a08a42aa9f8cd57173f2e649aa4b8d97d209cc3ff8c5b18a233fc68d8fe5171a18b45c88b9f21d54fbe7f28b9103b609929f6d3371d394fae6719240a753035c7b793a91c3d4fa66c4904f2476387c0108f6ea7cf32049e7cd051e4246667f793e5a7ca19d29e8c74f08be3ad48798fef1a0a4ee495e8a45156e1e649e88f26a7bf35545d58d051fde2e9c7258c5b1fb62e4c7008ecb1e124f7c89193271c0646649e793c8a7bf2fa49ef53e5a1e608ea9f1ce030bf2448c6ae9032a6d331748768f2126d14f8675390e0a78f32ac65490811c124f1a9efcb930ffe2ea45d38c5b18a2106c857862d21d6356c88b539595ea2fcc5c9939524754f7670185f922464f6e6ae8e18a33332ac6548c5123314f667658f0915ea3d545d38d0d18b6392c87691551fb635546c38bf31726448c91d904f18763f5a9ebcecb1e121ffc74c8d4508be32ac65683b1066e42bc67e8f271bc24eca9eac73b1c7643429e9ce410ff13c467888ea0a7a34d649588cab195a32c4659939127423b6439d86cb1c7643528ccc2d3233203329e7cecb1fb238046558caf195206d415b8a4519fa4d8c9dc932726c2273c3ea8ea120660c844a48ea9206a372c20e90811f3a41cc1b389c31baa45429e6c41d21014f2e4a6821b26ed3296652885ea22339bc0969110a33346647738da3210d4f266568ca91e0e3eaa9e3cd85246d4f166b89116a74332b465493a0a787468c5d58d551b0e459c91d904f187630c29e0d35925623c1474e93b115ea36145f6923aa77f4ca491d53bd8c5a09929ddcdbf20e54ee67ec8e991a094ede62e8e151ee94ed66828feea7671b2c8694cfb8fda405267fccff17ae33ea9d8d35925623c249558ecb1e423cac33a823b21e63fbc68293af99ca339c7a853ad9726346a9d5cc251d0d4ea65f393a7824a48e29d2c6c527354e8e7ca91f0a7433c1c8f8539f899e4e766cd913aa73735545cd9122a73330a489d53979b1605bc5f28e78a72b35c4891539397da48ea9c0caf519ce33949bc9380a723339c6728f552716388a950cd0d1c5631749c6538fa71e32049508d04a71f34347158c5d1e423a749c6ced7174a4bfa78fcf1f1f0e4e2e6158e1ea7132d3c8fe9155270f2e948fc538597ca3bd29c1cb9b15ae448a9c0d38117ce48e29c0d37915ea2f9c092923b1c3e35cc6b88e1b26ff035c891937d97be44ea9bdcbe7137648e29bcc607077a4dde70f8e1aa6eb32ac6549080a6e705bc7ff936d120a48ea9b8ce33210d4dbe09f8cfea6db167c30383bd1dc94dae7958ecb0c0e0ef47eb8f549cfb19d46828e7d04754da674e92009cc32ebc5d68c5b18a23984875823d19fd4d9e62d8e4b18a2345e7ed8b7916fa2dfc68b5365a4023c8474e536399764b2a9b0cecf238631446d18f82a6bf351422f8fb12066386495bd2b71a094d765f4813f1f854af6344935919764af29adcbf1096a2f6a9accfb11fe640dc7f792b6a6af32bc6548ddd21494d562ea9116a56332ec958535398063a3a9a8d0cd269f476c482534d9b16494a9a5cc7f18fa451a9a4cf6f0d114d1e7ec8688a68b2ca4033902b23354d0e3ff8be9225a235c7a453418e36430a99fc59524594cf63d18cfca6772eac5d88ed71a314ce62129232a66f3cb47904b839902465283dcd6707e20b6c83d4cf7a03e33dc5c19146a66b41cc7388d32a66743bc999928d22aa2a7472a5333a3fe454c54e8d18a6631d3c6018e8d1d1e3a64344532f87e6260496f8763184634047b783571c3d4cb63659056a6571b2c8705329929a086c7eb53279de23fbc3a78d0508be40b475a8eaaa16f3ccc87290b709c60e648ba8ba2a16f3ccc87284e3216d4c9676b8d18a64717e418490871d42237463d4e7fa3fe3462690cd210016175473f4d4f9a9e3482990c3ab208d4c7e7ac9046a633480468e4d79a3b641bc6bc83ef26314c766c29234a6373c1476653198836492298bcfd3262b48d442590aea6273f4c85752c99b364b22988c8f904aa4c3e70c8ef0a61b1bd4834530b9bee3c1a984cd8720dd4c1e31690eaa60b42bc42593039b0a) (q (ReplayFast.packedGroup 6 0x522ea1c93631e563b2c7848e9918b6315c6e48ee31e461f145b28e03229235248918c8b1ac2425aa34cef921314966a1c93690cea08ec8798f2b1d32351422f8ecb1e12502470c93b7174a43b48fc81ad24562d946a4946d0a624d8c5a78caf19523a84701899b273644348ab8dc928722e6c038855f008614c49b18f2b1d963c2465f8ce31ede0ba42a086c52226426c89192211ac2405c92c54099736502292ccff7212e0e0c92c5481a6ce2fa49d653759e563b2c7848af51eaa2f9ca1c94891ede387c6c2904ea9132e6c5f38bf915ea1b1461491231aea35c4896813524614eb69d69366a8734d8ca1c8f2b1a1a317497f8e9d1e4219d411d8e991a8a117c75a948926ea31cc795948119fa343462e92ff1d3a3a6462d8c57195a32a4a34933728da0b4c722910d0b2a48ac00487c51f4e452438d90c6a91347c4639948528fe33f4a349336a507393c84c54699e563b2c7848af51eaa4ca45fa8d8524754dd6795948119fa343462e92ff1d3a3c8433a823b21e63a646a2845f1d6a3b2c7aa8f0925522fac755937517d651a29bad33728da135c9ba854d08a63aa470c947125061aa47eb53759a1a3cac7658f0902de4edc5a78f8326ea0e2470491fd1b1648daa40d4852901521e49d90991c9e48aaa42cc731e563a64a42871b1c2e431c3e6820129064652a42cf2b1d32316c62b8cad195243f464391c11cde39147ca910ca9073a9c7ca54819e56343462e92ff1d3a3c8433a823b21e63a646a2845f1d6a3b2c78480f129023cac7658f0915ea05bca3a5481a66e51b40d9835927663c9ca3f8ca321c234cc4568e09245600247d38d3129021dfc7008eab044a19bc8305481a8da0d64a3f8ca321c23cac74c82e9221a157c6868c5d25fe3a747908675047643cc7658f0904e6351422f93b7169e424ca40946d0abe426484981b327660d647958ecb1e1203c474c8d4518b6315c6e5901b00121f147d391490e36150431890c722a2328c4cd8d331c12107496c54819d525204a368359034a3cac74c8c5b197e315c65d8dc91dc600243e28fa722921c6ca3b90c70712328ca3d5481a3fa363c4cd8e1906423564837547fa8fe1c6c0d6947d218d51fe7958e9918b6315c87e90ff1f4e38e4863850d245551f6716922aa8f74134699547985d2150409692d4a8ef378c38d9052a8eb2f9ca39cd8522234c0c05a9230a8e330947958ecb1e1226045f592dea507366461284cf0f4644eaa2acf2b1d963c2457a8f55276e34349df94552505519e53b8f529f870c7c8634e619e563b2c784816f00724e12a1dccf321314aa67958cfd17d63a646a2845f1d6a3b2c78489812551513e4c0816f1d0e0afc9285455a6524deaa20cf2b1d963c240b78d8b17ca39e25c6c8f907123e42a1cd363276e2d3ca1c8b8d26c650e49db8b4f1a1a510472a8eff28aa4d9aa20d439276e2d3c6868eff23fa4d9c5ca8f2b1d963c243ff944119fa2fdc0da8d1a971b3bfc9b38be9276e2d3c77f8d0d1caa3cac74c8d4508be3ad47908675047647c48798ecb1e122bd47aa8c5b18ae32b46548b8d17d23cac74c8d4508be3ad47908675047647c462d8c57289e3cac74c8d4508be3ad47908675047647c4a1d8cdb1e563a646568ca91b923b8c7b380090f8a4704a319150a8774cdc7958e991a8a117c75a8f210cea08ec8f88cdb17d23b2c7848af50ffe3d546568ca927d23aa41b0943b1e563a646a2845f1d6a47c442f8e411d4e1fe49d19460a87727945ce943b215d513e67e944f1e563c8433a823b1d32351422f8eb523e22fa47658f090ffe4edc6568ca9076239848fc8fc3266e372480d800907ce3cbc8e0855f1e0e13fc711919518461504a2594672131513e75588f928d24cdc6e4901b1e4a1f141f38f2f232a513c8a44b8da3fa2e347958e991a8a117c75a8f210cea08ec8f88cad195251c47958f210cea08ec74c8d4508be3ad47658f0915ea3d549db8d8727d240fc827923124de3aa48fc8e1f1bda3f7c88893a2a8e34cdca3682d306b23c1c9d1946e971b33f49df933728da0b4c2af8f071c0617e427f8e191c4644346cd8c230b2a44ec91587a30f8a3aa48a48541213238042a68eab07622e32a37c4ff221951b67958e9918b6315c7978c8728d706b491551118a820ba488854699e563b2c7848af51eaa4ca46c2923aa8cf1e8ca32c3611d513f0e1d88be91e563b2c7848af50ffe3d54994944b24722f7c5268fc29d6710746998eb32101518e27f8f06a8c3424c27f8ce8a8bf505499b545d9b6a406a730c3b11cc1516e6c7906ea8b3194c84c5455972a379c7958f210cea08ec8798e991a8a117c75a8ecb1e1209cc3ff93b717d250cca2a91f91d5651645f48f2b1d963c2457a87ff1b0e515aa2cd337035a48ac00493611c02114c2a68e191d5235646c7906ea8af48c452690aea8ab2e5415b8d1aa77f2fd49df54538d521e8c7eb54519a22322c84c544f8abe51362a09098a8973cac7658f09130240546088bdaa8931a7486954479d6634caa22ccdb1a5637247b483e71ece2e0aa21cecf210d51065ca8f2b1d963c243ff8be9287642baa1fc14721a150f65fa93e8a8772fa47958f210cea08ec8798ecb1e122bd474c8d4508be32ac6568de1149a235c4738f270d96434c0d98a431e5e3a9c77190e1266e2f8c6c892311ade44b2a1ccd0d18ba) (ReplayFast.packedGroup 6 0x2e748708d3305d234c43bf910d293238646ae91231c0649746ea904ca91b33f4a3f8ca3173a5234038855f1c0250e47958f211d3a4a849b18ecb1e120fcc7aa8e991a8a407c7488cbf1aba448c70182dd21ae3dbc71185131916387c92e91f51afa36dc6d78dd51d52495c354873d21665224831548d9c321f9c12a8ea922aa3554a2d54899b06399a9ebd3db1c0231747958e991a8a117c75a948b23e208ec33a8f211d3a48047d5943926c63b2c7848af504e63d546868be727d23aa43f383611c3245546ae9308a7b74dd4a1c8f2b1d32351422f8eb5291647c411d86751e423a749508fab26c63b2c7848fb127b64dd4a1c8f2b1d32351422f8eb5291647c411d86751e423a749508c5d24023eac9b18ecb1e123ec46868caf19524f5c9b193751e563a646a2845f1d6a522c8f8823b28723b2c7848fb11aba52249b1937528723cac74c8d4508be3ad4a4591f1047619d47908e9d25421c6c7658f0915ea3d545f393e91d5252345ce90c71c6a157c84c85411c3e361482754899f1251b4a3f855f173a522484953d79c324f5c8aa8d5529263cac7658f0915ea3d5480f8e9117ce4fa46c38ea9209e48c49378e1f1bda51e473354939f1251b4a3f8531173a522475053db99fa2fac9ed8f2b1d963c2457a8f552652361491d53db9f1251b4a3f855f173a426484985411c064434891899b27b552267019122a9174dd4a1c93631e563b2c7848e991a8a117c7aa8d0d18ba5024a458cfd2912524ca4a946d28fe328ca208f2b1d961f9ca4c8ea91c461e8ca3854419c3243cc11d86751e423a74900944117d630947958e991a8a117c7658f0906c24c44754884328960f04a275441a8824552a49cf2b1d963c247aa9439291633f4a448c2528122e6c9ba8de326c63a646a2845f1a1a3174a49946d0a62010c2af90992126380c9cd91231aee358470e8e031e563b2c7848caf1952266c8508e231bb244ec3d18ea89c3b386491090f3047619d47908e9d24024a848aa871b028e37248298e1d07123bc2a4dd0171d5152265f58af529124ca47f4cf6f2472049470f548b9e563b2c784943928124dd45d48ba726c603c474c8d4508be522c7008fe91e563b2c784943928124d8c57a8e991a8a117c7aa8d0d18ba2f9ca4493e91ede3aa470f87e706c2413c70c8d8721e64a648aa4fe9a92a51b4a3f83591fd2328c8708d33115a0ba418f8e09245644340048fa7218a1dfca4c8e191a9a3bc4112905d20c21754a4d548ba6c64dd47958ecb1e1250e4a048b9b1d32351422f8d0d18ba522c9b1943917363cac7658f0915ea3d545f3948927d23dbc7118ea91c3e33646ea904f1ae2448c7018eaea917524ca36947f0abe0d64651909921264384a458e0305d24e6c886915513363ecaa4dca1304c9526601a94979bba4972a4ace0128724d8c7958e991a8a117c7658f0904e63ec46868c5d266e3e2474e823b240243cc70c87e704aa3aa48aa8d8f1aaa41ba94cc23b253248027d9d2011c323a748798fb31e41524e7958ecb1e1250e4a0493631d32351422f8fb11a1a31746578ca9266e3cb47c48e9d0476480495090f31c324f5c8aa939b1c0652468498ed11d414f5e7958ecb1e1205bc74c901f195e32a46d393d9a7b214c42af90a1213237742a0910ca7b33a447518ff724b340947334eafa1263b245005375a8724d8c7958e991a8a117c75a8ecb1e121ffc7d88c5d195632b49ba91f11f5608ec33a93691e424d9ca408e9d17d248049508eaf18ba3cac74c8d4508be3ad49ba91f1047619d47908e9d240250e49b4936717d22e4c7658f090ffe3eac9b18fb124b251947c4946d1fd23c9c47390aea4b350e47958e991a8a117c75a937523e208ec33a8f211d3a4a849b4936717d22e4c7658f090ffe52047d593631f62496462e8f2b1d32351422f8eb526ea47c411d86751e423a74900943926d24d9c5f48b931d963c243ff94811f564d8c57a816f1eaa4fa49ec8ea9291a386480b89cf1d9e41649e393d723e549667c4946d035a06cc2af922b27ae426400491f329164d82757ccfd015a3c9c0a3869d21a206cc71d846721325194a368f88a8cb50e49b18f2b1d963c2457a8f5527d251949ec548d9e1235748918e0305ba424c71192a9940233646ea8ec8a6eb50e45d293631e563a646a2845f1d6a3b2c78487ff276e50249ba92a926ea50e49b18f2b291a3abca468e011e563b2c784943928124d8c74c8d4508be09cc9db8b4f26d219d411d90f31c321f9c12a8ea922ae35546c7906e9d5f4d9c5f48eaf24b251b47f44eaf9d963c24a048e991a8a117c75a87ff1f623cb47c4936904764d9c9d690f3056e3abc70c52a999fa523c876936923f219d479681ad047651b491590f32552135c29881a5001238647558453195632fc6548cbb26c2420480b90bea91f4d9c0da9480a4b33b2c78494090ffe3a646a2845f26ce4eb409582b71e4e35342298ef09fd30d640d98f2b1d321b2c7268fe913be4432a46d375291a2fa49b3936924b23cb2a46d3751e563b2c784943928122e6c9b187ff1d32351422f93b71a1a5234a3692590abe4d9c9d690990256522c8498e0327364e242a08147221a266c6a6548da8724d8c7958ecb1e121ffc74c8d4508be3ec46558cad266e3cb47c48e9d26d208ec9509367275a43cc0958f270d96051c34e946921a5))) (q (ReplayFast.packedGroup 6 0x381437a91fd23ea47e47718383035a1c6ca2ad19307cd508e80b8d3ca88f405c70c5495933247d27f4cc471c3d4e66a478f2b1d963d547848be726d64efca2981251ae6387c7b7873f273150f6795948f1d32351422f8ecb1e124edc5a7943d27062b5ca048d611ae23554a298fe926d2455c33a8f2d1b9208ec8798e19292a511a7f4d48f1e563b2c78487ff1fd25202a1ecf2b291e3b2c78487ff276e2d3c77f9367172a2fa45228d1aa92b39cc80d5447a91e3cac74c8d4508be3ad47658f0914fe3d546578ca9202e3aa49ba8f6f1c46387c6ee90a11c0227b462384a91d553fa65229366a8a7523c7958ecb1e122bd45f3936b247550e67958ecb1e1226047aa86a3284e2fac6128b1f20294efea478f2b1d963c2457a936b247151c68fc90eca6eb1cfc6148b3f289b365489d548fa91e3caca268cfd26ea4d8c7658f0915ea3d547d88d0d18ba51c4639947f277e51c49ba8c7328fe3caca268cfd17d63b2c7848af51eaa50e474e93372652514c7f45439a8e250e49b19375288e31cca3f8f2b289a33f45f5948f1c023a647658f0904e6343462e920125421c6c70b8e43218e388c5f187cd1f4e514c8ca949500ca15046cd82dd220244ec6f287a31d520d847f29154a77f43cc11d86751f123c849df943d1d3a3aa4900836122a951c6a478e011e56513467e943926c63b2c78482730ffe3174a388f2b26c650e49ba944d19fa511ca118e9d1d963c2457a8f55195a32a4a2a8f2b26c650e49ba944d19fa511ca118e9d1fde2faca478e0117522e9c74c8d4508be3b2c7848273276e2d3c6568ca91846514c99b946d05a63c1c70185f927ba38645c98b971b364d9c132913b0f463aa4499836123ea455c3e18fe4a8ab388c27f8ce11e0e0b4c42f946d1d924cdc6ea943d1d5151c6879823b0cea4da4790936729023a741d892011de2153447c945b1d51514e795944d19fa308ca47943926c63b2c7848af51d32351422f8f55287a4ca4754923b0fce35cc70c82dd2275508e7658f090ffe3a646a2845f18ba32ac6568ca924024a84876936729022e4c05693dd1e4e3c1c0a3869d27a9511ea478f2b289a33f49ba943926c63a646a2845f1d963d547848d0d18ba32b46549409288e508ca4a94531d52372c3f383612036386400490f3238208ec72286751c463c849d2941b9d3a506aa29cf2b1d963d54a299470a91f4d8c9ba948f18e63caca268cfd1d963c2457a8f551d32316c65f8c57197651549b19375291e3caca268cfd28723b2c7aa8f091f62343462e949121e608ec33a8f211d3a480495094231f12385c7118c2b274a387c8aa854129155156a1b84ff28fe388c6158e1f28c24a8487e90ff190e3a747d391cb23ae157c99b8d23213250f4a2a838919e63aa485e8f9ca8c31c6c2a090c72132521671a855ea8472e6c5f58af5265248ec91c8d71024a448ca118e1ea91f3caca268cfd26ea50e49b18ecb1e121ffc74c8d4508be3d547d8948f290a523c795944d19fa4dd4a1c8ba526c63a646a2845f1d963d5478493b718ba50dc70193dd0bf213fc5ef8b931c32388c9b38c2b1b3643b470f913b240247e42a093291d3a4264a309336a90b43cc11d867526d23c849b394811d3a2e4c05692a1286e380c2fc84ff2246388c6bb8d5d184644ec6a69329028e3e24a309098a9233caca1c937529224d8aa30d46d0abd50de6568ca9286e3c1aa47cf2b289a33f49ba943926c63b2c78487ff291e4da433a823b292243caa26d44d26ea4d8c7958e991f6231746568ca928c25214a329461289a38049ba936319b650e47958ecb1e120fcc57a8f551d32351480f8e9118b6315c7f793db05a6217c7209197190e51b475387f91f2a43846998e1f19d222b44d48e0909fe435c7648513191635f46db8daf1baa47d48238ea927d21cf4796948920c95196879823b0cea4da479093671d3a2fa490094651f1251b416983591e0e3e5ca375461a89a4dd49b19485288d3f8e6398fe327a6435aa23cf2b1d963c24a1c940926ea4d8c3ff8e991a8a117c6868c5d288e3804a1c93631e563a646a2845f1d6a3b2c78482730ffe4edc5a78c5d0fce09542298ea928b6480474e8f210cea08ec755944522ae35546c7906ea88f3864879823b0cea4da47909481288a3a74108931124024e6c8aa5445a6ce0adca40545b9a1a45546aa945aa7d32f9c9f4544da6ea4d8c66d94391e563b2c7848fb11a1a3174a26949121e608ec33a8f211d3a48049509485288a43cc11d867526d24d9c7958ecb1e122bd40b787ff1eaa2fcc9d693e9056e3aa4a238ef0a88b3e24a3694450abe45548498e03273551369ba936328723cac7658f55195a32a4a268f2b1d32217c7208ea70ff23e54a30544d9e0e4f6c27f90f31c4608ec61586751c3e3c847ca8e9d1cde4a84329944ca7b7336c74c8d4508be3b2c7848cad19523c1c4f28b9d27b9522e9418ee2a88f1074a2393c6a9233b2c784940917363a646a2845f195e32a49ee94911c314dd6a1c93631e563a646a2845f1d6a3b2c78482731f62343462e9375291647c47d5823b1fde19d47908e9d24024a849ed8e0127ae3e24a3681ad24562d94821948d26ea3cac74c8d4508be3ad4a4591f104763ec49eb8f89287219d47908e9d254206b491580091f4e51b41ac81a527b63eac9b18ecb1e1232fc65d947f1946) (q (ReplayFast.packedGroup 6 0x3cac7658f091f62343462e86751f123c849b48e9d26ce4e5497f4eb3995632a466d8eb2a7bb50f4a478f2b1d963c247aa93dd19fa509c5f58c49277e4fa49df946d1e564f7467e8beb291e3b2c7aa94271e1229fc6e5937d1c0241547018fb71ede308ca25537d97d63cac7658f55284e4df47b78c2328954fa6754932f1e563a646a2845f253231cca3f52999d6a343462e91f125324fa27dbcbeb1e563b2c78489811eaa3a6470f910d08b2375480a8be324b94efea1e8c491e564f7467e93bf291e3b2c7aa94271d32351422f8eb51a1a31749f0933704763a7487991f124024bfc9508c730e363edc9e68c7318ba3a7490090f317d63cac74c8d4508be3ad46868e0129163cac7658f55284e3a646a2845f289618048068be31846386477e8e231bb25252a45ceab1f220e247309154a79b3aa404d8707289a455475589cf07124f327dbcc73291e3cac7658f0914fe3a646a2845f20aa0d7406b8e191c4633847db53cd9f4e430aa4ac6fb24bd40667938ef0a7d3026c9f49155074a524671c8ee2a7ab4f547834c49a87a3cac9ee8cfd277e2faca478ecb1eaa509c74c8d4508be3ad47848c490cea08ec8f88f2d28da14c4a48943d18923cac9ee8cfd277e3cb4a3681b31d32351422f8eb50cea08ec8f890f3291e3b2c7aa94271e1229fc62d8c571b96406c3e29149203244349be8dd519c2380492e8e0320a95246754932f289b43cc7848caf1c021c1c4d58e191d4a380c37d8e231846513280ccbeb1d963c244c08e991a8a117c7b78fbd1c161fb47938acd0d3a40629bec0051e563b2c78489811eaa3a6470f910d08b237545ec8e0920e54efe5f5948f1e563b2c78489811eaa4efc09281bd1c3e3ef47b753dda87a523c7958e991a8a117c75a8ecb1e1229fc7aa8d0d18ba4f747e391f11f5608ec33a8f211d3a48049f0946d25fe4a8426b81b30a621c6c0d6922b0f8a2d941f38d4926fa31747958e991a8a117c75a91f1047619d47908e9d24023eac7f7948f1d963c2453f8f55292252547d58eb5195632a4700900d279a47caa4acc4720da387c70282e9203252547c0537d9d524fa49be80d7292e336471153e99f563ad404d8707135645548f98e191b920e247ab500d9a1a2a8c300944722a93f5e59f8a4f1fad4f867d88f891b0a514a7e3ccdb1f8e390c42f831f27c14f76a1e948f1e563a646a2845f1d6a3b2c7848a7f0ffe3d549db8b4f27ba51b426b8531105e312433a823b21e647c47f78cdb201a2e94a4090ed23f24fa49db8ba521da47e40d6922b0f8a43cca478f2b1d32351422f8eb51d963c2453f8f55195632a4a48948b1c0251749db8b4f1546180476d545da79a3aaa9f4cea9292e4df4700893101361e84692915723ea38141c18d3ea01b3cac74c8d4508be3ad4a1e8c490cea08ec8f893dd28da0b4c9db8b4f1dfe4d9c5f48cdb1d963c243ff8cad1952346c5ce89e4a92f380c1ae80d71c32525c71154919c06035c9ed8e22a917372c66d8c471ece387aa4ac9c3292a3c9a76dd44722ad31267958ecb1e121ffc6868c5d26d23c84a408e9d25fd4df662390551c3e2cfc7b753dda91e3cac7658f0915ea1ffc7aa93dd29024da47968be726d64efc9d49453024a35cc6b88e1f22464df47b753dd9e563b2c78487ff276e2d3c6868c5d25fe3bfc74e9367266e2fa49df8a4d19fd4e667018d24a87b523c7958ecb1e123d54a1c8cfd287a4e649ee9383281235dc6b08d711aaa312425486191db63cac74c8d4508be32ac654948b2922372c7938d4d201a3bc4773841d27d13b6e75493751ede388c70f8cd9149e3b6c66c8f2b1d963c241f98e991a8a117c6578ca928da06cc2988359276634cc6a68e091bba429c70090a09db73cac7658f0902de3b6c704945c98934f74a478f2b1d963c249c18d551ae235dc56b9399287233f4a1e83f314fe3d5462493dd291e3cac7658f09270635546b88d6128122b5c9cc943919fa50f47038e9918b6315ca458dcb2036403400487c507ce3bf47d3914522923ba438d9489291e381c7958ecb1e1229fc7aa8caf1952376485290a1244638046718fe8a91334f49ed9195218e328c7b34c499d524dd47b78e231c3e33645278c471a4a1c1c44e8c4920fe3824a44946d1db552261ac8d329f6f37747db86fb2382496a9f4c63d21013b6e7958e991a8a117c75a8fb11a1a31747c4933704763a748798eab24023c9c8aa83891db54f6e66c94659baa49a2a45cf2b1d963c240b78e991a8a117c7d88d0d18ba3e2499b823b1d3a43cc9008e1922aa376480b8dcd02ae04dc8eb90731c1251765f2924ea7bb4e64795948f287233f4a1e8e991a8a117c7658f0902de343462e92ff1d3a3c8499b8675047643cc9ee86191e4e52447e08ea8a7bb3cac6868c5d25fe3a747908675047643cc9cc9337291e50e467e943d1d32351422f8ecb1eaa3c249ee8ee91e563a6462b8c5b291e50e467e943d2732343462e92ff1d3a4cdc6e5901b0f8a45248a280091cde3e9c8068efd23663cbc7038c510e3651fc8628ca31ece34cc886841d1baa4974a118da0a7bb3aa49ba8f6f1c46387c66c93dd1c06152c70c8ddd1d92497409b8f2f28ba4d5aa48cdcb2036002482c93b2a7bb523c5278f2b1a1a317497f8e9d1e4219d411d90f31fde39547658f0914fe3a646a293b7169e311c692809b0f42) (ReplayFast.packedGroup 6 0x4554a0a8bcf06de2f848f3822d26053fa66b8923aa92f4e5c8fe547595ea05bca479475271d5226a47938f0e9e117c75a93b7253647e49ec937aa92b051c6558cad0d3a43444208a431c76451475384671c9a426486b8453244140369ac92b11e0a523c9c78d0d18ba4034a4a93b11d3a4bfc5cd935925623c147728bf5184a5224a4b836f23d22c7c80a549797363b942cf8bf5292e48e46b88125224e3c343628ce31c3552267728bf51b22468c8d29497247240546b789cd234d3b6e2a0871b218e1f3403291931bca523c640938f276e2d3c6868f210cea08ec8798fef1a0a3b6c2a0871b218e1f34032919317ea24747ef8d7f24760464a30836125253b6e8fe94611c023f92a2ecd8724615256a479495271d39162fc8e44a92b2bd40b79474a79f32049e74e45990232bc6568ca91d423e344e78efd0a824704722910ea7b3086c4a6942aa01b4d649588f05291e4e3c6868c5d1a9a3c249d88ecb1db23a7495e92ff25424d649588f0518ba4ec474e920121da512c9f492d597ce32045cd8c5d27623a74900859f291e343496a935925624aaca478c811a0a3fbc879823b0cea2e6c80f900d06de15748f393d929164d7a806c71b17ce167c7488d85247648c4827926f1bda3c347338ce30a820ba448e8e1b220242c40108e6f0abe444c7c390dd02da426296ad1551aaa4b542ae91671c061b144358e1b26be377466c92690ff2424c7009412a5ab361c6aa8be726b24ac4955948f190234147f790f3047619d45cd859f203e3a44a0a9231209e49bc6f68f0d1cce338c2a082e91c361b1401091671f0e213409692d51c023e3aa45c86b1aba459aa25d35925624aac5cd87f517ce2c948d187891b223614918904f026a3d043628c292896459a9e6cc8117364d6495892ab0b3e3c14a47923b209e3c347a085410d8a00848b38f871aba0d849af85f91f19512e6ba91a6a79f412c9e7548398e632b4654871b1c8e431c3e6820129062e0a69ac74f08be3ad469a90f2a53332ac65492989f6f3884a0e4d4da91e4e3c0b78d4ca7b3320480f8caf1952369c12a93d89cfb4edc5a78eff26d22eac73e537d9a1a317490092ff21da52029f4d36717e64eb29f1ccb11a0a4f8a9dfd48f271e2f9c57a89bb1b0a48c2772c59f0436253477253b58e9e117c75a8fb123e23eac95193b4a7532bd491d92391ae63624092913b252139862298f8ca92f167c5fa923b209e086c772532f843625347a0529991f2421a7ebc87721c14f863a7845f1d6a3ec475592a3264d34d67f78d0517fa2ecc5da8c0124f234d42ea8264a8ff3d541de8607251d51365f68d85209d35365f68d851cf14f061588fb8a7bb377470c53578df64d5aa1eceff26cd523ea478f2b1d32351422f943d27ba4f046a68c731f8e513467e871d1e4e43cc11d947f27c135367958ecb1eaa523c6a68ea91fae50f49e08e991a8a117c75a8f0923e208ec9f09299265e3cac74c8d4508be3ad4a1e91f1047619d47908e9d291e4f047658d4d1d524f8494c8fab1eaa3f5c9ee8f0914fe343462e946d28fe4bfc0d98ca3292e4ecc83485bb1e4d4cbe67e8beb265d3536a1e93c127ba523c7958e991a8a117c6868c5d1a9a31cc7e38cfd0e3a166ca268f2721e63bc411d867527c23c846e58e9d203648040048fa71a460e2473091549a9b50f49e093dd291e3cac74c8d4508be3ad47658f091a1a31748f88fab047619d49f08f211b963a7480d920100123cbc7d38e6f20b235347d58eb527663c9c29191f3083a3f0a6a6ccfd0e3a166c79391f30156431c8628ca3173a0e2497f9155292e4daaa26cc731e563a646558cad0156390c8638ce10f9a38d48868e3b189325c4869536b9aaa448a7e1cd3321ba328c7e153c1a7ba50f4a478f2b1d963c2453f8e991a8a117c7aa93b7169e32ac6568ca927824dac7548fd728da0b4c0d9853118923c1c701944d287a4f04795948f27ba3b2c9b58ea928da0b4c6568ca9036631247838e0306b23d547eb8f0914fe3a646a2845f1a1a317466d94531f2e43845ce910d0d961bec6a68f271c3216ec4d590689a9b43cc11d86751e424da474e936725fe2adc8918d5d1a99513667e87990e3a4d9c8768eff26d22e9433a91f9047643cca268f2720d21a7470290d098933a646a2845f1d6a32ac65691f11f5608ec33a8f2126d23a749b392a10f322adc67e8f2728931b2ca245453995a32a466d89e51e2f0b4c42f8f2f1d4e509e91588ad21c14daea1e93c127ba523c7958ecb1e1229fc74c8d4508be3d546558c5b18ae32b46548dcb203600243e28f2f238239bc82c936b1e0e380c8a4901919fa509c3cc871d26ce4da433a823b21e63fbc793869d21a643444b88e0506a6443483491f50df6292470c536b9d32351422f8eb518ba47c47d5823b0cea3c8474e920121da4d9c4a18799156e47cc67e8f27083a4daa80cccdb21c234cc365841d27f608ec33a936926ce250c55b9018a7f73ad49fd90f2a6d71b2c86e53c1a7ba523c7958ecb1eaa31749e0936b04763c5c74e93371b0a514a78bcf2b1d32351422f8eb5287a47c487993dd291e3b2c78487ff1a1a317490092ff21da4d9c5c98be9156e3c9c78b90aea78333f4a13879926ce43b49b4920127823cb29b5d48f1e563b2c7848af51eaa3ec46868c5d0cea3e24790936b1d3a31249d492fe9893))))) (q (q (q (ReplayFast.packedGroup 6 0x507c6408e7d29122eac9ac92b11e0a40349da938f249a4d9c9df8b93194249349df9489291e507c6408e7d26ce2e4c5d58d05201a4e3c78494111eaa3c24a448bab291e40349da938f195a32a49f18f070e76217c72087f921ae15045c18e1f19c2505c7645411a8224af2650cecb257a3284a448b931756523c6408d051fde43cc11d867518ba4f9c74e920126b24ac4782900d276a4e3c80f8e911a1a32b4654940f0b3e36147c0855d193a3c1ca1b885f1c023a9c7ca94131e1a45540df8c9e9f03167c5f3904f24de48c47868e671bda338c2a08f9505d2386c1278f81004204b47c34ca19db23b941d88119043625349f193e125221534a1b4c9f86c23e1aa09cb93291e4e3c5f39412993b523c70185f922ce385e6ae935ea81f523c80693b519b62e4c5d58c811a0a3fbc879823b0cea4e3c5f3901f1d2232b46548af527c63c1c169873b10be39048cb8ea70ff23e5487090d7170622b44d48c8b1d9236dc6d790471cce3614937524d98ba523ca448bab283e4f9c74e920119024d649588f05201a4ed49c78d0d0e3631cc7e3924d201a523c9da8fc7283e4e3c7aa940f1e1209cca47900d276a31cc38d8c5d29122eac9f38e9d240232049c793592562343470b8e43218e388c64e8c9f19421f3410d80211e723aa42a0806527b25182a07d40f257949367658ed9257a3b9408c821b129a385c1399291035e431c2a0806528c21f349ecd1931c020d846f28fe522a94efea47941f190239f4a448bab271e2f9c6c893e926ce1e243fa8b251726468c9df948f1b0a4e3a9dfd04f24623d0409a8c39187640146ba9166a83f52245d28bab26b24ac4782948f271e2f9c6c893b7254247e474e90ed27fe4ec495e8af5283e4d9c5c993bf291e40349da938f29124d649588f0525423a749d893b7174a47e4876941f195a32a45d5936717264f8c7838e410ff2217c753873b23163edc9ec943721ae3b642898cdb1f2a4cac92653bfa47648e49ca8d6f024a04d48968c412855507e9ac92b11e0a3a749d88af5291e4e3c5f3941f291e3edca448bab26b24ac4782900d276a4e3c9ec8fc71db1507e6c2923aa9134d649588f05291e40349da93b7169e343462e8cab195a4bfc77f8e9d27fe4ec47db8af529124af4a0f8c81277e4d649588f051a1a317497f8e9d27622bd4806948f27fe3edca4492bd276a4e3c5f38edb1b0a48ea9dfd367277e1e6455b8ed9256e336c34e86cb21a6290c75390e0a77f523c9c78e9d27621ffc57a8be71b0a48c45268cfea35f361491d4edb9f8e4a72a44cd0d18ba4bfc74e93b115ea09cc9db8b4f1dfe523c80693b526b24ac46568ca929123b6c6868c5d25fe3a749d88af5291e4e3c5f391af291232049df8d0d18ba4bfc74e948f271e4d649588cab195a4f9ca348fb1291e343462e92ff1d3a4f9c95190f31fde2ed46a68c8127620fcc17e8af504e61ffc9db8b4f201a4e3c5f3874f1b0a48c45268c871c0250347008fb1254643cc7f78bfb17fe1d3c12a836111f20e6c9af929327c247d46a08d99043a033c832540da3fa42bc9848fe517223564132935f0f865032a34ced9076202b408c93e1256e4a4c0a3869d21a21534a3451af9b0a48ea76dd3670e36520c6398eda990f3ec49518c2f185a523c9da874f08be3ad4a1b84ff1c36387c9d1854128b339bca2c54899a1a317497f8e9d27622bd43ff93b7169e3bfc72a948f201a4ed49ac92b118b6315c6568ca923f2522476c8cdb1f8e4d9ca198b9d13ca0b4c7208c870ff234966588cb321ad4ed63a7845f1d6a47c481693b4a77f343462e92ff1d3a4ec457a8273276e2d3c77f8e55201a523c9ac92b1195a32a49df8c81276a3494a478d0d18ba4bfc74e93b115ea1ffc9c78be71b0a48c45268cfe9a4b4d9c38d948318e63b6e7238ed9218e3b6c5c187cc9d73239c3f68eb8a77f3a749d893b7277e47e2a3ac54123254036a47938f26b24ac46868c5d1e0a4034a3a859f25564ec49b68e9d25fe4a8456b8c811a4a12a49f08b9b18ba3a74900935925623c14a478d0d195e32a45f393bd06de15748d791e722ce35dc6b08d5d1aaa4f349af91551c3637744f693c71c664282692cad718ba4d649588f0527623a74900936d2556167c9de8c8115ae2e6ca478d0d195e32a42ae91a3235e459c38b8d771ac235746aa8d2520aa4d7c8aa8e050682380481a8383279a34fc70d870b1bba38c485050639f6a02a2a46d3e926ce2fcc7f453bd97362f9c91d92391ae635c40928fb5224a3d049e6cc2922793fa63fa8b2523463fa48b3544ba76e2d3c6868aa30c0247f480b935ea5ab34ec8088d32a7af2e5468d4d4d97664f9aa0fcd0d18ba4bfc74e8e55291e4e3c3a7845f1d6a4edc94d91f9283e4dea806d35925623c14a47938f1a1a31746558cad201a353478493b11d963a7495e920125fe4a848768b9b19024f5c9ac92b11e0a35347848ecb257a4ec474e92a11a1a317497f948f271e4b54a47938f1a9a3c2476592bd1a1a31749ac92b11e0a4ec474e92ff2542512c5f38c8117364804876900d26ce511409593e1256e52540a3821116be36149e68ba9174e355489590af23ca4ef29e6d15511f242643298ecf278e280c0b58fff120a4f329ebced9184a2fd44e081b510863b9495b936727c22acc0a390d1036638d462e8e9d2402364468690c50712) (q (ReplayFast.packedGroup 6 0x3884a0e8e9d291e343462e904b25fe2e4c9f14c49995632b434e8c489ca34dfc640900d291e343462e8b95042206d415b812b27c24adc7288c8126b24ac4782900d195632b40a38c8d028e3204a4793592562398474e8fb71db2507ca084c8d9e123b6466d941f203648ac6db8c8d127643447a88e3b1c8d394695e8ecb27fe33f47848e9d19b6480497f940927364d7c8aa8ee31ca200243e28e6f1fae4542723c4ff24c13fa65d593e6a83f336c00487c51e5e39bc2af90e121ae21dc27f9150a82340340d6922a9cc3523c6868c5d20964bfc9f194091cc24d7a9bfcc81201a523c6558cad276a06b40da812b24564adc004869d20b2434c86886cb028e33f495e5449a91e320473e93671a1a31749d88e9d25fe2e4c900859f195e32a4a248b2500c63274a4591db26be516c7508e310ff2424aa24d3b11d3a4df280cd0771ccd516e70087e704aa516c7c34edba91e4fa46408e7d26ce1ffc5f4937d1d3a3534a0093a79a362e44132862d19fd3bf6a478c811cfa4d9c5ca87ff17de346a948cf651a6550065da93e6a72b52645c14bf7a91e4fa46408e7d26ce4ed45f48b951a354fa69ac92b11e0a4fa45fb9395291e4e1c9b3900d0e9e117c75a93b726b24ac46868cad195209cc78b929b25423a749ff8fb7257a3b6410781b507624f849f791f91caa2e4c86c53e9a7623a7495050d9a7c63c1ca1b82d31c0223e47979389203635546bd906ea7df04fc74e948f0e9e117c75a93ef21b234147f790f3047619d479053ef974a4edc5a78d0d1c0223e49f791fc9a134e1c9b38b9528653c5ea47938726ce40343a7845f1d6a4edc6868e2b18ba3c5c3ff948f270e4d9c9508e9d27fe4af46848bb1291e4e1c9b3812b27d232c4659902d21ae43cc329905928014fa674e948f176234147f790f3047619d47904d09a8a62fa409f8b9d215d3c5e8fc8ed71d3a4ffc95e929b1caa2e4c9f18f1704220adc9cd93e122aa37249d6c8f91e453c5e66d900d195a32a478b8f06a8a7514c8064bf7a72a4d649588f05288a4ec474e92a0a88b4d649588f05288a523c9c39367276e34343ff92a11d3a3edc76c8bf7275a39549b791f8a88b4a8474e93b10ffe4e1c9b3900d276e3434a388e5523f24d745ce8b9528a54e56a47938726ce34347158c5d276a2e54a4492bd1d964ffc7848e9d0ffe50cc76b5489a6b24ac478294890ffe523c9da874f08be4edc6868e2b18ba4e545d2940923f23b5c876944527c234246588cb3205a4fa48794d099d3a2eaca478d051fde43cc11d86751e414e569fe9367291e4ed45ca93b71a1a3954a1991f8a9134ec474e92a0a91b1ffc7845387a76e43b49c393fca53b3b3c00453e99cc23862a12c7ff291e4ed49db8d0d28e24ff49b38b9526ba47e472a524d97f6300414d4d6f9ade35b48965471a76e2e94a389480a01b523c80693b526b24ac46558cad249a509474e92a119024fa438d8c73253a2bd4784948d1c86431c6708cdb0f9a2dac8a88ed91c761c7462492b6a91b4a741b791e915ea3c242cf948f201a4ed49f48c73284a3a74950871b190249349ac92b11e0a4e3c5f38cab195a390c8638ce119b61f3470d8ed91c763ef470587ed21a64ada94ed48f253a4e3c5f38d8524754fa6a4794251d3a4a846408c5d240243b49269359256240349da8cab195a4d9c9f48799156e4adc34e948d18ba509474e920121da4d9c94e92a119024934a44935925623c14a47900d276a4e3c5f38d0d195a32a457a9395282a48e46848e0301ae0d748aa812525223c1c9af8efd019952367848ed919b61b2c8698a431d4e438277ecefd202d4fa6a448c5d284a3a7490090ed26ce2e4c94e924d1756523c9c78be727d252343c487f501ae468c9d38f40a53b509474e92a11902317490090ed249a52249ac92b11e0a523c80693b5271e1d3c22f8cab195a4a741de86070a2a4db476d92910ffe4d9c9f49019156e093c95b8e3b28915096926948917564d649588f05291e4e3c5f393b1284a2bd491d92391ae635c4092937f28554936a47938f17ce4934a08924d291e507c6408e7d26b24ac4782900d276a4e3c5f38cab195a32a47f48e471fd24934a44948f283e32049ac92b11e0a40349da8cab195a32a45c98ca10b3e3c247da9489283e523c5d593e719024934650859f1726317474e920126b24ac4782900d276a4e3c5f38d0d195a32a466d8d85247605942ae8c9d1e0e50dc42f8e411c023a9c3fc94131f2a438486b91551e1a382c702863106c2049482890350e7a3e1a7daced9015a4adc0a3869d21a221047208f071c0617e427f935f1c3635746cd8c231f6a44f2723d3670e3631cca418e431c8e431c5f187cd16d638ec8ca8e410a823c1c8688e030bf24adc9af939d1db223349f093bf256a4ea491d859f1b123e1aa08d2bd1d963c2457a8d8524754efe2a6946099432e4ca47938f17ce1ffc57a9239149a42ba7f4d24d283e3204a448bab291e40349da938f17ce4d649588cab195a32a47f4871b18e6520c7218e47218e2f8c3e68b6b1c7646547208c350a823c1c8688e030bf24adc9af939d1db21fb480a8703153e32847a04fe9a49a523ca0f8c811cfa52245d5938f17ce36449b393e917261e243fa8b251fd2468c91d93bf247132866cd9168a73b3c249ce8e22a77f35bc0928135200a31047a0524da91e) (ReplayFast.packedGroup 6 0x40529abcd0d276e4df40b79357291e4a8468693b727d22d3c5d28cff00123e9c7378ced291e4fa49be874f08be3ad494d92a119fe002482c93b325c61f149cc942a99db4f846769397071247f2676cd23218a328c18f90e0a6af47e472a8ba717524e0c6b88d5b04ca2f940e8923499ff05bca0e900ca7a32f943138feca857523c74e8a7f110a4d649588f05062241b439f942b0cde4f4275ccbe50e56401a9ccce310e9e117c6578ca91c0218049cc8cb1205a3a8475c539998b6315c8a44eb99c3243ca623cd8b17e212d491b53c19b864f028d2d00d286a407a9bed48f25423a749ff8e7d25794f7e6c592349c2f2fc405c9236a79332ac6568e0b0fda4b8c05590d29cfb4a840b7900d18b6315ca0e87c51e5e157c6929148a83b3a7491582b1204a3f7a9c3cd0d07124e148aa53d1817e205c0ae8f7aa8e336344279236a7d3523c9fe900d26b24ac46868c5d27d251c49b38799156e4b8c9e881ad0d3a4e1c76c8e21283a3a7490092ff1cfa3c229e8d3e928e2523c9fe93671c0e1d3c22f8eb525364a849e88e9d047619d47904e7d97263204a47879926b24ac452293b5156e4b8c80681ad0d3a4e1c76c8e211a0a3fbc73e800907ce470482c93c91892380c5c18e17224539f61398b93201a06b46868d2b1f7245546bd8d5520de030c8915387a01a32ac65686cb21a606cc797922aa7fb317487693fd270e48045d593e71d3951c69f4935925623c14a478d0d18ba32ac6569471190239f49b393df26fa1ffc3c487f5164a018c8d5859f1e124aac9d8917b234a476c0548d051d3a3fbc90092ff17523d3c6238d0d18ba4d649588f0527623a7497f8b931902523c9558d051fde4ed475c8009238239bc9e48f971c063d4470b91669d7340340d6922a988f3b649ae8c470012470482c8eb925c61a7486893c91c0a4e62623d00d035a34346958fb922aa35ec6e58d55188e41ba9bed48f28e2320473e936717d24df468d948f1d3a3534a008b9104ca18b467f4eb9a2fa2fa43f68eb91f7a22747a04c4781363e1a70bc6fb1c2d4f7ea479471190239f49b393e926b24ac4782900d1a1a31745ca93df0ffe1e2459291ab0b3e4aac9d880a91d3a480497f8ad72916459c9af8d771ac235548aa8c4726ae14c47978d2aa7bf51c4a478c811cfa4d9c5ca8bef27bd4d5e80b93571f0e386c59f93cc988f381c9ac92b11e0a40346578ca91a561f147189145202e3e1c6238e011d4242846769222988f311c82a8b3f1e8139466a99128a7bf346c9b35471a6b24ac478293b71a1a4e1c9b38be9254251c474e8b93276239543ff936f23f14a7694e9080a6bb16a420b8f40a5c71d3c22f92e2a8e34e1c9b393b71a1a4a8474e93b10ffe51c49ae92f0a91b16a422c9014a84b1c1c5279070a86b50d474853e9a01a523c6868c5d27d25094a468c811cfa4d9c9ef948f291a320473e9367284a403472881ad2456523c9da8cad195200243e291c11cde416495b8f06a7bf4af476593ff1e123a74139920125fe2e4c72881ad27be523c9da8d0d18ba4ffc74e92ff1d963c246408cad195200241f391c11cde3c1c70191231aee35749af86fb1706388c7cb913b184633f29efcd2b1f7245546bd8d5527be41baa46d48f291a4af49ff8e9d254152369ac92b11e0a5234a44948f270e4d9ca12935925623c5c9f78f17291e4e1c9b3942526b24ac40da8d091db23edc74e4d098ffe34347158c5d1a123b5a9f7d2a11d3a3edc76c83b127c2523c3a7845f1d6a4a6c8068273276e34346568ca927de43649f78d0d276e1ffc72a943323f152369d88e9d25414fbe950948f0e9e117c75a929b1a1a4edc5f48b931caa4fbc8fc4f17a9123c5ca125489a91e4e1c9b38d0d1c5631749da8b9529124af476593ff1d3a3b5ca469432a84b4d649588f05201a523c6868c5d195a32a4a128c811cfa4d9c9eb9449035a4e9c3ff8b251e124ec47658e9d257a4bfc5c98c9d1e0e511416953a7a84a523c6408e7d26ce4df474e8d4d28022fa49d35449a7ae50949ac92b11e0a512477e9424a8933c24765944925794f5ea479425190239f49b393e926b24ac4782900d1a1a31749da81ad172a4f5c78493b11d963a7497f937d0fea2c94031948b23b64d7c95e8c5d27623a74900859f201a32bc654945b1db6380c4cd91671c3635dc6148e649db73a8429894459e5e48aa9ebd48f190239f49b393b517d21ffc9eb5425a84a4d649588f05288a4ec474e92a0a84b4d649588f05284a4ec474e92a0a7d34034a478d0d18ba32b465493e9190239f49b38edb26fe39440d6922b00121f148e08e6f20b238c47838e03256e4af476593ff1e123a7490092ff1726448c6ae8d5526be455437d901722a2388c7548f9726793b6ea4793e9190239f49b3935925623c148068d0d18ba32b46548edb1e124ec47658e9d257a4bfc5c98bf7289252040d68b252456327400491c11e0d2fde9f48c81291e4d649588edb255634147f790f3047619d473e93671a1a317478293b11d3a4bfc5c98bf924023c2476592bd0b3e403480f8e91195e32a49da8bf717d206b43c48b2500c648ac8b991db0f8a2d947188d4929164d7ca2d8ea11c06266c8b38e1b1aea35846b48d711aaa30a48509155200a36dc84b8ff7045a04d46f29018a56f3204a479359256213fc8a88f9718924adc0568ed91e12))) (q (ReplayFast.packedGroup 6 0x3a649db8d0d18b6315c9c4949121fd4036806948f174a14149f6942ca01b47e476b8e9d266e122c72a4e7da76e2d3c9b390ed23f22e9477f53ef91ce3d22676cf0902de382420e923727d3363475452d386c24b4a9acca770c024172a15cc2724c9511ea238ea8a7370d7489152b78abe435aa47d48f256e4e6ca15935925623c149db8b4f1a1a4fa49d88fe902de33b48fe53e9a8564fa438d948f256e4e6c9f78c251a1a31746558cad1d3a480497f915517f22e6c73e90c719462fac6c5900d001241649fc859f1e123b2c01c8caf13821a8c971943f25794036806942b035a48aa9fccbcf02de44b411692349cfb50ac640948f1d3a412c6828fef21e608ec33a8d0d18ba4bfc95b920122aa355473e93e127363834806901f1d2232ac65f8ca91976003c1008ee7237238e471f8dcb1b8642fc73390811c024fe452891a1204939f6a15948f1cfa4e6c68692b7276e2d3c7f491fd26b24ac478293b102de311a73ed39b1a1a4adc62e8e9d240245549f78e7d1e123b2c57f859f28564fa438d900d035a210c9ab8d0d18ba3a7497f93ef17364e6c4218c2527d2523c3e68e3b27923c5a9abd0c7194648ac657d39b17d63434a158c5d25fe4adc90091551aaa4fbc5cd8c2519024fa49ac92b11e0a523c6578ca900121f1479790591c624f247438a9f2916459c9af8e0315ae1b1475092bd2932386a95bd39b27de3094a15900d27d24d649588f05291e2fac38d8d2b293600245ce8fa720b243149e4838927c2210c78b93b115fe513a78bcbeb1a1a317474e92ff179e12d45fc8e87153e025c8028fff045a4942a4dc71b1a5638b4863539ba91e50ac9f7939b1fd24d649588f0527624edc5a78d0d293650ac9f4871b26b24ac4a4793ef27363edc76c8f05276203c4a008d4d1e2e32048068cbf197634ac00487c51f4e39bc82c91cb1c62431c86293b319460e2497193e10c322f9431392b726ae34cca25904ca9374e5c8fe53efa85640349f4948f276a06b438d8c73218e080471c8faea8a731cc0d6871b218e080471c8faea7373434a158c5d1d3a4bfc5cd8f1715ae48045dc935925624e6c7848ed928a645546aa916702d621344028be51b164fe48129235219a2ce40e8923ea8a7167ca1593e90e364034a478cbf197634ac0048fa71cde472c86390c519460e249f094531c2251ea9cdcf171a1a50ac62e8e9d25fe2b5c9008c8127d24034a47940927364d7c8aa8be527de526c9f04f17a8564fa49ac92b1291e3c5c9be93ff1f6e4af476c9483201a4d649588f05276205bca47942b279e4fa438d941d00120f9c7d38e6f218e328c87082e9170640eca15900d27d24d649588f05276205bca4793cf283a002482c93b325c622142738c811f62089469a92a327cd40ee81d93e6a6fb3c5c9ac92b1291e343462e8e9d24024bfc5cd937d27c23424a158c81291e343462e8e9d25fe3c5ca04935f26fa4f84900900d27d24fbc8d291549a133c247658ed9257a4034a1593e91a1a2f940d6871b245600247978fa71cde157c86390c519460e2469991551c121dfc6aa8ef5212605ac7019166a7df0e2489d4f17a85640349f4948f276a06b438d8c73218e080471c922aa6fb4df47848ecb257a40349ac92b11db250ac6fa93e91e0a31440d6871b245600247d38e6f2386431c8628ca321c20ba47a88da1201a4fa4a1581ad24560024737871b1f4e431c65190e113520ba46998f2f0abe2d9475b91bb208635248e58cbf19763724811904d213237543188c8b2042425c79493959b5a411a9becd0d18ba3a74900937d17ca526a9bed155234b3434a158c5d1d3a4bfc9cd8e03274a3204a47940926be05bc9f4871b28563204a478e9d209634147f790f3047619d49f48caf195246947658cfd1c4637749be51a5a57a469400487c507ce3cbc7d38e310abe431c75090d7194615049ca549ba8563204a478d0d18ba3a7497f940926be37d480693e926b24ac465f8cbb0e3634ac00487c51f4e39bc8e58e31218e405c651904d293634cc76c54898b3e3ef45ec8e1b0b52338c786513b9b9234ac7af8f569cfb05bc62352b782de4e0c6b89236a6fb3c240b7942b1902523c74e904b1a0a3fbc879823b0cea33648d28f2f24b9514e56b900d28564fa46398d2b0f8a45147188b9d1c0e32049ac92b11e0a523c7c3901726be34f453b86011aba4f6c8958e1b1eba3d4aa4dd42b1902523c784816f281251c4a4d935ea8574fa49ac92b11e0a523c9db8d0d28564a8474e93b11f6e05bc4c094531db22fac9be93e1256e523c9da8c731cfa403295bd2b7271139f66e483891cf9514ea4793b518e6514a95bcd8b1cf139f66918fa71cf94df680693b71a1a2bfc9be8e7d1b92311c9c44e7d80123e14806537d97d6523c9da8c73195a32a47d391c120b2431c4f293c901562f8c97188cd1d0d50ae9ac92b11e0a4edc68692a11d3a4ec4a15948f26fa4a8474e93ff1cfa4af430c92e31f6e4d6495886a31db24fa495b905927654ade0048ee3201950ae9cb9388a7333a8c7ab4ced9b162fc473c4e7da6b24ac478292a11d3a39f49d84e499dc60e24724537da6b24ac4782937d27623a749504cffa3ce1aaaa14c73f1b2a2cfc8b45357a0ba41842ea891904c94df69ac92b11e0a523c3a7845f1d6a4df494d92a11d3a3edc9ab8ed9285230944c08beb163e) (q (ReplayFast.packedGroup 6 0x3c94a1f93271a563cbc1f3918b16ca410c6a487c5228a00248e5905923923b3c73791c11c7206b46e48b93205a341481b8d1f195e2ca42ba84a3030e3dac6b18d5b1e9a3d846888e292276353c58b87431b7a36b49eb8e27204a05bc0b591a11e1245943fa8df103fa43ec35389a9166a31a46538ecb0d1240e49f5918b194e3ac4a088f47244a02b472353eb9d623b34a088d43156e3d1a81ccb9317f22fa47a48d1b11ce235c4118f47200a40e4a088be3241143ee87d813b1bee48949f58f069e4b367c64b8c952572516c71392c7204a05bc8d08f090fea2fdc95f88f91e4a3f5c8a84ca1a07650b47484fd78a8242625fbcb93104642bc68d8de114b21e645fb506990460d748344e479f2e3b62a08cacd2816434c85f8cdf1706452c085925ca83f2ca48754e619b4e09548414c8d8df649729f1c3e922c94066928816b2342459402e83e92066369c0bc90971c0241826bac943066e0ec46a18f4728163b64766543d91ce50f2a40d0af1a36378452c83b117ef1a2c7a386cb1db132765c98ba71fa2122c5f48f011fc2397499e8b2921d618b40e890af193a4c0a99ecbe9260a293405a90af263a32767ff8062a74f18b4857545b87563cf2983c1bf1e1948565c98ba717d21ffc90a9307215d342695c8f091d964afc9b68f04a04735fc93752159ab6358c5c98bf917d21ffc8919117215e346c61d83e90f92235c4a183b1248a44b490a8406a7af0ed48234f3d9932325479e539597d240b46828d1f205e342c5c88f6b028e3d1c47383371e921e248bd917d1e9e4e5277ecd01235a158a844c16f222e48dc6f88e0921114c165c88d8517d248c41b791e71fa64c12920c9ed023a37dc4f28f0719c2490271ece3d21c151266b08da7222e0fa481950d99abe43629cacd051c0a051c3188f47206a239c19b82831e894dfe7ed8f01188e4dfc7298e9121de39947808e531d2232bc639871b205a50fc68290371fc2397468f93951e02394c7488bf9195e31cc38d902d287e3414863949b16d6003c7e88bcf17ca36146a494490e3631cc86387cd1eb240b4a1f8d051fc2469477e8d8517ca4f5c81b92b91982313c65e871b18e6431c1008ea7001e46e46c28be5174e40b472e923124662ef45df946f04aa408c81990d921d6074491a816f14063c249978d089dfb4c9c47c946ea89333dc594900f1ab62e5c47c8255264e40cc1f48d5322ca47941b7816b260648dc11680b5096a1cac897944924654e569ca8caf18e63c048168efd0e3631cca1f90372572516c6c28be5287e40dc9d3829727ae3272a2dd3270712431c3e6800f1eb235248d2945b15ea05941b7859f23ce3c1499e9173287e379448e83831c4e40d453081d31a0d4cf668887431f823e1aa2dc71b18e6431c3e68f59234a003c75b8d49071236145f2943f206e32749198297257e3b2ca2d87432575516e784875b02de2f94a1f8d111bca24741c18e27206a29846838fed1c1e21847048f9d1d513bf6a4d8fd0a72b47fc7158f17205e342c6ad8b970aea207c9ab90c30f9a2dac1008e411c723a9c6958fd11b0a4e5477e93950e36207c861800f1a924d5c2ba8b971ab650fc682945b06de479c6a9902507d2389c8198dc51b4e49faa2dcd8517ca2e5c6ad923124660a5c6c28be51c0250fc68290d92066369c0cc8e29206a37147138a61204a280c8d0917522fe4cbc02e87591aa205e431381d320c2439c8c189e708dd3bf69938d4f1dfa2bd41b791a323ce516c14b835d224d516e7848c730e36430c1008ea716d63904a2d87cc9dfb36145f2923124660a5c81b8d43230e3b3473b816f14063c2476586891dfa463c4d48c0320724cbc66f90e11db14dfe81d942d1d2139968a99155251a47fa76dcf0905fa3ccc6cc8ea8a8b7350c8c38be51d9a3b2c77e918f1bd226a47f68e090072437476c4efd8d1204ec08e8df71806279466f9038a88b0d248c753958e36207c86187cd1eb215d46f684251c4e37141da939524fd4aee7658f551d524aec0df8e1e993b1c6c6398d8517ca48c48d282c91f4e431a9d3d2bf1d963c240b78627246d512661c920ea7af0dbc8f38627246d43661f4916502d639e28d2cc99192a37b42128e27123a37148234d099db234d666d8d32a8df1c6c63990c71c6a157ca30946f21253ec68fe928d263140ee68c90ef23fe395494653cfa462520e3ec9232a6fb3cc48f7544ba2961f1278bd2e91cb54d5e40f900f1a96430a7edcf011a25311e72e8d1f1e023f848048c471c562e9c7298fdb1d22342c62791fe988f3c047f090091caa43bca168e90a0134ba4804543f9cb249ea657c74f08be3ad47d591f11fde40b4682927b1d223c04729542d9e02394a944d289169e2eac8fe53ed808636fc6d38d3d24b950f619b8f48a01b212c7a453b79e563b2c6558ca919da420273ece7d291e4edc686900d291e4edc5a78ba50bf650f2806d1f921da3954a48c70126cd39f6a4793b71a1a38ac62e8e7d27fa4d9ca488e7d27fa40349b35491a922523c45192bd27723fbc879823b0cea3c8474e92a0a92347e476b8e9d27fe4af44118e54a5b7002c96d500da91e4edc6868c5b18ae4034a4793b71a1a316c62b8505271e4e2477187c51e5e157c6929148a01b47e48aa8e5509164e3c77187c51e5e157c69291489cfb39f4a4793b71a1a38ac62e900d1e56) (ReplayFast.packedGroup 6 0x3f4ca2b530b98fe051c2fc930aa94b250c68d906d294746ac05454a187d23f24a4ed1b100ed527e8798fef08be3ad4755949f08be3ad47558e01293a3a943e2922aa93f42a45b191f50b12527611c86311bf731f498990b108ce2a144179091255e17e46fd4fb39d6a4a6a757ceb5253538765f2816f1cf151562518fb916ca410c1f387c524f63a448798fef1fe64ab46a1931323ea3a948548de516c6399c98b93d719c213fc6d79268a62708e431891929d4b3804718914321e63fbc22f91f518f6252470c85f91d494c5e2518437232615048a85111a1e6117c75a9111035a4a6a888cd8b17ca2ec45bb911118fe31f497f8f172012342c5c884a3262e2e446c58be51aae2dd47f7845f219a41bc6f28a8923ea4c4c8d087f5215e239c793835328a9444622f8eb525354f0e5c88d1b08364592a37cd8b17ca05bc73c5455a8aa3dc298bca510d56468498b4edf9a8604546019248a81f355c5bb90f31fde117c75a8c81190632146598cb51a4e34647488f211d3a3b5c97f8be51b163c5c8048d0b28d22e442fd87f5164a018ca0b91a122ca476c7338e69281e3e648668dc31d5638045448de5281a47d476f92ae9a7f50fc6828e591a4d50365b28fb8a8d32fa45c8813f0bf642baa18cbe9172250c29bfd37f28d250346278f011a264e745d48ba71cba32bc69f8fd128de51a469f8fd126fe2e5c5f38a9d1b0e35549df947926a24f0c8889308a8df43ac5f38a9d1b0e2eac81b8d55205a4f64a03816f23423ffc6238a51120a4c2491d8e0128de342283ed3c3109951065ba8a9d1b0e35545d29309219a2a244578aa3247e524c40253c3953a4f0c5285111953a2e5c5ba8be7174a2a2491f93c314214d465f38d8726a2433405a8a51234248d269fd37f28d250346278f011a262ea45d38e5d1a7e32bc9bf911128d134fe87594691e024e740d6937f1a2632bca038c470e3631cc69f90c6a80f4f648d087f517ca501a61fc7ff04e6445c68d841b20dd4446780939d035a344c9e38c470e3631cc8638d3f840238e4915540d9e02394c74891ff1c562ea472e8f17281a40249ce8d1f1a16128c8178b971aaa2eac6578be51b1634fc7808e531d2247fc7158ba91cba3c5ca0690091a3e342c9ce8caf035a48ac63984a300123e9c8634d3f9fa22a749df8e27086e0ed469f932728f24f8ca498aa3261229448d091a32221491609a9004a07335545f38a9d1b0e2e5c6b18bf9084a408c9a8836f0aba24146a9916322ce4f8c81c91db248a0d14116906f187e29544d99441104a15bc83e54418df245b2a3ccbe502d615748885493972e358c5d38bf922c6459c9228c3f24d645b269fcc730cfe34e43e68b6b230e51149ca8e411bee38cc66f914e9c672e5c4f286351ca337c47018e50a88b2cd4a224e2f98e619fc46e90c71c5e421aa06cd1f205e4f1e5f48701172e358c6aa8bf91b164f1c812816b234245648b391650fea294485793eb20de235c4be940d20094f1e6c58be90e022e5c5ba8d55174a321c857884b246a280c8d0917714a23ce2a06cc0d2491321e6aa8ba50f12018c8bb91db1e7151a678092c0a7b32f946c59300a22b3aa4967812d20864452990cc99192a4c82991c45326453ce683790cd151248fa64fd1a114a241ba7c0cd8b1fcd4c4e5f49025246a48fc42593130cd1503e6c5923713663e62938c13f137649c2a0bcd8b204a173c8d08a5121994ea646e8d391702003a9a7cd87207e4d3c7cc53519b0e4d4491852b582de48da9bfd37f256a3c049ce52b59e024b02828d05121854efe6c28be5204a3ff4937539d974a3994729928d1d2247ec715513d98e6348c828cfa71b9200247dc54139c3600847c34fb586de479c73b4e479bee18d2961d2c31a21485666f86e91a594b0e6339084993b3c0464e928d2586455264ecc9d22a547766068c4106ba1e6492491dd241d4be62458af50ffe2e4c5d48be9242a4be2a08cc67210d4fae5c98be9215e346c46b89432073356c6b18bf922c6459c9f1900521f731049224e65974a3c047324e618b7200e492850199be23c1a646c76527ad42966af93e2a893372415887651f7235d67af8e28a4cf359c933539582760ad48c752c1a58240eaa40ce5920753c967158c9da58247fa732ce591ec532861f49116a6ff3f6c780937f1942394c74890ef1cca3c0464e8f251bea32746958b652086352400491c5238639bc0d68dc917262e9c5f48de3205a3c04a1f8d05206e3f8472e8d1f195e52046958b651a9237247298e91172640b4a1f8d051fc239746278b290aea47fc6ad8e2b272a2ca41da8c631c4e38a48128da702d64f8c81953959e2e4e540d68d2b001250fc6828b931b920f9c3e291431c622d946a490431ed62ca46ad8d750aea2ca40b79449222e409471490971be20fa47138c6320664f5c85581991b5e33cc63d8b830df642926bacf091cde3cbc5948d5b0aea2e4ca1f8d051aea1fd459291a122ca40941f48e2720664f5c8558daf19e62e0c6708c8c9aeb356c5c98be91a0a40dc6ba8f4911ce212c7a38353206a189c80c54819b3e3fac64b8c952572516c71392c7204a05bc0b591a11e121fd4a408bbd10464afc730903327c643ac7c5833707623d1c76c8cdb26553c96a1f93271a563cbc2af8b65208600248e287c5035a37245f4902d1a0a40dc72e8d1f195e)))) (q (q (ReplayFast.packedGroup 6 0x2ddc9bf90f31fde34fc76f8fb32612117c75a8ebb0cea355c5bb90f31902320c6428cb1196632d465b8d271a323c5c7908d0b1d3a3b5c4d081091f1233fc5f28d8b1d5e3e6452891a11cf133fe4628e9118e6355c5bc8ec5218e080471c93c11cce362c67f9024a61334147908e9d281e4c24462845f1d6a3aec33a8f211d3a31cc99d81ad218e080471c8faea6133e246c38be703164c2422f8eb51d7619d48798fef1fe638047528413115e47d470c8be71b0e23146398e2f204a05bc9568d430bf243a48634e2f918a3c8474e927b1d2231cc7338e7902de4ab46a190c70f9a4cec1d593129d4b38045f38d87118a117c75a8bfb17fe31cc6ab90f31fde3fcc755867f218e2dac0078ee71d4a237471790851be21ba41848e091c3248dc0b7816b255a458474b8d9d21c93a968798fef1fe63a946a192ad02de39da984d3091b0e231422f8eb51d7619d46398d571fde19fc86387cd16d6003c7739351118a31cc863800f1dce2dac71887cd231219fc93d8e9117f62ffc7f78ff323ee399c812816f02d64ab48b08d432646162470c8e2f1be235029a8d1f526a240945b191a114a242a29a8ce311c82462493d8e911fde3fcc73383b526a2461c6c38d9118962fec5ff8d571ac62de4888816f140605ac8d091e7255a3c0c8b08a51226235048548d9d1be2379474b939519be37dc4f2511197ce361c73c53519c324c8c6a192ad02de39da984ceab1cf2361c4628f211d3a49ec7488c731aae3fbc7f9845f02de05ac8d092ad22c229446a18fc9215238646f290c70bf238d42af933b262e399c5b191f50c62435a7d9c74f08be3ad475d867526fe43cc7f78d3f1f663e24984935117ce361c6408d191e423a7476b903f06de479c73c53519a0a527c5d8841317ce361c6ab8b75277e4d4491f911114214c263a7845f1d6a3aec9bf90f31fde34fc7d98f8917ce361ca2b86751aae2de45bb8caf1d564c246408c83190a32c46598cb5196e346478b8f211a163a74762934f1dad4c26682927b1e423a4474e940f261219fc4628c73277e4d447338de515120ed49d491f4a6134c248888a50a62f231463990c716d639043e6918718960eac98b919319c2051c72351f7918a0ed48fb50e9a90a424a8fbc67f18e6275c9d44f0b8b3e30bc6168f0b19c647da9e1d3c30a893abe22f8eb51d7619d44628ce719ca32cc6588fef1fe6380420988af24e247d470c8d43211e40940b78f51263549c66398df9290a431a67fccff1f313b7e790908d9d3a49da6fdd2931e0944468d08e789f6732bca2b874f08be3ad475d867516ee4dfc8798fb31e423a74a0791111aae2f946c58dfb1fde117c75a8ebb0cea49ec4628c730cfe34e40078d8b040238e47738b6b0f9a3a446ab8e012036370c7339025234229448668de5151251148fa914f11ba42326fdd06f14a2468473c51119d56527c4628e9d1fde3fcc2098aa323ea4cec0d691111a8651bc9564fb3995e515c3a7845f1d6a3aec33a937f21e63fbc6828c811a323c8474e8ed71f6632145bb8c831e2e342c22f8eb51d7619d465b8cb5196632c46ab8b7921e63fbc7008ec5082622bc8fa8e19282e423a7d9cd5717ca362c7cc8a51234239e2a4fcd5717ca362c8378a512787468473c511198e64c4c3e690c6a81f4cec63f8c7d1e2e342a846c6e9210d423e6938e91196a32cc7338e69076a370c847908d0f8a3dc2846ccb5196238c48a780811d41423e4eb84b30956423c85591d309293b1670088c518e643cc7f7845f1d6a3aac33f8d391e2a1f345b5800f12923b147208ee723ea18d446e8cdf211a4214668929ea8af1d3c22f8eb51d7619d4a2b8f2126fe43cc7f78bab1a0a2ddc5d28e9d19023b5c71593c72011515e3a7845f1d6a3aec33a8d571ac62ddc5ba937f21e63fbc69f94570e9e117c75a8ebb0cea355c5bb937f21e63fbc7f98caf281e341493d8f211d223a745f28d8b222236d46e18e67204a05bc0b591a1255a1fd4528927720122e448b293c3144a350c99d8c7f18fa06b478b8d0b0946527c9f187c91c323a5c2fc8fb31c02104c93e91f5262610c27d9d0a916c647d415186312626119c6fc53c396ee49dc8048d5721e63fbc22f90cd20de37945b191f527863ecc0d68e0122b2355c5bb90f31fde3fcc75a8eab1f6631fc63e92ff1e2e40246858b910946459485788e71e4e0d4c6fd8edea223117c75a8ebb0cea503c88881ad2535444622f8eb51d7619d47908e9d2222362c5f28d5716ee43cc7dc87c524e23abc9a592ff20122e4451290e90ffe05bc88b9235246e212c10e8f48a1d3128c7dc83e71b1649ec7488bff17fa355c7f78ff308be4ab46a1931323ea104c86c8e190bf243a47dc8b6520863cbc1f387c51bca2d8c73393d7262e36bc670925ca1d342a42588a510d5645fc8d08d5321d2070c91b527188be3ad475d86751e423a748888fb90f8a362c5f28d5716ee49c49a592ff2012289470e945514a2468473c527188be3ad494d54579f1236446c38be728ae2ddc6408d191e423a7497f8ed720122e4493854579a0a2ec46168f211d3a49dc80486831722515c83790cd1512529c68d90af149a169c42588d728ba239c0b2836f0aba24148bb917923d6354c5f093c3247e492c60692111af22d7437c9182a94f2f9c3c487f522ee468c937923ea8af2f9c52886ab2346) (q (ReplayFast.packedGroup 6 0x524c7c48dfb0afe36146ce845f1e423a749538e011b0a2e445f4927b1d2230bc6168bb116ea3fbc7f98c61288238646d38e2f255a350c2fc90e9212e36dc6e28e67084a4094501816b235a3ffc8b99177126a241491990930ff2450c718927d213a427c74b8c7b1be23ae46108dff22ca20c491e8d6911963fea6fdc45f1d6a3aec33a8be917223804a49933d1f1138ce71994a11c3206640ab91f51bf6250c8f7935123ee1ffc0b78f491096189c9284dfb9d6a3aec33a8f211d3a4a9c5c894a11c32055c12a8bff17fa3fbc7f98d43255a1b740bc90e71d9a033c6fd4e3397222fa422f8eb51d7619d4a498f8917222fa47f78ff308be361499e94411c5e15fc70c92ad1b4e350c2fc90930ff238c493e8c031d2d44465bb845f1d6a3aec33a8f211d3a503c95390f31fde3fcc75591111c66061c22f8eb51d7638048138f890afe38040c3845f1d6a3aec33a8f211d3a49ec7488c2f185a3fbc7f9929f1b9a3714733902502de4ab46a1933b0aea344449b81a71d463b3c8a18e310abe4c8c84990991c3213fc318854124e23baa94fce9d253e3fbc7f990f523de38040c3845f255a350c741933b094615d47a68937034e28e476791431c62511499191d11c321ba479a90871e1623749384e339c663c8474e92a7030e2e445f48c2d17f62ffc5fe8d631fde3fcc87a902711f227b43a18e191abe3f3484783a91eba35cc6b6906705fa2a0c37091611fa6354c28c8f4903fa41ac46b91a7242647bc4d88f0b1d053d765c88fef1fe643d47ae8be90ffe05bc7a4884b24693d768f78d5f17222fa45fd8bff1d063c2c6cc906715061b848d08fd31e92212c91a508fa636350a719cf890afe38cc47c89ed0e86350c70c8d5f1f9a4c6a719c1871d6a3aec33a8f211d3a49ec7488c2f185a2fec5ff8fef1fe636147198dcd1b8a399c812816f02d64ab48b08d43267615d46888937034e3a8c76791431c62157c99190932132386427f85411abe423c8334e33830e2fa474e8fef1fe643d494f92ad1a864cec25185751e9a24dc0d38a391d9e450c7189445264638646af8bfb17fe47bc8e88e831e6a39e4785816b1b32458483351119fde3fcc8888e0111f227b43a18e191c66357c5c88be9185a2fec5ff8d631ae635b483382fd15061b847ae92ad1fa6354c6a18d1b215e07f43cc88d7241e469a719cb911fde3fcc87a8e3323de357c5c88be917f62ffc7418f0b1b32419c54186e123423f4c857884b2469444675a8ebb16ee19d47908e9d281e061c5c88eb522224f8c94d5111a67a3e229e1d00918e6207c46293c308be3ad475d86751e423a745bb940f118a207c639927b1d223fbc7f98be51a721f345b5800f1c8245146a491111c0223e44f68e191abe51e49a78f891b0a4ea4920547997f62ffc6a192ad02de0bf48338d731cf14f0e8618eab0f9a003c7ac8d4917ca444470093c318e6430c1008e391d6a34ac94d53c39f1236149e19479008e4ea47338dc50eca38a46d68c8d07564ceaa3cd27b1d2251e49df91611cce3f246e287651c8d49be212948324dd38766d38e189c8f38646d38e28a483490473353a9a77e1f647fe524191f2461c6258765076a4e549208b809ffb2f9421290251ffa48ca9a7cc731c91444622f8eb5201e4a6a8fbcf0b1d054d46a38884f234201740bc9060a943357ca504d9d97222fa422f8eb5288238bc70c92ad21d234442ba929aa1d33a8c2af8fef1fe6350c2fc90929c5f05bc73c4ea58836445a67fce011fde117c1dd860123ea386458193099b4e4252a49cf211d3a2fec5ff902718c2524c6e48da7212e0e9471c8d2b2675524e70c83e91abe51046a98d730dc24392a20d0a502d639e2847cd991dd54a7e0b78e76a4e316948fa50279d6a4a6c9f1c5751a563d7c6884e3397d21ffc0b790af109648d2762c74f08be3ad49398d05190632148178f171d5e3aec33a4fb39d7619d278bcf1716fe396a939d2731d3a3c8475d8674a8af1d3c22f8eb51d7619d46ab8b7726fe43cc7f78d3f1fe632bca2b8fb317562e945cb8f211a0a3a746408c83190a32c46598cb719ca339c6938ed71d2238ac78b8d0b118a3b147198a9d012a3e245f28d8b27c623146398d570cfe34e45b582011c8238e478393c11be2399c8b2816b20494f8e99390d91c324f8c812902702de42a47a88b631e0a47d47668d43054649c29f1c8c518e6399c9e080091f4e431a719c74f195e4dfc8798fef1a7e515c7d98bab1a0a3b146428c8316ee2e9422f8eb51d7619d47908e9d19023b5c7158f171a1632dc6588e33264e362c65b8cb1172e31cc6ab8fef1fe641bc1398a510d5621348d08d5327c637c43e48e19253e3a5c66f8ddf049603349048e0920713abe7158edf17562e947908d051d3a320476b503997ca48da94fcce519ce3d447828ecc9c6723145cb8c731aae2de433f8d390f9a2dac7208e331e0e337c6f8929f22ca51144268de51fc93b166428c8316ee2e9422f8eb51d7619d47908e9d19023b5c7158f171a1632dc65a8cb319622de48798fef1fe638047628413115e2a8c8fa8e1920722a747578f88a07319d46ab9039190a320c5bb8ba51e423a746408ed71c563c5c68588c519ce33946598cb1211e51048128ecd02de3d447825441a4e2350a81ccf891b0e40e4a20949310993ece65794570e9e117c75a8ebb0cea) (ReplayFast.packedGroup 6 0x4f0c6278c9718aa324c62c8fd52572342c33a8f051e2632046588cb719ca339c9c88f511e4205bc74e88c725d6423c7ea867521e63fbc7898f211d3a231c6728ff325724ee47828ce71ea22bd40b787ff1a4e3a449c88bbb196e32cc6588c81251a324c64b8d3f0e9e117c8128e671b8a4c145f48d8527a64c0a982cf89194e39a4982816f204a2fa43ff8fef1fe64ae47ea86751926325c6538e691c264afc78a8ed919b632945ce8cd5237d4c169938f151db2336c652922d173a0024a1e8e6f28163c9a847cd1718e6423c7f78ff325723c1478a8f50a11f3b6466d8635194a0b4c42f8ca71c6a3a9c7c48be71b0a48dc8638e09063e415a9e1d37f21e63fbc8748d3f195e1d3c22f8eb5278632046418c851a4e3a447628b771d7619d47578f211e2e3a74685908f1af637246e28f891cce109498290091cd605bc8124e6b903e23147358bbb19ce33948798fef1fe643d47a891ef1e6240947fe932f14054f567a889812842166c9ea4fd392863dcc68d936f17264bc2856d0ad21c13dce451882325e14a466728ce71ea205bc7048fc11e3e4a443a18deb1ee64cd46a48ee723763adc6df90851f3a425459e8f28a0cf39a470953d5963e2f62803cd81200d4f4e05a92f7246146fe7a483a9215d384e47c8f711c9e37e2789d0f31fde34fc3a7845f1d6a341478990f31fde3fcc959816f24f63a447ea86751c2637148128e669c27384c7ea845f237e3e248798fef1fe64a7c9594e139c26117c9e94f13a1e63fbc7f98fd5250231cc959816f1cee3e24a4d929a9e2b2f940b78e60a7a72fa48798fef1fe64acc0b78fd5260236148df8f889ebb18dc6994fa18d3a3e8299dc4ff28c94a7e0b78e7aa37f43cc7f78ff324f63a447ea867525723ad49628e671cd23ee45b2904328b64a6a66acbe902de239c42588d71e4e48d49288d6f1c1200e45f18ed9265a42b67b2922ca60b3c2c982500794c23fb2847d3c3190a320c9bf90f31fde1d3c22f8eb51d7619d47578f171a163b146938e9121d234fc657908f200e05bc856881f204a38ca856cf8917ce231440f8c73204a4c0c7338de90eca430c3e68b6b001e3d648c78d491c5236f46dc8dad191a42b42d18cd52296337c8df5007990a320c7f786751d5e3c5c6858d3f200e207c4628c732186080471c901aa00f3e2440f88c51b223fbc7f98ce519ce3d4473590f523de3cc45f58f051d9a31cc5bc8b77177632dc6588d851a722dac7208f070c6a37c45f18cdf1d2e14d4803923714064cbc801508fa7864dfc8798fef19021d3c22f8eb51d7619d47578f211d3a3b145bb8d3f2012423c9e18bbb19ce33946428c8326fe43cc7f790e90e9e117c75a8ec516ee3aec33a8eaf1e2e40246858b91253e3d443ff816f204a38cc0c39327287a4cec793529f97224f0c6428c8326fe43cc7f7874f08be3ad475d86751d5e3c5c6858bbb21d232bc94f87ff02de40947198187264e50f499d8f26a53f4a7c8798fef177632146418eaf1e2e342c7828b9117d22de45bb8cb10e9e117c7668f5d21e63fbc7f98b9117d232dc65a8cb10e9e117c6fa81871c6636048129457140605ac9e983a9222223e478a8f131abe4f5474b53d397222fa46b18b7916ee2eec7f98e5f1e922edc46b8bf91ab6208c80291652222303447c8f131d2d3d769939027287a3c9c99d902502d6429470c8f5d172232dc6598cb11ab6208c8b291111be2095478393d31bf13d768b58fad22220954791508f9f123c2c5bb900917224cf27e6c297062e4c92785c50509164c92775cdf1222d49c6451882322d54c8e3658b7a9a5f37945818d2f09f647d299dc2b51a4e3a4465b8cb31cce38cc9e08c6500124164868543d97d250f29eac1fd22c938ce6938e911cce39a49e0944916ca36b48218c8ca53f43cc7f78c8519063abc78b8d0b17222fa45bc8b77177632dc6598cb121e61d3c22f8eb5253e2e445f48bbb204e42bc719884b02d6189c928529f9d564a7c6c09025262a515c5019431215e2edc6f088e71ab63c9c8b2813b1be24f5294fcd271d22399c1da87651cd22e445f4874f08be061c6ce90af17222fa465b8cb1164a515c6b891651be23c1c1698f2f2459409e3fa91a126a316e431392509b3b32dc6598de111ce3c9c09d919d03664342a2bc7f5234239e29e1d37f21e63fbc3a7845f1d6a34149e19272a1d34dfc874937f21e63fbc762874f08be3ad4a2b93c31d7632046ce4ca5994a18d27fdc109012a4bc2948cd271d2239a4948922c9bff324c64b8dcf19c2452a75ccbe319b63b6469481a320293d2e64c8c95192e3a6c7ac93211d8632247a550e9a1d232047ea86751e423a74463928d271233948798fef1fe64ae47828ce71ea205bc5f28d8b1cf143a68798fef1a0a43cc7f78ff3256605bc946928917ca362c73c528198b24a02717d06f15124332a20cd8b1cf1367633a8e9f25d937ee6e48e671cd24f04a49cb651a92410c84b8dad191938ce5c88b7916ee50cc9f5916aa223339c6728f511fe6350c7828ecca62b2fa40b58b2526294f0e9bf90f31fde1d3c22f8eb51d7619d475794571a7e32bc6828b7708be3ad475d86751e423a74a0792a724f63a445d88bab21e64f0c5bb845f1d6a3aec33a8f211d3a503c95390f31fde3fcc87a8be9172244447198b9117d2117c75a8ebb0cea3c8474e92a71c02))) (q (ReplayFast.packedGroup 6 0x3ad475d86751d5e46747e48edb1fde341440f8d9d1c6a157c6924edba96a43cc7f78d051a321d3c22f8eb51d7619d47908e9d1dae3fcc87a91ef1d0633947a88fc91d5e4674a5f8d3f195e444476d8fc9296a43cc7f7874f08be3ad475d86751d5e4674a5f881f1b3a080471c8ee29db73e247e6921126f60dbc8f489bb1fde34147f990f523de1d3c76d8f31118a059440f8fef08be36743e6800f1c7635249918f270c3202fca0c8d2f1c02344293ed27d1da33b4484854c7903e23e4a605323996e32cc99154c59ba6481aa61d4ad2049505e50191ad26ba1a1480a54bfa96a43cc7f7874f08be3ad475d86751d5e46747e494bf0e9e117c75a929aa97f34647908e9d1dae4bb43a7845f1d6a32bc8798fef1a0a52f46598cb1297e1d3c22f8eb51d7619d43a790f31fde34146938e91196a32cc0848be5282d52fe8888d5717ca362ca5c8f991c0252faa60d091290a3672a5fcd9d290a37e2a5ec67f1d563db62ea8d5717322f946c591651ed952ee93c91b10fbd46763a7845f1d6a4a6c6828c83190a4abe78b8d0a9db72f9c61286a31db60d1480a54179aae23148798fef08be3ad46c5949f282e3aac733867f076a52e48668e2f20de37948fa92af11ba4672a5ccd8b14a2468473c52af9c022ce48fa89d7255d46768ce882ea96f3ac4755549f9546527a8bccd8717da48d2a57d31b1a8548461de86071dd94e6661286a320293c2e4628d389b3b231486254b59e024b02a59c36f23ce39e27e4cfc929663f24a5a8ba921e63fbc3a7845f1d6a3aec33a8eaf201247945f48bab21e63fbc682874f08be3ad475d86751e423a7469f8d5b195e2e6c6ce82b70baa45945928d1b1e16208c7c49399222136765f48bab21e63fbc6828c8519062e943a7845f1d6a3aec33a8eaf1e2e342c7908e9d196e32d46598cb11a7e3d8c6ad8caf17363aac0c38d9d1e16208c7c491111b92484447c94af164a4fbc7a48f271bc204ec8688ef9212136763a7845f1d6a3aec7488caf17d21d3c22f8eb51d56061c8798fef1a7e2eac6828675173636743a7845f1d6a3aac5f48bab21e63fbc6828cb519622e6c9088d1b0fea2c948d08edd204a45e47334d9d9f1236149df8e670eca0ed4a2a8d9d215d52d67328fc8a96739948798ec51fdd4e666928e4f1dc552be76e94af1c324e6429854b182764342a57cedd22ca38646f889ed1d4151566ad8b9b17562c94a2a86c522cd47966578ba91fde1d3c22f8eb51d7619d475790091e423a7492592ec9edb05ac73c4c87830e23e4688524b97d2356c6b18b9b17f21c046c5924b1b162dd43fa8c8723424092925d0af1096235c91a9483a90652b68b2816a9f933f248798fef1d8a52b43a7845f1d6a4a6aa56cfc90e9e117c75a8ebb0cea34647908e9d1dae52b48798fef1a0a32c45bb874f08be3ad475d86751d5e40246578b991a7e2fa49258b7721e63fbc3a7845f1d6a3aec33a8eaf201234146428c831e2e342c6938e91196a32c46578d3f164a3b743fa91a100c62fa433a8b991eda40947c48e6722f217548f28e78a4974d3c7d68e5f1f1244447558dc9249552b668c86751e423a7476b92ed16ee43cc7f786751d5e40245f494690fea4684a5354a1a94238629bed0f5104e30946138e971da64df2a55cb9922ca05ac73b54a99dba05ac73b4f39a04a3ce26bcc3bd0c0e3d02908cdc919622914888924b91f23c8a8f2cd7123c945e63b28dc921e638646d38eb51d56061c4f69095034e0e9471891d3213a36bc7348c8ca94f362c73c4fc99e024b02a2ac7890fea468c8278f409dbb2e640058d5f22c9384e0c39395147238a29f7cbe902564fba76dcd911732358c61288b5200a157491c534f8a0a50c27b6cd8517d226ec28292311eda50c2723cf011e49520e5f48d1b215e0f8c425912f1ffe48d2735cf011e494dfe7ec8e991a0a3fbc8798d1f1cba4dfc7358f011fc2394c74891ff207638ac78b902f1a16520c79b8e4720124d3c6578b9b1e6e3b2c40f84a31ab63f6474c8d0526aa4c9c76d900f126e3e9c862534f995e454c5f28b9b17f23cdc6c593f918523dbaa41cfd91d3234147f790f31a3e39747158f171a1640bc7808e531d2240ec7f08caf1e6e520c9a7900924823f447298e9120762e6c79b881f0aea0bf42518d5b1fb23a646828e131dba2f049aa932728aa36d46d3903300163f2465190c5001e38d46a4900f1e9a4fb466a4fc9a6ae1d0c7e454559e6e05bca2a8dc5204a389aa2ac81f0aea38a449b8fa721893b7679b8af5289a3b72a41cf3728f2454a76dcd5b1c02353c3a1886b00163b6a723cfef21e6347c72e8e2b1e2e342c8178caf241e4d3c8a94fc9a6ae38046a78edb1d95490640f8575195e37246958b651a9238a46d392db20654d3e6ad8caf17363fbc8798be925b6445c9aa9033264e061c8d3848b22763f428d3c7ff1736469aa3cc16f17ca362c73c520f8ffe356c5cd870117d2445c8d3d12312de346a72fcb95056e397a735cfd91d3234147f790f31cca3c0496051bf985244b2789cdc51e253e166e48f8499ab38043a18f331b323c7a652cf3715ea387c9948ec69c273c1422653d39e0236046c28e271fa21a6479d530584364ca470d508f80424dda789c7651c514f0e6ab8b990e02445c4539122a1d31ed4765537f9dd232be657937f21e63fbc7f98d3f21d2) (q (ReplayFast.packedGroup 6 0x3a448ff8c7f18fa39ac78b8d0b0b3e3c04a1f9037177232046578efd1df6454c40f8d2b00123e9c6ce4efd9fa23614a6591530aea207c8939125264e36740078d49201e321c7008743162e40d4a578f0d1f0e0b540df8fc1046a3bf2892cd851ab62e642ea916502d639e2893cd5b17320a5c56b9127224a468c6bc923aa99736146ad8b99153a52cc8ed944d246244ac05a86c527be3d045014efb835a34fc7f78efb1b3a080471c8faea16f025456b912a99ab3b346a14efb8cfe3db477852c39e0240ec7298e90a0a7378c47c90529c67033c83254199cb247faa64cd57222d4c7678094bf18fa31fc98e94bf1fb6311c5f48f01195e53245fc8d5b1db644c47e8848b2892520aa64cf012076394c748531d9a163c5c7158e5923fd520e5cc8be9215e235c4258d631b0a520c98e54499b0a5152898c5751ab634fc7f78caf1732372469581ad16ca352482194c702d62c9481293ef1c4e3d1c1da8c8d1b5a384c8988ef0a98f2e6476e9165206617546d38d4f212d3b6e7808e531d2247fc657924b22a5307e60f8fbaa2632e642ea8be9223246849a84d539732358c5bc8f4d1eae34448198743295e002c7c394c31aa636346cc92632261391e8ff903b0e02454aa5fd4bf1d8a3fbc8798d1f1cba40bc7238f16a33b30a461d848ea52f0a0c7bd4d2f97ce408a888c13b056a4342847cf1f1b1248ec827908ea97f52fc3a7845f1d6a34fc7808caf173244440b78d2f252e52fc3a7845f1d6a3aec33a8eaf233a3b6c40f8d3f1e0243cc7f991110eb64a6c6828cb11966339469394c71d223c8474e944929925124a5f874f08be3ad494d8d051a4e3a4476d8ebb0cea3abc8ce9297196232cca638ce51a7e32bc888800b2832357c0058d051a4e3a446588cb3298e3394462881f1a7e3fcc33a8bc3178e38cc6af800b1a0a37d417e875b0e9e360453090771a0e35ac9618e01162e3ccc8fa854b099e298c4308e1f1df54b0e0b78be5200e382440f92c29c67399c3b28e33178e2f9440f82fd15ea361418b9233295e335449b8fa71b393356688874319aa3c7c26781bf26ed38ce6e28e331f1150669de8bc128320bf46af845f1d6a3aec33a8f211d3a4a6c6fa881f1fe636147e694af19aa42dc40f87651a2224dc7d38d9ca16f399c5308425216e344449b8fa71b3950667c48dc9195e002c17e8d5f1a0a37d440f874f08be3ad475d86750eb638cc6c08a61283237b47dc80091f4e3672a0cd0b72832380458b8f3323ea35ac687807f20ed506640f8d11074a38e477154c99c32369c4f694c9103e5062a64cf891f9a52bca6489371f4e3672a64cf131eae34447338dcd1bca2c0c53084251e3e341c43091f49a5f3aac5f293551ae239e285bc2fd1bce1d6c6f28b0320ee341c8fa8d6b10c242dc5248f32a89352fc3a7845f1d6a4a6c6828d271d223b6c75d86751d5e467494b8caf1dd2207c69f8f0128924442a0ccdc91eae0e9471c8ee2a8e72f946c289bb24614b0e862800f1a923b9c961544997ca19d457a816f25ea40946d38e67289251cc7c453bd9a323a7c76b4edb8e9e117c75a8ebb0cea52fc7578b7720122fa469f8f01195e2e6488887ff1db632bc3a7845f1d6a3aec33a94bf1d5e2ddc8049297233a34fc78091111dd243cc5cc816f0ffe1d3c22f8eb5253634146938e91204a4fbc97a8e671e4e369c9de4edb9d56175472f91171ab634647908e9d1dad4ef66e28765076a384a8f2ce671d214a5ea5f874f08be3ad488892970e9e117c75a94bf1a7e3c0465791111d7619d47908e9d25da4fc47558d271d2232d465891e51d5e46745cc8ee927794a5e682946f252d33ee6128beb19f5476631e8dd921394ef6462867f1aae19d47908e9d15ea05bc139845f17ca362c81293df222e4bd47338de91be24ef48ec867f278200247d38d9ca3b33e2454e903f26494ef6866906f1c5e379470091f51d42237471890f8a3cb34fc78090f30e9e117c75a8ebb0cea3abc5bb87ff2012479468c8f211d3a4bb4a348ed6a4232fa40b794a69e7305bc73b54bf9fde43cc7328f0125814446888874f08be3ad475d8675297e3ce473290f31fde3abc8ce51119d8a3fbc8798d1f1cba391c7e4cf17205d4e4e6c293929e733ce4a5f874f08be3ad475d8caf1f92444473250d997d63982888cbab21e63fbc6828cb319622e947b18e911ca619d440f8b990e9e117c88894c7264e436440f8d5b1b9252d471950d99f122f9c6ce8e350abe3614848825521b23862888cbab21e63fbc682903721ea47bc7418ce50cea3c8474e8ba51ec63a447298d5b1732444456b9211103e36741008e391dc548467c48fcd2422459c2ae93bca96b2e642ea94c29e7352fc3a7845f1d6a3aec33a8ba51ec63f2479c8e651e423a74976874f08be3ad46578bab206e341475d867521ea47bc7418ce5196632c469f8d5b174a2fe4a5a809523b152d688894b50e9e117c75a94bd1d223ba45cc8eb51eda3aac6ce82011c6a38e42af93c11bf2399c22992f3298552d67c48a9d29693ce6a5f8fef21e639928ecccaf1ab62e945cc8ad72256476e7ff91db23b22dd46c58f38a96b2f9c6c38b991ac62dd4a5c94b3277e38bc866904f28ba48fc77681350cd230a45f0535b984a210c9ad5001984a2fc425a935b200248daa5fc74f08be3ad494d94bf296a43cc7f7874f08be) (ReplayFast.packedGroup 6 0x38046d394a11d5543c69de8efd19ce3ec46828bb50e9e117c75a927317563aec33a8edf1e423a74a078d3f1e0232bc7f990f126fe1d3c22f8caf1dfa3ec47f98d3f19ce341475a92731d763c0433a8f21176a2eac76f8e9d281e4ef48798b9918022fec5ff8bfd1e8a2fa48798b9918022ec45fe8eb5263a362c7b68f8129aa3aac7938eaf1d153d169538f6b293a1cdc5668eab23ea3c9c1418f44a6ff3e245f48bb11d6a4dfc6c292a729a215d487994a91c3201942518be917323ad40c3924113da2e1c68891ab147251d4a2150f19dd232ba937cd7f24dd4ef67d8874f08be3ad477e8ce71a0a3aec33a8bb117564ef291fcd8717ce355ca5c93bf219a38bc91f8a11234239e2745c9df12e20ad42ca922b1d16433a7d8cefd1f963fbc8798d1f1cba3ec48178f171e022ca47f090f1174e344c8754fb19fde43cc68f8e5d1dfa39ac78b8d0b1f622ddc76d90091e0250fc6578b9919c63beca658fef21e6347c72e8e6b1e2e342c40f85751e0224ec6e48f8516ca35248218e291ac236b4a638c8d02d6409471354cb9fa251246ad94cb1ab636145f38d91103e15d428e90371732358c89394cd1e7252bc2cf8e1b1852354c05a81351ff24c0a6a9cd5306de479c73b4d539e72167ca578d8517ce364491994131b9a43146a58d52a9973bc42ea916502d639da77dcfef21e63ec4780943f195e2ee4a0c8efb1fa2394c74894cb2075512672c903aa9972f9ca654efb995e3fbc7d890f31cd62ddc76d90091a3e397478b8d0b1e023bea898c2e924563d948704edb97d23fbc8798caf1db63f446c891311ab6122ca249482a2633fbc879903b285a3a4276dcfb11fde43cc68f8e5d1cd63c5c6858edb1e0244c487a4edb9fde43cc76d903b285a3a4287ad03b285a3a42a0cd41922a53ec67f790f31cca3c0496053f3a782370c9f94ec58e863c72a5fc4cf25913bf677e94bf21e63b147f754bfa97e31f463f8efd205e3c5c7808f249d2b344474a90909cf736fc7144eaf9be604ec7a28f2699ab3354955816f1cf13bf65f28caf1dd252fc3a7845f1d6a3aec33a8efd21e63fbc7578b771cf640246408d051e423a7463f8c7d1e2e342c5d58d3f1fe638547ba8b4f1f6232bc3a7845f1d6a3bf487a874f08be3ad46578efd297e31fc63e8ebb0cea43cc7f78eaf1e2e342c6408d0516ee39ec80494d71a7d43d67b68eaa9f633ec42ba881f21ea207c5fd8bff21e652747c494a91c3227b480789371f4e367287aceab0baa43d46b08d711abe38646ba8f8928f249e42548d9d2886003c12a8d49201d43d62ea8c2f185a43cc7f78ff321ea2e6475a9355236249d43ef91ef201649e47418f31044a3bb46ce8f27202239326bac1ad1e7637246ba54d788be3ad4a5e8d571dd243cc7f78ff31772362ca5c94d7295652cc6f892f322f2533c2298d9d0f9a2dac00791891c623b9c84388dd18f63a844cd8b82a9af52e46c5845f1d6a19d493d94bd1aae128c7488bab21e63fbc7f98bb91f1206b4a6b81ad2972362c6ab8ee9094643cc63f91f7016e42a46f294bb0c32367479387cd0276461c71d93951352487c86954bb9aae2e6475a94bb1b1643cc7f78ff3173237c41fe92f3255a05bc73c52ad985e30b487a9275255a3a5c8f78e831bbe3bb466e94a702d645749268c251a863cc28fbcd8b1bea355c7748c2f185a30045fd8fef1fe643d45cc8bb923b651bc8378b0d24ea4ab47008115013647bc70c91f71d064df46e58dd91dda37c41fe8e3f1d2e1f1466e87a7240d535ea6a8d9d0f9a08049898e3923ea4f047178e670eda535c81251799b16355c5ba818b275238bc8669231247e02d48bc8a10a9af479c0a54d43a456254c90387c49cf72fa4a5f8efd21e63fbc3a7845f1d6a3aec33a8e151eea2d3c7578e7aa423376c90352c3948a15fc68d549d9a562d946a48dc90aea2e640c3913b27c638a470c8e011ac2002ca4e54d599aa4aac0b78e789cf731fc63e8f171a161d3c22f8eb51d7619d464090f31fde34147908e9d1a7e32bc73d8caf0e9e117c75a8ebb0cea32048798fef1a0a31fc63e8f171a163ba475a94d51dd23c8474e8bab17f62ffc8798b99258606b477484a321e63fbc7f98bb918fe4844956931d1a8648ac00491c920b2487c7c08f270276051c86852c39f62061c9f1913b2585535675582b70baa49e422391a126a139ee7c48ee917562ee475a8d8526fe3ec4a68857521e652a470c8ee91fde3fcc0c389ed24822e1c94f8df518022fec5cc9275255a4df473d8fff16193d1609588e727de3d14a69d17d0f11534675582b70baa49e4a3cc447234239e28d5ca450afe49e468d91ab0fbd510e66a92ab02de39da920d4a91c3227b40c38b99295637c492093ef1e4e04ec6889443126d49063fa91a11cf5533e66a8f3925554dfe6c88d570d06520c8ed8062a587380470c92f31abe5276a4e8d409f032e649f787f523423e0298ecd571732289452291db00c6346a6decdb31b7a49fa8bcd1a122f13bf65f28efd263a52fc78092c31ca63a448ff8d5b18fe31f47358f171a1650fc81b8caf17322ee49bf9355264e19fca678f011a7e4904a3c9152a99f3f446c294cb224e454c2ba94cd0cfe3ba46ce87cd16d6003c5c191451a923ab48078cdd1bb627b469e9268a99b321c6a58d9ca3471e9c8394efda63a52fc78092c31ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e6c81b92b91e0a362c9258df520fa394c748903b1aaa2e6c5fc903725723cdc7828c5528a63e846518f3b02d646b47ff85630d0a44c47e5507d9fa22fb4999907d1c5e41bc73c8b9b140605ac8d08fff26e6522c2278905275a42ea5d7d327175e313c0d6871b1f5e00247d391c31b4243125d7cfd117da4ccc83e8e2f20de40d47008aa3257e18c484c86531f4e470c6d08f738e364312953c8431dca40027d1c8431f4544c638d81ad1e12167c6c58c811a0a44c438d81ad17ca2f3c6128039200a0d1474389c11e8e3ebc0a380091e5e3e9c8e490590abe431490f90d1013e4262898ced922623d447868faf00123cbc7d38e6f0abe43146998e090efe107484c90931f0e18c44cd90352066252439e8d9920c93cee5f294409f431c6c0d690c7040238e47d7528199c201247a8893b0a8243c47d751fba51a47ec715539d9e024e72a41d4831d3a231c77e93af251a4e240b78be52881512e6498c972036336ca2553399afe4ce28fdd1fb174a40ea925cefd0e9e492c9408fa11e763f5433a8f211d3a4a9c9408bbb1fe23dcc959524b9dfa31546278d0b18b232bc9258baf190234147f790f31e023f6c7f08d17274e1fdc8d3943324963bf45d78c811a0a3fbc8798f011fc24e9c3fb8c55189e342c62c8fdb1a2e4a0c5d78efd18aa313c6858c59190234147f790f31fb6345c5f48baf1dfa32046828fef21e63c049d38fe12866492c3fb8efd190234147f790f30fea46847808dc9204a4c0471393d30d32411479e52839dfa32046828fef21e63c046578b95206e4fbc7c58f47148a0adc993928302de4bdc8128e26a507372479b92bf028e23e4941901aa34f3f445f98b95251a18b48d390af25f6394c7484f3b97763fc4959928d1e76314c0b78bb51766397c94f87f69e772eec7f892b91faa19d464c8c951b9249ec74892c51cce247434c90471eb20f9c79d4fa188be3ad494d4fb197de529a7b9cbe902de51028d3c7f52342397a9d6cd89209e48ec0108f40a5ef372434c8f3d1eb20f9c79d53bd9b024ef27d1cc2515fe2c7c74354339dfa492c5d78c811a0a3fbc8798f0118aa313c6858c591fb6345ca19928d17563f849d387f717d218b47d1903b285a3a429d3cba7290150ce9468bab1fc21fd48d08e531d2240ec5d393d90fed2ebea418e9d118e492c77e8c55189e342c9468fd518b232bc9d792eb0ffe345c5ca8baf28664e9c78090f325ee3fbc68293b919622e549d68f8aa5ef3e245f992f70c5a42ba9d3cd3f1fde43cc9ce53ad9b9240dc52282b7257e4eb499354339dfa492ca418e9d118e31546278d0b18b24bac68b928d27122fa49d787ff195e2e5477e8fd50cea4a347908e9d118e50cc8fc8e55174e2ea49d34bafa51a2ebc8fc8e55174e2ea43fb4baf975a2ebc3fb4e5f97e6361498054839dfa3f5433a8f20a86717eca1953a78e024e9c3fb53af9dfa40dc95c8f05275e34147f790f31e024e769ce9480a77b257491a524b9dfa40dc95c8fd50cea31546278d0b251a3164657924b277a43cc7f78d3f1a0a32046728ce71e0a3d4479087ff1d3a231c97593891a2e520c6e490f31fde3f5433a8d051e423a74463874f08be40dc95c93b91e0a33946738f5125b605bc3ff8d271d2232cc6588c8117324a3475a8be91cbe47e472a8d5b222e4d548d38eab1ee64afc8129066a9073e249398e55269e47e29decefd251a492c78093bd175631546278d0b18b23f6c68b902d195e520c7748caea907520c6828b991932324c64a8c97194e372469580090f8a47146d291cf1f621ffc96d93ef20663d1c6d38fa11dbe45327d8cd2b1e5e157c00491c51c721f146e481ad194e2fa46828b99206e4ae464c8c93192a325c7848f371ca63a4481d8fb127de2fdc7a392bf0d3a3e840a39151220a33ac677909b078a4532a41cfd11b222fa49468e531d2240ec97d8d5b2906394c748903b1b0a5152939cbf31732356c24592729cbf2fa46e48b991f5a397c95f93111e4543c672790d69dbf37748a84fb19b92329c81b8b251dba40cc6d38fb09757455472c90eea77b3c049ce9480a4e7469c88b4fb1a5723c142cf8c9919261fd459291a11dba406c81987c5229a37647e08f86a4973bf481b92b91faa19d462a8c4f1a164a3462c8caf249643cc7f78d05190233946738f051ea23c843ff8e9d118e4bac7d88d16a49732bc77e8c55189e342c62c8f011fb6345c7298e91249640ea7d8d20f28d24bc27e5d0b7257d3bf66578efd1f96339c7d88d050e9e117c75a92731d7619d47908e9d277a2eac76f8bb521e240245fd8d8517ce503c28e8d3f1e0243cc7f98ce329523864a668d8517ce14745d88d57297a48fc7b6818b1d5653542a08453295601946f890c50f9a003c8c98ee7282153369538575103e533475585d528f23ba493c80650952431466a94750f9953366d3881f0aea14744f6900f126e069c1d28a391f4e38c48a290c9288a533466192231516377c84f50c998e643225fdcfb11dfa1d3c22f8eb519ce34149398bab1d7619d476f8bb521e2402469f8f89277a24ec7908e9d281e3c048798caf17322fec5ff949d1f623bf43a7845f1d6a339c682927317563aec33a8edf176a43c48048d3f1f124ef449d8f211d3a503c28e8f01195e52f486282011c723ebaa4ed2a70aea207c6e48f3b16ca35248078e29293a) (q (ReplayFast.packedGroup 6 0x4ba67298ebb1f114a167158eb5250a3ad45d28ebb0cea3c8474e92fe9f673ecc925ced71e423a72942ced71d3a3aec9424fe19d6a3f84748924b21e6362c818900925d24a9c88d903120124a9c97494311f61446e59492e727b207449608ebb140646847c4867522e62edc528862d0bf6076c8668fe5223635a46ac8e011be6386418494411cd2399c6e1940d23663b9c6d19086a883230c83b5431940646843fa9469176d4a9e9e3940725cd3f867b18ba52075492e68f8e5d1e02492c7f092a71e4a3d8c8048f17205e50c43fa91a11f614a9e7f08f251ec617ec804524b9ca63a4277ec74f08be3bf492592a728824a3494492c518a62eec7f892b302de39da925d24b1dfa32bc5d78d3f190234147f790f31e0247a40b793a71b9234ac5b2904328b6409471353a79fa22f9c0b793a71fc240dca248d8517ce364438d8af52572325464b838921d20e246c28be70e362bd40b7944b260a336486287cd04023d647538f4d234a48c469982971c124afc8038fb520a53d3681d8e531d214c16a258ce3071236145f38d910e362bd495c930517363d349e98ed91eaa51fc70f92bf037e4aea874d0e90e36320486287cd1d363d0c8ca50e9a1d24c145cd8f4d27a63b64711947f00424aec95f5449a64e4c0c0e887f7224a5122962cfd50cea2eec7f892b924f63a446e48d2b16ca410ca2d92c51ccd34266d3914ca8832eec7f8944125654ade71a92b6a54f3ad494d4f4380ca3d0a7dacdc51c4d4aee8298dcd1d51512e67183890e363b2ca2592bb2896253470f8f54a57733f466c90c504023a9c699841d257551465cd8d5b26a932266448d109e9b2fb46c2923324763d34a285305a076394c74850e997da36145e78d9115ea05bc8748cfd1ca63094748903b173644b49828bed1b0a2be401c8feca60b4c1491953018a8242627d1c41d1a65512e6c28af51d8e387c7aa51e99dfa34fc6408d051fde43cc7808baf249640dc65791e9264e512c7d18be70e36394c748903b25723c14784859f274e3f8464a8c971b0a4c047da92a7140605ac8d091ad1a123b648bd915d00ba44943fb944d1ea2386c03282e90a824f3434594131d364b4a7d1d24b1a7e512c38d91e9264e32bc77e8c811a0a3fbc8798f011ca63a4481d8b9b206e4ae479b8f051e12167c5dc8baf1bce378c6608c95192e32f47e88ca71b9206b469580090f8a2d947978e6f238a472c821868b28b6389c5f2902502d646848d6854500ba1a147d18ed905d21b2c7a892d719b236ec703838d1a66522c826903313364f6a6ddd2b91e0a326464992bf27da45346ee8dd520663e1c4279358a89b3c246c292a71db22e6c6718cd91e1a51347638bc1260e37341b08dd525524cd44cd8e09206629dc6dd92d7028e51647264dbb944e3eec5098ee0a89747a49938efd1a7e32046828fef21e63c045d7924b206e32bca258c731ca63a4481d92b91e0a3c242cf8c93192e36145f69301254e46b47ff8ed9120a336c6dd8c7325723cdc7828ce31bfe3c345b587f9289a4eb4a284dbb9ea2386c6848541279a504c6e683612132194c1348e6f239e3adc8708dbb19e24082a25ccaf23d24c9c7848efd206e4ae469f8c811a0a3fbc8798fd1194e3cdc782924b1e0231cc5d78dc928963b64421859f1926325c77180090f8a2d948e78dff20864a047a88e1b257e24ec20b8f3d1f52400285dcdb91c514f367298e9120761b146c293cd1ffa36547138f871a8f371497e4d099e6e342495f82972475514614b92be9f53360471351e99dfa34fc6408d051fde43cc7808baf249632bc8f4871b071234ac0048fa7218947a67e8871b0712394c748903b206e4ae47828f090b3e325464b91e90e360e24862800f1c6a35242af8fa911f251427d4cd8517ce2e6c81b92b91e6e3c142cf8d09257e3b1c14b855d26e6522c8198fc11eae37347c351e99e1a338c0328e1b185247a476c82e9218a3ea434551e997da36145e78e531d2240ec5cd8bf925723cdc7828ee5007247a46a386a3217547a695f8f4d24660dbc8f391e917c23fb42178d289e9b46942128f591c4e28e448e8dc51e994aa67848ee5260e424c9548ed89a7f3bf47ea8d3f275e4e747c4816f1b0a2fb473c539d9dfa34fc78090f3275e26040b78baf249632bc7f78d05277240dc3a7845f17ca4e745f28dc91a4e3a4495c8f052722339c6728cb7196632c47ea867519820e247248ca325222f946e492b91e0a3f5433a8039200e399c83393c1257e002482c8cfaa5233b6494890071cce39a49e080091f4e431418f90aca73b4d449934d3f9a7e3fbc879939ca5e30c5c14b92f0a73f30a49cf53d3979e05bc6128039225a08b47f653019b0a2fb473c53078b3e504c7c38ce3260d4a0e6cd93cca86748b445690dca0472f9c8118e26a207150488151a7874641727edcc73218d4eb663984ff218e323c86b50bb86de47a45ed4fcb9bb2270c8104f3b98e6348a67dcbeb0d4650849cc8cfb1c163c9c0558b7aa74b361c57a8be7207e47e472a8a9d274a413c9bb5483a0c213d482f4baf975e3bf4a418c811a0a3fbc8798f01251a2eaca20c16f17ca510283ece6f1a652ebe77e9483190234147f790f31e024a345d58d8b206e492c6278caf1e6e394c748903b173635545d78efd251a520c6408d051fde43cc7808bab1ca63a4481d8d55195e) (ReplayFast.packedGroup 6 0x3cfc6dc92b31da936e6a0a902d1b723a6475d86751e423a745948dd7282a16bc66b8da31e1e32049f892ed1b9a4cd26dcceab0cfe36e28f4d1470c6e34ca69fd2b119ce33947828f1f1b4605bc7e04baf9abe002ca014ea19b46339c6728a4f26ea4ddaa2fd3f11d554ace59492db1b45500e6cc89ab280536e666b85af1a660d6471a8d9ca4db2fc401c8d28a73f4ac46728ce71e0a50845f58da313023aec7428ed50d464e7ca469376a82b4ac49c88ed9007250529e5cce719ca4f2aa0ad2b127223b645f58da302de16e492850a38d52116469451b39b4626046738ce50d464dd478c9376995f386c3548e1e9c6f19fc4628e371e0d423e8638c5f1a4540565f88535246d32d65f89236a8574ac46398da3196e32c46cb92e111be3b64a158cdb0c693cfe6018f3ea6e3368c74c8f0f205a32049b8903d208219d45cc83fd1e42445c74e8d5725d94dc63e4816f17ca1cac91b8d731ae249945ef91169e7f4ac479f8e991dfa3c149c88da315ea3c3c3448e9319ce33946408e8f1bbe4dc48f68cb5202a3b6466b908f25623bf474c86891d1e4e447828f3f26e247b465a9015195e3b62847d08f1e3e16bc8d9932d214619d47c48f2126f2505474e92ed1b9a4cd2851cebb207a148c67c508fa5623c146d183f319ce3394708908f207a3a14219870726ea386c70f8357149e3402847ce991e1e3a4c64086751f12423c7908e9d1f994cb699680ab049e38ec9915015a05a4054351859b20813c4640f90c4996b32d4658808119be3c446fc4e73812a4c928d9d2b11d323bf49c88f051e7e1a249b891ed202a3b647478ddf1b46139c7878e9319ce339465a8cb1190a320c64091b326f232bc7c49337207a3a1474e92c516fa396c81793f10baa2e64976919d1b4e386c84e8e1f026e293c8eb93811e3d46ce9588e991dfa4e447828f3f0d124dc48f690151db23a3c6ef8da302de3c3c6738ce5236639cc851926d1f8236e49ec8f1f268a16bc95951b3a5623a6477e93911e0a3cfc344937123da405476c8e8f1bbe368c0b78f0f19ce339465a8cb1190a320c8d992871dfa3a64344937123da3a3c6ef8da315ea32146418c811b4e517c6dc8b28a8bf342c78b92c527123a747fd945ea36742744e781371b3e475c59491b31d424e047e08f1e995f39cc6d1816f17ca362c73c52b3800a41ca851cda302de339c6728dcb1f823c7a739d2b11e0a368c0b78ce719ca39cc6e591d89ce74a1c6428c811dfa3a643448e8f1bbe39cc9c48b7d1906396c8178db924d947667e08f1e98a748b445690daa4db329c6ef8dab196a32c4641909d0a6210c4797919f245a359c158926c9ce732d46588dc91b4e406c739909ca70316bc6e690729d434a1c6d18af51d323c3c64092ed1d3a4cdc750938126f64a2a750d28719020a5c75051b39b462bd474994151f1240f49f88e84a82b062ca0a4ea1862e4a2a6dcd2b11e0a368c0b78ce719ca3f0478f85af1ac236e46da8cd71b5641cc3ea85db1cde436c3cf914b173a3bae775920aa02b339c672942120294dc66598cb126e23bf474c86891d1e3a846f88ddf1e1e32146418fa71b3e2ca44628da3196a32cc6589091218e1fe45ce8e31222e358484e53718ca6424280acbeb163e368c4c0902d17b2405457f8c252081423e6d18af519ce3394847531b903e3672750ccb5196632c47508e310ff24242847cbe7211d37e665b8cb118e623c279fcefd1d321a2465a8cb319623cfc6018e8f15163a8471887f91bf13cfe9438efd1d321a248f68f3f1b4609cc7878ce719ca32d46588c851906320498d867f1dfa3a6434491ed26e22a2c6018e8ea637451c6858d9f21ee18dc2ed8f17139e3a846f88a8b1d1e330c98d91b3258a3a747908c530cea3c7c75d8dd923b23ad46da8d611b4e428c9c485251ff6362c7178ebe9fe3482c4e74c53a5624e446d192e11db2136486e52c59c563a647878c812719368e9588ce719ca3d4478252e19842365c97051b3a5624e446738ce51c121abc4298f1f1db2365c6109264a6e34ac41f989811bea3a64787902d21e6339c6728cb519623a849b889cf02760d2446e8ecf23a23f147698e090f4e4e447828f1f1db226c47f28f271d7e1e840678d009fcb1c749b7c78117b14dc665a8cb126e23a827d9cdcb20353e9666c90e096ff3f5433a928d1afe361c73391551d2243ba90dcbeb0f464b7a804d031201150fe71592e91d2247fa951d36926cd40de77b8ecb0d113b3663991f11ccb399478092c0a5633fcc9588efd1d9a3cfa70acc81250e4baa7bacb4f250f231c74e92871c2a3dd27f9cff31fde43cc81b92a3287d4ff69fe8efc96fb2df45bc8b2916fe486aa20cecb1e1f31747878efca15b336c36590aca50b347c72e8fc8a3d749248f58406a4bf482492f4fe1a40e176a925d209019951a675a94691d6a492c9428fe0a497454c75d867524963ad475d8675288151a6a348eb51f4a3ad47158fb3174a3aec33a8f211d3a4bfaa34d1531d7619d49b28fb3174a34727d2d03120124a9c7d28d191d7619d49254fa5a0624a9c6c58fa5223651a27d2c13f0bf640c45f292e727b207440ed92c1140646847808fa50fea2944755936f0b5a3f92a06cdab19be473aa20cba51e423a749008d1ca8632f945e78c0b181a49441169004a2371fd48d08be51cf14a565d4929524ed))) (q (ReplayFast.packedGroup 6 0x339c6728f210cea509c76c924b1d0a309465b8aff207a38dc78f854d0c7a4e7a65bd2b11d323bf49c894271db23c8433a924b1d0a30945f58ebb1e0a368c4c0868919ce339465b8cb319624b84a1091ed1c164ac477e8e990d124e44a138ed919ca339c782942123da492c79086751d0a3aec7878cb31962321464188431382435c81e8cf90ca602ac7d38d9f0cfe4312705ce871c161fb467c80ab21ae3be45bd539fa73e47b271bd2b127221d8c76c52e1a5624e4476c8e85184a2fac6d18981163e34a2925d2b11d323bf49c894271db250547008f051b4626043448ce719ca31cc6018e8f19be492c9708f1f1c6e4ac474c8f210cea37e481e8efd0d12300c7478cdf18e64e44a138ed91d763c3c65b8cb3196232146418843119a18d467c82d30e7602ac71a919b1c7634e463290d09c6f38dc9588e991e0a1a246738ce5190650849e591ed266e329c95b8e631f6538de58f8bd8a5c3368c1f98ce719ca4b8470d8e1f195f1aa48d9c3571a014b864c08c23243537e6958924b1dfa3a643448c031d1e337c9c894271db23c8433a8ebb1d6a50547008f051b460fcc7878ce719ca321464186e91bf20b4c066919b25c23c7c8d991ed0b1232bc75f52e18aa6375c904524ba5623bf474c868918063a3c66f9391284e3b6479086751e0a339c6728e090ec62bfc78f903d1bae1ba49254caf819e34043d18caea3674ac46399391284e3b6479086751b4632dc6588b2923664b843e483fd1c6e40f28d9d2b119ca339c74c8efd1e0a508475d8da313021a2465b8cb319623a3c8d9876319be18d47f293d50e7633e481e8e3b2221509e9588f210cea505474c8efd1e0a3c3c3448ce719ca32146419427237a03349918cdb1bf23a848f694030fce50ac78f54039dfa3a64344932318e6320c7878c85284e46f40668cdb1bf23a041bd91470c6e2daca0a9403180a37440ce8d22a8073a3c6648d329d434ac46418e991e1e3214a1391bd019a4c8c66d8df91be231cc65b8cb10c6a451c31b8f210cea3aeca0a8e011e0a368c1f982fd19ce33947508cdb1e4219d475d8eb508be34fc6994ea19e3e3a84a158ed51b32500c6b88c12a85737c4a0a8e991dfa4e44344808102ea3a3ca15903ca6474ac49438c83190a509c6858f171d323c3c8a388411e4219d475d8eb5282a380477e8f051b4629fc3448ce719ca3204742932319f24b7474c8c83190a509c78791470ff232cc65890d6a5bb47b496e86191a4a3c7c31e87430ef23b549c48ebf0a963fec4cc906ca5bb4ac49438e991e4219d481e8ebb190a320c7879427228e21049918cf91d0a342c78b86370f8a3a0475a845f282a3c146d18ce719ca320496e84a91d6a38046d18a7f19ce339475093751c36387c44e92051eea4a1c2548e011b4629fc4428c8102ba2274835942515ae3fec94b5205a40a41aa96ecf1f1a7e4b740ab9389274a4cdc6e594329a4b4a1c30c8e011b4629fc6738ce519023a849ba8e1b1c3e2274838906b1ff6152c9c489ed1da946fe456922ca40b152c76a532381564c8a94bce5523fa47e40cc80bf252e3afa96ecefd1d6a117c69f837b1d321a2476a8dd325ba3a3c66b8dd72409509e7908675196e32c4a138f210cea3aec75a845f177646fc6929330a37f4ac477e8e990d1246fc8f68f210cea3aec75a845f1e0a2eec6738ce51fea3bf474c8689237e47b479086751d763ad422f8bbb265a335c998532d9dfa3a6475d8eb508be34fc4628b29282a1a249968d3319f20d644f486191c6a4dc47478dd7241237c482d867f2189416e7008da301e240f4337905a9feb3c7c99892b119ce3c146728da326ea386c70f8ebb05fa2ca45d78ed51d42505470083f319ae377c1ab8d011c1210cc81e8a8b0cfe48247fa54279d0a31cc66d863505a638d48474d259dfa3a6479086751d763ad422f8689237e47b46928d3f19b62ca46d18dd72496020496d8ed4a497492c6fc4d25a562336c5948eb508be50547008f051b460fcc17e8ce719ca3c7c5d78ea126ea3b5470d8e1f1a4a377c0408df906ae03346808e09241134965dd9330a6e32e646d184e7184e0ff4247854b1daa18f40ab93709a7f2eec69f51bfa5622ca479086751d7650547828da3237e31cc8478fa70ca634928dfce85237e1f9c96d8ed4a37f2ca45cc8d63196632c48df9337256e435c65186530abe39bc7979426a37f339c6728f1f1b1246fc0df8e1f282546fe5f38d911b462bd46738ce51d8e48cc70f8135237e386a69fc5af26614ade6598cb1256e423aa0ace991e1e32dc6588c851906505469f91e91e4219d47428c7319b618d41698e35211e466a8f4cc851d3a4b145be8c831cb6342c74c8da302de3c3c6408be523d2207ca5392eca3d33bf474c868923d247b464292c516fa320c72d94c11a1547a69588d3f282a3a6477e8f050d123a4c6018e8f19ae47a474286751f9a368c0b78ce719ca16bc8ec4fcd9f9a375c9bc8f891b964cd27e6d2b11e0a368c0b78ce719ca3f0478f53799e423a746d18af51d323c3c6738ce519024de47e69392a3d3505477e8e990d12300c7478cd71a7e3c3c65b8cb1190a320c639863505a638d4847919aa5bb078c6138da30e564b72a62d141298953066598cb1298134fe77e8e990d12300c747941519ae3c3c6428c831a7e16bc8f48efd1d321a246018e8f1a7e) (q (ReplayFast.packedGroup 6 0x4ec40b7938f1b0a4e5a70bcbf11c2e05bca534e17a5623cdc7958f05271e4ec474e9434a8371e8c7a053659a1a455462e9364a8733a646a2845f1d6a50e48f84fc3a5623c146868c5d27d23b2c9cb8fc31b16506a9f4d3e91c2d3f0e74c8f2b272e36349498d051fde43cc11d86751e414e1e9588d0d18ba35ec9c392b11d32372c6bd8db71f864ac46bd8f05276205bc9cb4fc39d3a412c83e8bf11c2e3b2c795939700724af47828d0502de280c0b58fff23ce167c04b8a051f0e3f0c3d18c231b2a40748538bdb1a5245a49af8e01042e257c7018f8d206a10fc7a34fc3a5623c1470d8f411efe1aa49da84591f854e1e8aa92011d3a3c149d8816f272d3f0e6128d289c2f3c240b78e171d514e5e01c8cb4a0fb523c6868c5d012a49da94dd29b1e563cdc0b78be520fa4e5c94d8f2b1d9633f45f28c511f4e39bc8e18da119da3f0a9cbc009203635ec73c4ce786963a3a83ecd0d18ba3cac79b816f20fa2f947958f3702de529a83ed15524023a7473b9336a86b523c6868c5d153a49da846cd0d18ba523c0c58095266e423294dd48f1a1a317494d8f37277233f47f790f3047619d47908e9d2402455497f8bf9177e2a749c78d8b02de407ca1a8be5270a4fe40048e0920f94a6e94d92a119ce343462e929b24024554a4792ff153a4e5c9c7507d97c641f29cbcc730e3606b486382011c723eba673d2b11a1a317494d920122aa412c782948f18ae31449da8ce70e364bfc5fc8b9b012a2a749cb92bd271e3c240d68ed91f5e00247d38e6f2386431c6d08ca31a6638249c3816b1ffe479c04b8a052261339e950929b9d3a525c74c8e9d1a8a117c75a929b1a0a3fbc879823b0cea3c82a4bd2b11eea3c149d88d0d1fd2525a74ccff3250e3a646738f2b291e32046868cbb19663ab47fd92f127124e3c5dd8be51b4605bc2dc9250977732046738e7d1d323cac6558ca917763824313932707123ac426b8f2f1dc532ce6738e991e5632cc6c28bed1b4605bc73c4cb3a71e339c64092a11b4605bc6598cb121ae157c797941c9cb71ba49034f1f9c0241ca727ce4f1f65339696d8ed499cf4ac47828ce719ca3c7c72d9415250e396c65b8da302de32146418c81205e385478b9427250e320c642902f1e2e4b1474e8f210cea3a647878b29228e1fe465b8e1517de3bf46d187ff0d1232cc6588c811fa6320c642902f1e2e4b1474e8b291b9a38bc7ef8da302de40927e9d03d1fa6426c8f654279f624e2278fcf1f17ca509a932c2b12459302e6058c0d24c94f160b793c51fcd468e5f29006a82b505465b900917de3bf46d1816f23464ac45c88e992722368c3448e0900723b64a108d7b1ae2445c6f88c0b1a7e3a3aa10cbef1b4605bc73c51a38b72494269fcdd719ae3f867f09072a82b4b1474e8f210cea505494392b1258a3a7479086751d763ad422f93911b4605bc6408d3f17ca468a69fd38917ca34fc76c803928423a546e68bbb1c5e061c79a93309d2b3f7c6c09236a8434ac479086751b9a3a645f28efd272234fc76c80391e0a368c0b78689196632c47429007184a50847ef91ed1c5e1d940c38e94a82b505481e4d3f9e4219d475d8eb508be34fc6e68bbb26624de66eb8cd72669468e6c58da302de39e2717cc8519063a6478791470bb643dc7178cc31bae468a717c8cf0d5e3e7272dd2b1250e3c146738ce5190a320c6408e5b1e3e38bc6b88d8b26f2189c49f93df196e3bf46d187ff1d323c3c344902d190239cc9438cb71dfa368c3ff8e990d12320475d903d0a9a18f43a191ed1daa4e248048b9127323eb49454e738cea3c8474e92c51ce64bb48048eab06c2055c5c891ed1daa4e647498d18a7bf40bc78b92c527124f7c74e5379a50e32046c593791d3a3c8433a934d27121d0ca0a903ca69b32dc6d1816f20122fbc2dc9250a6f332dc6d1816f258a40245f785b924a13a4e7d68ed6a82b368c0b78be526a138be7178da302de2f9491b4e2fa562339c6728e991dfa3c1472d8f1f0d1238bc8f6854d196e189c81e86751e423a749629415201138be958928719ce33947828e5b1e3e32dc6d182731902505480492c51d3a3c8433a8ebb1d6a3854313903d0c7a1d0c3bc8ed527123afc6af8ffb1c5d385670a8c8519062ca468b902ea7bf3c843a1903d0ce950566d1816f1fcd396e6d1816f1f81509e6c68da302de39e29ccc823273532de9588f051b4605bc6738ce5196e3f0478f526597ca4992684cddf1a1132de9588e991dfa300c65b8c150d123a3c9c893991db23214a138e9d258a2df46418e5b1a1650546d1816f1e1e32043138e73207a4f7c95886751bae16bc66b8e991e0a1a249bc8e92a7bf4bb45f293de996f4ac477e8e990d12300c7478dd727224e6476c85af19ae3214a138e9d258a2df46418e5b1a1650547828e93196e39cc81e867526f2509c74e8e991b4605bc7878c8125da16e49a6537986c2055c40f8dcd23da4de47c4901b00121f147d38d3b298939ce64292c516fa320c72d902f1c02368c1398e991e1e1a24640854d0e8647b49768d571b1641bc7cc8e72996f368c0b78be526a1492e6ab9116a4cb358c0b7923724a235cc6b6822d24ca2e14896539997e2368c0b78e60a8433394673942117d6358c6d1898117321a8c9cc948d068a387c8968d931c35509e95894151d323bf478293910d12) (ReplayFast.packedGroup 6 0x3c147f993b10fb2152c30c8a7f254a41ac4cc9034a26351ec78a929b1a1a31748988f1528f62fb46c2929b291e343462e944f18e6529c900904b1c2e50d48aa92a127a605bc7ff8f911e123cdc04b878f257a32249f0935b0e3606f47218eb925614f4e01c8f1517da361491b51319db233f47db8e9d2402385ca1a9155257a44c494c84d71c6a41f2644d29911f23f3c64484d69f23280c7ff8905265e48caa53cf1528f637bca538e9ca89f3c54a3d8def276a513c78a947b17da36146c8929b1a1a31746558cbf195232ec7c88b9d27a63a74900943520fa455400791b91dce3e0c7588743217d513e01c93e1289e529c74e544f908630945f68d0d18ba4804a1a9155289e3cdc97853d3a76a3c149e993b0a8f73c54795947b19fa4ca67958ecb1eaa4ca45fa8f37130205bc6c280391fda32947b78c23183634a2a3dcf1525363cac765947b1856388c66c8f3702de315c7538d331c122e2aa3dcf2b1d963d5479b816f1c3e51ec7048b8aa8f7315c1748ea721b94b5666d92d4971b4a6c65f8cbb18e6336c69d8b8d001e08048dc8ea728f551de6e6836128ee4a8278acf152536351480f8e911a1a31747e3929b270d3f1e9c78f2d1e563cdc7658f2102de03c47928e9d1f12480411d92a11f8e3aa45f294b71a8a117c75a8cdb1a7608047538d33083a3f0c75554b7a0fa1f345b5800f1c7638c46a48ee7276652dc9c2900722aa399c80b891d1a221d0c02b92d8a96f351422f8eb5195632a47048627296d3f1e7958f3702de3f029c3cc571c724e1c862850d2455315e62d8c570402431438d90fea70f316c62b8fa7245606b487e4f159e2a3b6467e8f2b271e3edc74e929b270e41f683e90c499133a8c6444f159e2a3cdc0b78bf11cc14e1e62d8c570f9a08048c88e39035a3eba78ad29b1e563c149c78f1527623a74950871b035a43141008e391f5d3e4694d8cab197e32a465d8d231f22003c77391b91d62154c85f507d8e364a82978cf2b17e24bc2898ced919fa3c24795816f27c2189c5c54e17a91e343462e8e16a80b3734a0290169bcf3d5499a8e231856387ca1d82e921b950ee4f48e6f1d6e194ca1d8f9ca66b375466c9334a5374a6c1c48d4508be3ad46868c5d1bce3cac79b816f1e4a3f0c755823b226239dc83e8f88a2633cdc0b78de397ca16e4928507d9dc600247378fa71c1200e483e8cfc9c673fbc6a2845f1c020d8412a839b1d5238648fa8d8d1b3238ca7e1cf2b1e6e05bc5f29350a39b47347e182649bd337a49284de7a5360e249f08de71bc6523c8988f0907124e1c9f051319d963c145f2913125e23b647e38e3d1bde3dfc2a291a126a13dfe7bf8e071dd24a6c77187c5228a38c400491cb1cde37249d88e9d071232fc65d92a12936328c6998f67209a3d44a1194649eff0e345d289269c7b3f1c78293b11d3a3f0c8e692ab1a0a167c9f08627179e343462e938f1b0a48dc501816b1ffe46b48bd916122ba241422d8e3d22ea3f1c78293b11d3a523c6868e2b18ba3dfc5e38f0518663d449d88e9d2556523c6868c5d26da30ec95e92a125fe15045de8fe30bf24d7c53b92c8978f48cc5e38ed724ee2f0414b9283257a4d7c12a8e449eff4aac2cf8f051c363d04763930726da37547bf92bc9c7b38f49c78fc71e0a4ec474e8fc3239a4aac6198c291ea24914983936d257a0d84a3092a09c7b386c7a08ec726da4af495092ff1c7a51349584e3da24a0992a30c2e928c215046518e3d213149167ff890502d63644801924524654bc678293b11d3a3f0c8e692ab0c4e2f3c9788f0527623a74771800920b23ab43138843184a4f2474380971ffe4362756d3b518e6526c95052f1a71e36446c28ee5246e400c0b58fff120a48cc76381352272308c80250379d3240da954d2a925614a1e94392f0a5d74a1c9754ff39d5a3fca9afce9926bd3af674c874f1d7a4d1c8f64e8d9d323a3276cced925614aae95592b0a2af3dd48ab50fd9d3243f28c8ce99232147e694391f899d33a64674510b9d32442a887ce99221d443674c910ca32b3a648ca51519d32454287fce9921fd3bfe7ba8efea06b3a6481a51499d32452277bce991ded47f67ba91fc9e0b3c149584d059d3234126a2ce991a8944c65f2816f26a13f1e7e393b49f87343462e8ba724ed47366868c5d175249da83ed0dd1a66328c18f90c6a6ab2e649aa538797ca05bc9a84b8b9b0a2fb491b52539b1a1c1c9298b8b20c1385e14b9276a5374a6c70b92b11d324a6c6868c5d18a24e1c80d80092386368483e816f1c72280400491cd1d9e47147d38fc317e239e474c8d0d1b164a24898928718ba34346c5915524023a745f88e0d1e4219d411d943902de32ac65f8ca90a9a420484c8e0924a237a49c48c910a82323c0a390c7244e326c3455389a50e4e246865439a6c650e463990c70e364e22898cd051fde43cc11d867526c93f0e0b78fc2a0fb167c79b92ab1e563c149d880391d3a48048aa8d8b20fa4e5c95e8a0302d63ffc8f38097140a44c42a684531f0e4d7c80e86a9283544c69588f371e0a4ec474e907d257a406c71c8a0100123e9c84c92a125623cdc78293b11d3a41f495e8c5d24023cac955948f1a1a315c6478e55218e3f6c5fc8bbf194644c49da4e17a562343462e8bf11c2e45549008e9d1e0a4ec40b793371b0a39e2a53d2b11e0a)))) (q (q (ReplayFast.packedGroup 6 0x37d473e92b5280235347828d712762189c9aa87ff02de49441328b891e912e2e5c58f2127ca3cac79b816f0ffe3c5494d8d0d195a189c6f48f2b1e6e32b4313816f270a455a6f4d367172a0adc5f78f49246e49446c58b89215a47f25c5cf2b1e6e05bc3ff8f152536523c6868c5d1d3a480497f862721da2efc8569367056e2fbc803cf4917124942a48d48f1a1a317490092ff21da52448aa4cad995a4d8c7958f3707e605bc765929b1cfa2f94313900717163f7c99b83ab1b8a3ee45b290431a9238cc6f45253a91e343462e920125fe43b42459366995b3cac79b80f102de3b2c78a929b1cfa351422f84a90c4e2e2c99b81ad1b923ee43e28e31195a189c2548f2b1e6e03c40b78ecb1a8a117c9299359288d32b68568eff26ce2fbc9ac9471288d42b6a478bbd26aa42b278ad29b1a8a117c75a948f1a1a317478a8cad1e563b2c6248e090c4e08d401c8eab1d5233f411d867525463c8474e920125fe50dc380936322aa0d846e68de698934a6c6568f2b1e6e05bc6f150ad974e2ea413253b59e563cdc0b78de2995b3c5473e948f1a1a31749fe93e126ce32b478a862727c132b665693b517ca523c6868c5d1fb23cdc9f387ff02de3a745c5923724a24bfc9c78d7b10962efc0d68f49287a0ec497190ad19f932b66568f0517ca4ec40b79350995b3a7497f8cad09164e3a656d3fd26ce39f4a478d0d18ba480482592ff286e2efc38092bd22aa34ac71c8a01001241648e08f2f276a32b46548f0709fe44342a08c4921324b8c700839b066e50f481a80630506477c8304f159cfa523c6868c5d195632a478a94351e563c149fe93671d6650d479593fd26ce3c1478a8be51cfa523c65f94370afe289474e933728f63edc9d881ad1a5637240b7800916ca0f9c73790431a9246ec69a90071fbe24746f4874311de2c5c6ba8dad208e42cc2ff913124ad3ace95e8eb31c1200e49d9948f1a1a31746558cad19521a0c24591fd25fe23e474e90811f6e0d9c06f88ff1db239047538f951e0e13fc8ca53b3a71e06b49d98f2b1f6e34d47b2922aa7673a7490092ff0e02455447c93b29d67523c6868c5d1d66523c6868c5d28da05bc9d88e9d24024bfc380915511f237246958f691c723d445008fd6a8db06b45f2901f1d22343462e900728da06b46868fe91fbe3bd46e193c123fa2d9447c8cbaa8db3a74900904b1a0a3bd47f7915521e63724695823b16ca19d48218d491fed3ace9c7848b25fe3a749d8816f17154ece94e8d2aa26333cc8c94d359c1200e469a8ed8a86b3c5473e8fd91d9650d433a823b21e63fbc682913126c64ecc704823500723aa467e8cdb1d6634cc3a1835928f651b484653b39fb250d433a823b21e63fbc6828e7d1e2a44c49b18ecb1e6e05bc9d98fd9286a19d411d90f31fde341473e8f1522624d8c765948f1a1a4ca475487431a76362c9804d3b9e6e05bc5f29236a7674ecc73e8be5200e50dc74e8fdf0756523c6e38d3b1cfa2f9480394371d3a3f7c1d5948f052e02547968e1728f534ee77f93670afe28947968e1728f54ece9948ea89c2f48ac835cb651977410c6a48de8a86f523c6868c5d24024bfc87694369bd324746f4547ba91e3434980d1fd22ae50de4119366a6533cdc0b78fc0a2633cdc0b78ecb226215347e08ea8a2633f6433a823b21e63fbc68291311e6e05bc765932917ca3acc7548d8d246d4ca667e93291e5a50dca3684ff0abe4c0488651319d9608d401c8ea919fa153475954359d963c5473e948f1a1a31749518f211d3a480497f88230e02122c8aa94351a1a31747908e9d2402523c97f870122aa208c79b816f17ca407c74881ad1b9234ac0048b651d9e410c6a491311e6e05bc80f8e91195632a447c8ff71c124202898d363277244c46558ca91c1251ec4778eb0a263401c733891d1bd23cdc1f98ecb1bea380447787431a9e38a47548dad1b1a36648598e0f20c950d69c7936311f250d411a80391d523acc67e54359e6e05bc6f14de99bd2425aa3dccab1952420278acd0d18ba39f47928d4508be3ad4a47901f1d2232ac65493b523e23cac11d8f370cea05bc9518f211d3a480497f88230e02122c9b191551f1223e46e48d2b035a51b45b284d7208635247fb8e0921013fde47c8be5200e399c48e8ff71bd336b46f49046a537343494d8f1528f650d48988f1528f62fb46c2929b1a1a317465d906b17da36146558ca91c2e2fb46c28cab19523c149d8816f276634ec0078ee71d62382491b53b3a76a1c6c86287cd001e38ec77393b325323e0c9718e0113da2c5c952935e9c2f3a7470b907d001e3b9c94c8eb1257a382479b816f249d41ae95a8e9d1c2e4bfc835912528ee2e32892cd8517da4f8495a8e9d1bde4ed489291cd03a24c0c0b78f371c7932ee8988f1528f62fb46c2929b291e343465d944f19464a849438e9d27fe4ad47f9929909ae037c71a8ea71a624382a27cf1528f62fb46c2929b289e348c0078ee7195632a47588e0917da36149508e9d1e0a4ec40b7924ea89f4ad474e92a0a86b50d474e944f25123c149d8816f1b0a2fb495a948f195632a44d091f91dea382475884d71c6a3dca944d2891a0a3fbc879823b0cea4d92a27d48f1a1a455454e8e54a86b343462e9201286a455295ad3e11e0a189c95a93b0a0d74af479b816f1cf14a96a478cbb27fe) (q (ReplayFast.packedGroup 6 0x3c3c79b816f1f814b1e78792c71c4d4ff61b08541213144361b085410ca642629cbcb9301ae525e4119122a31b46348ca8dd524ad4e369c68e2a9a2b3bdc68a8688a6d3167c70d8f04a7c3167c9558ef2a437308c90d4b8b9e52408277ed29b1df934165b28eb720e5351621391829b1336240df8ec6a8030a5c0c591fca933266ca4c9092a03f328c8635467899e519a795c631073642629a0cc73268141460d68c730e3641427ecc361213139f68a88ce126754a6e94d8e7d1fb23cac80f8e9d28023f647958f051a8a407c74e8d0517164f849b48743253639f480f8e9d1fb23caca4b5369a6d24e5c76c910d1fb23cac94d93fd26ce2fbc78a92351af64a6c9b493971db244347ec8f2b27fa4d9c5f78f1526064e3c8258e0917164a749f04d05a5263c8468291989e2b407c74e81d11e29412e80f8e9d1e2a3f649b493971db24434795929b27fa4d9c5f787b324a1407e9b493971db244345c58fd91e564f8494d8e7d203e3a44825943724a6524468292bd271e3fbc47c8dc921e64a74771823b1c122d9471c867520863524500909919223fda78ad369272e3b648868fd91e564a6c9fe936717de3c1478a8e7d18b631446a693b121d64b6c9af8e791fb23cac94d8e7d1fd22e2c9f08d0d1af636046c58d851fbe47f49c7891d0d3227b46d392291ebe425a9cbcfd91e564a6c9fe936717de3c5461281b500724e5c4c08e87177e306c9285397977e3f6479580391a8a4a6c9fe936717de2e2c9f08f051cfa407c748859f25564ec47c38d051d3a3fbc929949121e64e3c6e68743047619d49cb8d811cce1a6495a4bbf9e2a4a6c7ec8f2b27fa4d9c0da8c2500722fbc5e78f05177e343462e816f02d63ffc9d8809700c63a7474392ff17f240142978f489a8b4da47ec8f2b25364ff49b38bef1e2a08d46a2816f14063ffc9558097221a3b6461281b517b63c64a0d510d9fb23cac94d93fd26ce3c140b793b11d3a39f4a489253271e37245c593e1286e4af447c8fff00c62efc78a901b1e5e4434a4a93ef25c535167ec8f2b046a363494d93fd26ce2fbc91b5369a6d235149b48e091fb23cac7108d051fde43cc11d867525363edc74e9253271e50dc95e949117164f8447c8dc927fa4d9c73e8f0902de2fbc78a901f1d2250149af92db239a4ef4733891d0d324eec9144d45846a3aa29b4cfd91e5638846828fef21e608ec33a929b1f6e3a74929938f27fa4d9c73e94911e1205bc5f78b8b27c2407c74892371b1a36049b48e669fb32e2c94d8e7d203e3a447ec8f371d9605bc6a293b527fa4f849dc93e726ce3fbc74e8bef21e6494ca48823b271e19d491b8d8d1b02399c9b4c6991b923aa43a192b599762d949144cbb9b8a32ea886c55f2132424c2a084ff22194ed69da8d459d963cdc5c58f152536351422f8eb51c124ad49b492b51c123b2c79b8b8b1e2a4a6ca4790f3047619d47908e9d2922473496d8d4f291e43cc11d8d0d18ba4a6c79286751e423a749298f8929223724a1b8e0926c623e494e4d4fa7724d7c6a78235280a3aa29b4ceab27c23bc411d86751e423a74a1b9491239a08d49b192db1d520d849b4548f9fb23fbc68292b51c123b2c79b8f152536351422f948f1c963f647f78d051c123b2c94d8f8b1fb23fbc6828e091e6e05bc765929b1cfa37246f38dc91c1223e494e4de7a6c650dc74e82351d521d0c80d8b651a923adc8398dbf204a425c48e8fde9f173cb411a80391d5233f46e687431f16379c9b14e4b9e423a74a1b91cd046a4d8c75492db11f24da2a47ce091d964a6ca478c5b1c96314411a8ea928f639f46558ca90a9a42049b088ff0ca61e6c3ea90991f3a18c42a09195209237546e39072a8f74d8c60f947aa6d3501470c4c1f812a289460f4f8ba91e316c7258c510afe0a5c60f52b59c123cdc0b78ecb177e2e2c78a929b1a8a117c75a901f1d22523c5f292b5277a3e2c5f28f3702de4ef47048ecb1716351422f8eb518ba32ac65490ed26d2480411a86751d3a3aa411d8fdf1d56371c9ec81d122ae4c0c3a18f2d210250bc26b4f8ba6ce0ea409581b519fa3e2c7048d0d18ba39f4792901f1d2232ac65490071d963f646a2845f1fde3c9c682823526c63aa42a693b7028e3b3c3299098a00f43cc11d86751e42399c74e925329223e246e2901b00123b3c84088ef1d613e2e75593e1047608d49b186751d523c847338dc71d3a52441b08de6a53b32ac654929d20352efe78a929b291e316c7258c51172a2efc60fceff1a2d4ad679b816f277a38247658b8b253639f46a2845f1d6a316c7258c51256a3a747908fdf046a19d4754823b1b8e3aac60f8f370ffe3e2a60fcd1727b207448ab9303123a1d0c99b93bb1dc54ad679b87ff2536317490090ed1f164d9a9ddcb651a923adc9dd909697173c5494d8d0d18ba2e2c9fe9367256a3a7497f8c1f1e6e189c8034c1fa91e4a6c62e8d0d256a3a7497f8bbd17164ff49b38bef1e2a0adc5ca8627183e3c545c5929b27fa4d9c73e8c5d1a1a4ad474e92ff0c4e401c2cf9437257a412c6828fef21e608ec33a9253271e52445f782b7172a51c47ff80631f1551c678286271b92407c7489471277a3e1c7338e691a560d848354c1fa39a175488c916523420e8c60f9250a00f2fbc15b8b950ffe05bc80390aca56b2e2c94d93fd26ce2fbc78a82b7172a) (ReplayFast.packedGroup 6 0x4cbc9838c371db216bc6eb8cd7274634b46f891151c021f9ca0f8e189f2748ec5de8ba71ffe241499c8d85179e05bc955816b1b2249ac8b68c3d24893ff694d816f1e125104955903708be3ad475d86751e423a7493b4bdd86c24e02a1dd27716f94f8677e93e102de3c242cf8d791e0a3c34765943b23da2f7476c8ffd1f26504ca39836119ae16bc9c087d523ae39bc500926ca8e7300c7474f9382de3c149f08d790b3e386c9558b7916ee36145f68bcf1ffe24148f3816b1b2248cc99c89bb24d6447c6ad916d187a4912936d0df19ea42625eec16f27c235e42cf8f051c362de45bb8d8517da2f3c7ff8097120a4aac0b58d911bde3b94611923317ba40144e6926ca8772de45bb8d8517da05bc95591e726e60c5c14b911e9ffb300c77e929b02de3c24782944125564f8481b845f1d6a3aec33a8d790b3e386c7658ffd16f22ddc6c28bed179e3ffc48291e702d63644747943b1dfa05bc9f08d790b3e3c247828e1b1e1a3b2c7478cd725563ff45bc8b7717da3ffc48291e702d630eca0985af1f2651cc88f8d5b172e459aa1dd23b24664ce44dd926b223e4ccc6ad8a9d1d2245b4a0c8e671b2a3c047c38eab1b8e15349bc4f93a53605bc78492ab206e117c75a94410f1e3e4ca0c8f011d561534a1d8d32a5533b2c9a94d7999c63c3478253e19856300c77e8bed1b0a3ffc482904f024a3e4c0b78f0914064aac763932f1db24f8422f8d791ffa36242cf93691d963c1474791ed1f0e16bc954836127021f547378b74a5534a6c0b78f0928823ad40b594191e0243cc755854d2552266c27f8e191dba47c27c9cb7916ee3ffc482816f2556479c7c98a9d223d2dd666c8d329ffb2de45bb8d85179e3ffc482816f2556479c0b58d911ffa3ffc4828d8517da26ec9198b7502de280c61792ab265e51cc5e28317207e018c9a7890f22e216e43138b8520be2f4c5cc821913e611ba82fd1ad08b6189c7ff89051b0a2fb44dd923316ea2e94031934f28e60c5c5e28a0302de4aac99785b9207e30bc5c2905f16ee3ffc487816b22c64574501917b22e219bc60c8ee108de08645cc8edd1dd22f544138c3b248d417e82f8bc3179a479c029917f22ea45c40b590a522ca354485c8ec11886305c89b8219187230ec501816b214a2de45c78fff120a48c48d6845b23ce014c031915d22f64aac5c38d5b1aae2edc9a78bcd178a45f482e91ad08b605ac8ae8a0322f605e47dd82251751417685c905d044a2ea28beca03171e46b422d91e700a63ffc487917d22f63d3c1a291f5217205e4744846f1f753ff688f8d5b172e45945ba8ec71ffa491489b926b187a45b25c2d1ad08b6479c0298a0322e205ac82e8fbb1832238c10c90b917a642925bacb8716f22ddc5ba8d8517da2f3c0b78a03185e4aac9978d79235a116c8f3805322f63ffc0b58d910baa2e141f48f4f241a498c2dc8627277e10945e48ba509162a746bf8fff121e280c8c0917d02de4aac8d691e702d611bc29b89f3226a310c0e99137248630e474488d7200935fe6bf917722e630740bc923d1a0d35fe83090b903a644d41a28c45225e30e489b4bc99b0a2de45bb8bc91afe4ea25e4cffd277e2984812842502de280c0b58fff23ce46b4955917322f645f4852890500c6243c029845b176e4d3c81f8bc9178a2f0c83b8d071ad2310ca5a8f41265e3d3c0108627182e30740e98e89217211bc830520da14a4aac6c8916522da1f2461b937724192ea67708ee9104d47d68d6845b1ffe243c82e905f0a6e11ba617d2ab00424dde0df8f409f5b3eb48044c2d985a30bc9bb521f97de0d2c6c692369e1719fc7854f0399b234ca949cea9252640daa0fc86b1aba3cca85bcefd19723a3c7468e211d954b0e26c915119b2436a5ebd0251ccd49165f38def2489400e6b98e7897bb2f745eb9002987f2e4461f527f903e49faa5fcc2d297d4fce15893f2a3bb250c4b791dc9fbb2fac7068fdc9f97372c5178fca9b7b207c6de4bf397e62e54961533d97224cf29cccb93273149be5f3926e97372e6c6aa90b6a05740aca0f4ba197423c0a933cc7924cd41ee63c907a98e331c490f4df798e237da5d1cbff174535465ff8d5099fb33f43444ecb9d961a22819d1f52065414e1c49052a7f32f949fc54998abe52629bcc5af26f13d2e1d58f4a9a1336ac68453819bae4e028edcd5723b532366e28c8ca6af14749ab548d97d6523296fcbeb25bd3eb65f48fac9da737d476953999aba4e62953cba9254d32be3b18cae9ffb35fc7fe539b9aba4e6a9a8cbe526a144f61c4913ca7df2e549f74e6197d63982a2dcdc528b54f462dc93d0a5df362c73c52cf9b8e4b3a99ccbe7267153265c894c8a6072fb498151fba3f64bba973d03125cd39c694d87431ce2335c17490dd0c6e27a48a78eb725f939c694d8dcd0e8639c488a93791ef94bf630d8f9ca22b093c0f490df19e23e72738cae10c36437c7388f9ca5f751047878be526ce3aa479b8af502de3f5433a8de1204a35ec6e38dcb1b9a389c91a8e671f1202d4748933324614d9e7878f3702de3f026f0cc97192a1a2c38d8c8f1bc23c3c79b816f1faa19d4a2093671c22409497d8e91222a399a97dcefd17ca3c3c79b87ff1c4a4a347ea8c59189e43bc81d90ed1a2e2e4c857870125f6208c8aa92cd25fa0d8496390991c9e3e229b3d4411d52))) (q (ReplayFast.packedGroup 6 0x362476c84591842441a7b8cefd1e123b2c782859f1d1e19147b88c8f08be3ad47848f051b121e9ca448ed89ee33e1c52791b2a20f16a46944d0b8136293c6cb90a6a367026c8d94f179b162f9491b4c9f9b16327c91b4e3f9ffe025c6944c79a536323c22f8eb51ce247c499c8f0928823aec33a8f2125d631cc6708ca71d3a36ac6ed8c79194e31f47318e3e98f34e3461e8c791e2e342c637910705623dc2a44ceab0b36522263ccdab194e3ad48f88c7518f24424a0685a31f7130f66d58c3ca5d74a6c68b911f191e117c75a8e7123e23c24a208ebb0cea3c8474e8bad240243b494a92ab25d651a45dc9277278e501c8155107a81a441c904907b0102485c8844bc5991e117c75a8e7123e23c149368f511e124aa4647845f1d6a39c4a3991f0985f336c7b2526d9c123c24782859f00723b6466d8f651b9608d47c35473991e117c75a8f090072189c76c8fbf1d55504e92280089cb7337c6eb8e5aa48b336c7378d329ecb0ba499f8f6521b530f63e28e6318ea31e48a64feba2e6360c9558031098e41fc6b58d9520523d0299ccee325363c24a20923b1b92323c22f8eb500122d941f391c31a924ce46358ecd232231d463b8e29212e23bc7f5526b84f637425ded1c10fb54ce677e8e71191e117c75a933918ea2d946a48dc918ee38a484b88ef0012470c78491f11d963fac5de80091f4e329ca0683b9218d2ef67478f09180a4aa299cd29b00123c24a208ca7191e117c75a8e7123e2367c637940d255148ee94d934b0f8a34aa86fccdf1bbe480a68bd29b1e125104647845f1d6a3aec33a8f211d3a48049769155265d447e9f08e76a5d74a6c7849441191e117c75a8ebb0cea3c8474e920121da4024975911f18fe345c685537b862e4dea7ddcf050b3e38246c48f8727470d5c6804e71a5363c24a208d1f1cba39ac9574e81963e2f628cdd29b18fe31f48cd547d9e0a167c6c48fc11f0d32467849441104639fa6bac5751ae93f2646b91dd22594e0e6ad82972705323e78492ab206d521649d922a9c934a6c75a88f91c924ba47e88e9121e647ec7939485028e4262724c8f9071239247718c8f18d61f145b291491a9231dc68852e5a40245548a98d1d1f924b925d6cba7175a49da647d4852132323c648947d2189521632987f91f4e3c6a968cca325a13c6e94d934b0cfe367290ed29b1c12338c6e78dd50d5e154c3d392a91eaa387c62285a9129a30dc965921d1b96406c5e780090f8a2d9471c899b23a2280462a8c9318b2326484c9149229a323c8298da8a43b4a6c9548e2108be3ad4784898102de37546128dcf25d23a445f88fd11d763a1c8798f8913823c9c05591a31c4e371c746899b23f6051c82990990ca6157c50091d1243a324c64c8f1a9d1b3a346519093290a4b42746d4650ff2424a965d2cb1df930de94d87a72552388422f8eb51e1226047048c371d764da261bc7a72552338c7aa8e1f1e1226046128e091fba1e9c35785530d4630da710ce2118063a3261bcefd2536373c6018f5b179e33bc27f8fb300124744983cda5192e324c8e752eba0124e349758e24979f424c2af8f2f1f654da694d8c251f12344c5f88e87036a4024a1f8e25989e316468b8e24a22b3b6467e8e211ded447e63e8e9f9d3e4e3281fc7bf036631c48694b7da5363c047929284a5534aa477e4f93986a3d447824ccfa536336c27f925b1cde47446998ccf1f493ff677e8c25184e33f47475277a4ee346476b932f98fe31f49575325a4ee3f2499253539dfa32f467e9352a09f429470c4d899dfa3c2476585af18063a3a8f2d1e523fd43de94d816f1e124aac81b845f1d6a3aec33a8f211d3a4a54501943b176d4dce7e491faa8773c24a20943aa063358c6ab916ca7c305bc9f09295a5363c24955903708be3ad4a20929520614f8677e929b02de3c24a2092ab206e117c75a8ebb0cea3c8474e920118063b2c74793e1165236145f68f051ffe24142cf8a0326e647b487b8d791b12413c7638f87265e3b647fe8a9d1f264e348aa934b0bb62f727c9cfc91f264bb27fed29b1dfa05bc7848a0325563ffc4828d851d964dcc8f690f71af23b1c9978ed90b3e3c146c48f87288240dc22f8eb51d7619d47908e9d2402300c7478ffd16fa2edc81f8f931a394dce94d816f1e124aac81b845f1d6a3aec33a8f211d3a36145f68f052882479c9b98317052e49dc5be911ea1ef3bf494d816f1e125104955903708be3ad475d86751e423a749008c031d963a3c6c28bed1e0a3ffc48291e7140643dc5be91151dfa4a6c9f090f71f924a1487992e716fa05bc7848f051ea2300c9b492ab206e117c75a8ebb0cea3c8474e8ecb1d1e51048d6845b14062f3c9979307186e3b646eb8cd70b5e3a049768e7117ba3aac3ea8627123239bc90593a31be23eec11290df10ee3c9a5e7d0f716fa05bc9b48d8517da2f3c9558fff120a05ac6c8923b26722ef4935916d187a491288ad11f207e26ec68e9233265e4c1c76c8f939b9a0d849bc4fc998fe31f47e44e819b0a2f3c7ff890502d6364454e8d551a5e49ac8b650f7a53605bc784936928824aac81b845f1d6a3aec33a8f211d3a4f845948d8517da3ffc4828e2b1e4a3c047fe8ba51dae31fc63e934b21ee3a0431b8f931dfa43cc0b78f091e0a3d4460193691d963a3c955903708be3ad40b591611406) (q (ReplayFast.packedGroup 6 0x40947338437185e3f047c34c2fa23e0ed4a068dc3191e117c75a91f11e123c149168b65208642ac0968f51255251cc6f153fb9e1251048ff8e2b223e2ca473f8b9727f63bf4647845f1d6a47c4879940d1a562d946a480091f4e0f9c88f8f6b1c0a06b42518f091d963c146178f0d188a49148f68c871fb64c4c0a38eab2012395c7938283287a0cdc47394d2a7f7323c22f8eb523e243cca068d2b16ca35247b58e050aea4fec88f8b291e12510473f8d5b172e47fc715940d1a562d946a48f6b1c0a06b4647845f227a061c7ab900927c638646488e0106ba418c83453fb9d564fec88f8b291e12510473f8b9723fe38aca068f6b1c0a0eec828881f2946250c80453fb9cae0d4c9fd8cff294638043008e1d212d33fea068d2b16ca352488f8c8f19fe414688f8b291e12510473f8b9723fe38aca068f6b1c0a323c22f90511aea40246d38be9192238641ae94a4a9473c24a2091ff1c56447c40f900917d2324468d94a320e1534ea698f7aa48b3c24782859f149e16a47c38ed91b124912617cefd281a3c247658f050b3e338c2a08e1b23da2cfc20b8f871db236246174ec5a4ce45329cac7a7255143e6784895325512f162cd8e80a6834d046d95431a23e2ca45c88be50fea2c94a2b91a122ca35b4a18540da536447c5948f092882323c22f8eb51d7650345e28fd125d23e24a1f90f323e23a4473f8bf9172e356c87c8e27272a402476293171e1251047488e7f1bfa2fa488f8b291ab62e5c647845f204e4d440b59165214a37c470c8ddf27d54c5e75593a325513b1687c8f091c4e4e5480494411d2239fc9539418a747447c0c38be91652358c782859f180a337c37485b927464944501816b174245648b292491d8a3e1c6cc8d8d22d94e5688f8437076a323c22f8eb523e243cc784944118e64c7ca0c93951e1251047488e7f1dfa447c5948437172e3c24647845f1d962f946c586270b723fb4a4f816b23da429470c85f91d324c5a9caceab0cfe3cec3e68b6b230e4e5472092a91bee337c37489e4a63f371498f50f99dfa447c5948f0928823a4473f8d5b172e323c22f8eb523e243cc7658f050b3e43e4755927117ca189c81391a32986280c0b591e7235a37c43e483e922ea45fc502845b1d1e354470c8ddf1b4e4fac8048c7324fe4d5c6e68e0104aa06647c391ed1cae131c7f5817921ce1cc483052719e125104a0c92a91e1251047488e7f24e2437c6648cdf1e1251047488e7f1dfa31cc88f8b291ab62e5c2518c8f08be3c2476594c307d23864a4f91ed1fb617e463450dfa23e2ca478494411d2239fc6ad8b970946323c22f92a7298640246f883e91c32437c71a8fdaa4e34a9c80453eb9dfa369c88f8b29172e2de4647845f1e123b2c94a92ab287a4fac793927123da051c12a85f91da2427a6fecf09255131a65b58e410fb5527e88f8b29012a527a87ccf0928823a4473f90f9283231a46fe902514063ffc8f38097140a3d026fec6e919be30146fa911f1652356c5cb8f05204a4a9c0b594c320124564924867f18e63cec6fe87cd16d6003c8c38e3b1c82484472d8ee7236e27947a88eb11bee0f4415a8fc502763ac4867818713be23b48714c699e124aa279dc67f1e7543e678490f91c12468c5018fff23ce025c5028f41255143e688f81871e1243e463492a92746468c50191e7140a1ba466f911f030e3c24782859f1d623b141b380df1f0e48447538feb1ea2386c9358c78a1f33c24954911f0aea061c2518c8f08be43e401886e919be447c2ba81870946323c22f8f050b3e396c9038f871afa36dc6df8ddf1b06131c70c8e29223e061c647845f231e4e546f988dd1e4e395c4f985a51a16447c0c3846d2746460a685d3a320c938a651c8e28a1f343e46f9813b11ba3c9c72b89f303a600c488f8187204a4e8c99d4f419c123c2478292ab0b3e1e9c4a98f871db23fac90d86a91e814cee8d69134a6bb2a2c90351e5a3ca454a908cce10dd24842935ccdb05d2415a5deccdd240d4d0694d8c8f08be3ad47488e530c4e3aac780531f876a0eac2ba8c73103e4c7c9a04f6998e64d5a7b8c3ab1e2636b46464db3a7c236ca98fd27f0f9a36b498f4db39b0a48da643c575190d4e8e77e8f0900723b6466d8ecb1e0a167c60182351d1e3e1c3748ec4978b4f8473b540da536447c6268c4b1e12323c22f8eb5288239948fd90fd23e23a4473792e917ce50345e280391db2336c699540d97ce38245e2d3e11b0a48da88fd29b191e117c75a8f092882447c5e292e9287e3a44975d32f23f54ce620b8c2317d6025c58f8d28978b3c247828bc51ea2165499c8ca7191e117c75a8e7123e24bac639922b00123e9c86383b9281a4aa263cc7a31db12f1677e8bc52672345c647845f1d6a39c48f88f091d9635e46708be51b164bac6398f171ffe479c04b8a0518f23bf478493391a2e2f1478b91e7140a35e47658f050b3e372c7c393a31b6e36cc647845f1d6a39c48f8933925d631cc6708ca709fe496c7d391cf0772431a9d1d1ed0136293c9d14c7998f23dc48f684ff1ed2406c00487c5238e2ef49348cc9146649aa63ccefd1e12323c22f8eb52672345c5e28f171ffe025c5018be51ce247c46708d791d963c14955859f18f23a3c80d87c528263b6422c8c211a524d7435491ed26763e1a7b8cf091e0a167c7b88d0b1f0e) (ReplayFast.packedGroup 6 0x3eac5949441191e117c75a8ebb0cea3c8474e92011e0a454c68e91ff172e356c74894d302d645946f88dd125363bf47848ecb223e2ca4a208c8f08be3ad475d86751e423a7490091c71a3a2e5c6ad91f322a647fc74894d302d6459487990a51dfa4a6c88f8f092882323c22f8eb51d7619d47908e9d2402471c5948d1d172e356c8f9915323fe3a44a69816b22ca37c4a068ecb193a47b40d6922b1c72280400491c923823eac2fc930b21ad429670c81fd1d1e42947558df123ce28147ff8097140650340d6922b00123b3c21b8c6118ce399c7a08eb09ba3464ca31c541028e3d446fb9462a38f3bf4a068f091d9632748f681ad24562d946a480092392471c8e08f2f0f8a3eac88f8f051ed6321c6e851f39dfa4a6c7d59191281a3c247658c9d23da447c5948f0528823c047358e5320123a448f981ad271a40ec91593c700121f1479794192382471c8e48dd11ed547ce94d8f09288239926e8c541028e3d446fb84ff19c23c1ca4c9269199a37427d5d29b1e12323c22f8eb5288247c47328efd2536447c59491911e125104647845f1d6a47c4735900917223c047298e911f563b2c64e91ed17ca50349c6903b23e64f1c8139419287a3de47b55453835a48aa766cf0900723b647048f0521ba3c0c1748f50a71b3bf494d8f091e02394c74891912882447c5948e6b201250347658c9d23da06b481d922b278e2d94a0c8d49190d464694d940d1e12447c647845f1d6a51048c891f1271a189c8f9867f1b3a080471c946b1cc94e3677e929b1e12323c22f8eb5232247c47808e531d223eac7658c9d23da503488f88c516523c14a208e65207606b45cb922b00121f141f38f2f1f4e4e3465190c51e223c6c630941923e6464c78b854102d63d4485294991c314e3694d8c8f2322447c784940d2882117c75a91f11cca06b491580091f4e423a8c8d40d223e23146268c4b18e6431c3e682011c7248ac0d69190993b4a6c7848c8f08be3ad4a208c9d271a3b3488f908f271a447c6268c4b23221f329c6d29b191e117c75a940d193a4e34780945323e14e369c68bb9223e2ca478494412556394ca0c8e911aae39fc5fc8b97293e02548ed912b06ba035c89c91591c4e10dca068f09223e2ca4a20938d28322ee47298e911cfe2fe45cb949f012a476c6ab912b06ba4aac06b913922b2389c9e08b651d6e410c79783b51b86167c7828e1b1c06362c0d68be51ac6411c6d78d672352370c7848f050b3e380404d8f8724ba41cc66292a8a35341bc52891a1200646a28accd8b1aae2f946b1902529860cbc0b591e7235a45643559249219a41bc6078c0d047e12ec818912f0df20d1489f538da81a447c64e88c51a5600247d38f10993b4a6ca06911f16523c24a208c8f08be3ad475d86751e423a7490090ed1e0a167c64e8dc9271a06b42ba8d2b0f8a2d9479790431a92515c6b88d8d1b023e1c648929b281a167c78294571b1a3e1c6c08d711ae632749c68d2b0f8a447c2ba81ad1b922ca4647845f1d6a3aec33a90f323e24fec748913d1cce37ec7a88e0102ae1d0c67094651c323aac7018c2f07d23d5c7994c919e02311c7298e2717223a441da90471cfe32449f98daf1b5a04b484b8f51255205b466e92031ca25192a2bd29b1dfa3274a06938d1a56323c22f8eb51e12510488f8b2928ae39ac8f8926d22ce00246bc92451c5647fc7488ce11d7619d47908e9d25fe356c5cb8b651a92410c797857517ca3b2ca168a0302d63ffc8f39165012e28146f88bc5191e117c75a91f11e0a167ca0990f91b123eec75587071f0d2f1676c8459178a34a47558c21030e3a3c7b08f7124063d04733542d97ca39e28b3cf091c1200e4a098ed8a8af4a6c9c68bb917ca447c594900928ae459c81d90f71d22534ca16526da536167c7848f051c363d4464e940d271a34ac0048e6f17ca323c22f8eb5288239ac8f8926d246e3ffc99c8f971db13d5e8d08a82a71b4a6c7848c8f08be3ad475d86751e423a74a20938d193a2f9488f8b2916f24a54955900917223d5c8fd8e911f5a3bf4647845f1d6a47c488f8b2917222f947848ecb204e446c7558d6d1ae236049d14fad9f5a4c5494d940d1b92447c6268c4b191e117c75a8ebb0cea3604734922d22921f1298ad16722d643dc98a92350752403289ed29b281a447c647845f1d6a3aec33a8f050b3e36346c08f871cce0ed43b2812d27e5459e5c88be51ac62fe46ad8823215e346c98a88d722ca44f48b353a3a74650c47474f57a5363c24a208e64993b4a6c5f2940d1bde447c5948c8f08be3ad478494412556327494d8be5223e2ca46b18f092882323c22f8eb51d7619d47908e9d24023d5c94d8bb9223e2ca45bc8f09191e117c75a8ebb0cea3c8474e9441252a4aac890929b223e2ca46ab940d035a2ee47849441191e117c75a8ebb0cea3c8474e920121da3c142cf8b97278e025462391db23e244ac70180d71c3633849d08efd191e117c75a91f1223e2ca46ab8be51e123b2c04d8c9f28e6339a9d0cf871b9651949d05121a5fe44848048a2523b53d5ea0c8d1d22a645547808bf9172e356c8ff90091d22208ca69816b1ffe459c8b28063215e346c46b913c993b51a48f88f011cd6327472990091b163a445c894571f5a3d8a89ed1dd2009534e94d940d035a447c647845f1d6a3aec33a8f050b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x3cbc99f8c9d1fa24da47858eaaa33b2ca48ce8d04a82f3ba48c8519d9b963272682cc8f08be3ad4784944116522df464e8eab175a15346824c3b987645748ad9191184a4a548ce882713823b82987c54d0fce4c3a7cdcbeb23222c7c7cd80971ffe16e4872504fa556413c2d4841722dd413e8c886a317d63094955904f0e7e45bc22c941721b1439657f8beb24a1413e95591910d463094827916f17d61164a0b90d8a09f2fac8c88c2522d235cc95586a3163e505c01c8fed8b723fb28cdcea321e6323c22f8eb51e1251048cd8575190e425c7558da7209d50ee8af9161191e117c78291910b3e37646ea8e191c3652fe0058d5f297d2e9e647845f1d6a3aec33a8f211d3a2e9ca1d4ba3a2be458479985a5174643926becc8f08be3c148c8859f1afa37646ea8e191c36133c8b44d7786c23c248398dd725514f865f393e11b0a39e2a56c7cd001e3d646a48f70975b372c99f536f8f464dba9b9cf0926e62eb41ab94ad16514dce9b98ed8975b10cc3228357252a3c24a208c8f08be3ad475d86751e423a745d6920121da35dc8158d4514063f026bbcf9319b210cc8c88b990baa4f746bb54999e5e5262851cbeb21454f7673890f3191e117c28793dd249d52b67848ecb295a1c1c8f68f9318063a3c66e801d0a1e124470091910baa2e642198c8f08be3ad475d8d8d17ca36cc9e885b92066280c0b58f891bea45cc8b292e51ad240a471353739f2610cc8c88c2517d636349b9524f9e123b2c38391ed0a1e323c22f8e7121e638644cd84331d6a3aeca20925d233647ec7488e5317ca36346d990331f1152b68c885d5173210cc6bb4d45923235126bbcbe51b1a48dc0b591e722ca28146bb8c42993b323c22f8eb51e125104974943f1939310e8538c4320c94dce9b98f09223e3b64a56924f1e1235e48c88c8f08be3b2ca208d971d1e0d5c6ed8d0120ca293c6bb8d9923da358470c90f316fa2e642ea9164a49f05ac9274d619e1235e43228cd92882266c92e8d61268a074448c933b26a135868c88b990baa4592a56ca0523ce4f429b9cf09223e3b64765870723da007428784911c0233646bc90331bea4b948c88c8f08be3ad475d8f0928824d048ff8e2b26e636cc7c48e2723462984a5a832f15a6280c6b491731a1d4b9664792e521e636cc7e852e59b8a117c70c8e571dca369c01e81a7212d4d06647845f1d6a3aec33a8e9125d2399c9f091a29beb37d47848c8f08be3ad475d944122a650648ff93411f1140ce784911f1db23b2c38391ed003a143c2488e0119b235e481991e525ca1da48f391a2a06746447848c8f08be510480d87c516ca35247728e19206643cc7808b7d1ce250645cc85d51606425c91b8d6129593b966ee899b24d14b968c88f09191e117c75a8ebb0cea3c8474e94411b9247949728ad3296a29846b49028a3cb323c22f8eb51d7619d478494411b92370c8f24d979b2e078c6b24fab9b2e0ff46b25055a3223c24a20905515ae39fa5dbd2952556042404a8bb69eb719fc80453959e124e5294dc1571fc1399694d8e64a87f4a6ca1f52e9a5364ba2735d29b1cd54d2e94d934aa68b4a6c9a24efd9eb63bf2742d29b1d0947b68f68efca59b4b3477e4ebba5363aea8a7d29b229d474694d91d099874a6c6614e8f9d1e3bf26cfd29b1b3d40f694d903c9e034a6c7804fd1a5363f427f8d191191e117c3a181571a41427e77e91911e123b2c6f883fd213e3fc4747511f9dfa4a6c2cf8f091e0a35e488f8f8708b246446129441191e117c75a8ebb0cea3c8474e920121da3b2c7d58ee508b2464461292ab0d46505c91b4ee5a3da3b9404b8fff246d3b967438d29036a27044218ee51c92312c6268ecd1f6600243e28b651f4e45246a4931b188e321c7554e49a5363c247828ee506c24644647845f1d6a3aeca208e711d564874724946926d13eae77e929b1e123b2c8c88c251af211647d58e870d4647b47828d291dca210c2cf911f1f0e323c22f8eb52882471c77e8f091d9646446128d7908b23eac74386a323da34a47828843036a167c88f8f87191e117c5948b99246e05ac76e8bf11aae4594968854d0fce3482968cefd25363c247658b2923220ff47478cdd1be23c147728dd5191e117c75a8ebb25a23bf47848ecb23220ff47478cdd1be23754647845f179e3ecc4cd80091a42487490552d19fa24da4755867f243a39d25f8d29b23223c24a208c8f08be3ad475d86751e423a74900941922aa3c0480490f31d5638642a6899b2126194c3fc8fa71e364a6c6128e6521e62fc470c8e871bba270493492d11e4d471e7388eab0a9a4874a3492e9287e3272766d29b2322323c22f8eb51d763c24a208fd126d239247554c9d9d224cbc8fd54699baa372c83980051e5e406a7d5c0971ffe48da88fc459232230943548d29012e3ffc91b540d99c249a28c8d29b232250347848def223e31346258c8f08be51049558fab28d23bf4a068f091d9632748f6911f1652128c0d6922b00120f9c71c8e6f14023b348e38d571b163c5c8f386ab23e63bf488f8b29238e50347848ecb193a47b40d6922b001239bc7668f1702d6355c5dc90f7172e45946f891c923823eaca318f04a3e7464c84c8de51c0242a2a34d4691dc645243e251c7a5363bf48e3940d1e123b2c64e91ed035a48ac00491c923820f9c88f84a323e6) (q (ReplayFast.packedGroup 6 0x497c8ae915b26e633649f08c8f08be3ad494a8b7523223c2492f8ecb25be3eac7478d7906ae4dcc7d28f171aae376c8c88b991e12505c76c8cd922ca37c48df8f0296eb2dd478494171db2376c66c8d792882323c22f8eb51b6a35ec7ff8dc923ca280ca0c803122e63c0481490f31d5635a487c8c4496eb406c5ba87c51a5a3b9493490f91a42380c27f8eab104e123c770812b1c5946fe90489e89e2f370c8c88f09282e3b646ed8cd91af2323c22f8eb5288243e47788eab1e023c5c7298e2714063a44530832f22e6341c76e8de50b9e2d8c70c8f631cae266c25181ad0c6242c492e4fa5a3223c24a0b8ed91af24dcc66c8c8f08be2dd469690f91de23b7470c8ee51f4a1f148df4d2d9e12505c76c8cd91a652dd61ac8f2f2035497e96f8f091af24dcca0b8ed919b24f84647845f1d6a3aec7659441232232749748f891fa22ca474890f31d562e6487c8cbb1f563a3c32283571bba376c89ad1ed1f8216e48d691351be6497c78494171db243e40c388f9210a037c7538b74a4bf50646ab8edd22ca38646f8899b24bd377659491611e1235e4647845f288246445d78e191bba478ca0c818713da2a2c69683a501be422c6339308a3c7293c5d39191252a4aac8f14cbb9e1235e49b98c8f08be3ad49f08fd11d5643cc9748e9128823aec7c48c9d282e3b645d38ecb23224a549558db51b6e32ec6bd8db71b6a3c24a0b8ed91af24dcc647845f1d6a4f847e88eab21f2464464e8b29173243cc75d8f8919b23b2c6e28e2715a629848d18a0323ce45cc50290291ad635a4621907f1c02293c8f68edd22ca38644cd909e9977506465d91ed149e478e8d9809b08da478c5db88bf173641548b5892b261932ee5948d5721f23364622d1911732323c22f8edd22ca38644cd8453213d4b7e0b58fc09fff468c8f251b3949e46ca78bcf091e024f847e894411b923c5ca0c54179e0a46442cf8c25282e2a7c7ff8d7925be3c247ff8d7908b2505c54f816b17d6464461293e1191e117c75a8ecb188a00e47ee8d290d46210c8f68cbb1d563c5c8d18f0c997746447ff8d79184a505c54f80391fba06d4622816b27c23c5c71652df9f0e1d8c8514fffa82e2a7c5f591911e123b2c782859f1c363ffc3d1876325bd3ffe7c38fff1e123c147a8941702d62fac9f094411976323c22f90f3282e2a7c5f59191184a413c647845f1d6a45bc75593950a9a3c24a0b816b17d600e4a1d8f051ea2277c2a691d714024262a1dd2a91bae41cc6bd8feca09f3c9c4e087ed00723a1a65dcf011fa2372c80d8b6500723c5c8d194191c4e0d8451f8cbb1cc93ffe8f686a3163e3ef28b7d191282e2a7c5f58c2510862bfc58f8e869c5b3c24a208f011ce23f4473594192012406c716931aa5bf505c54f8beb2322309458f8d28a82f00e4a0b8beb2322309495592df22de116469480971ffe378a96fd41717d6464461292df1ae62c7c69480971ffe3fb296fcf091e0a30cc7a8859f25be3e1c765904f23da50eca0b9191184a323c22f944122d2380c2678e811aca0ff40f18b7d261e43cc5d68d7d20093a0674080971ffe43942cf8f091e0a4b7c7c38ecb1d1e375c8c88c25282e45a42678e0318663d44a1d8dcb209e47b4647845f261e401499f50e58b724392802cdcb16ca38e475b8a01204233cc84d4e81a82e2fac8c88c25163e34a296fd4172322309474092dea23f376c61e4e81812e3ffc7e0543ba82e413c5f59191184a4f84782859f193a2ca46b18b9928763e1c3b18e811b1a447c70d8d931b2a40148b484cf1f26025c7ff91e123c63c5c83f90a70e4642d27c9cbeb184a0d146944e818b3e3c14a1d8f870ec6505c8c888431d02025c7ff8de2a8774f847e890f3193a2ca4647845f1d6a3aec7c49417232250ec7c98f0927c2323c22f8eb525d23a4464e8b291fa23aec7c494171d96413c8f694410faa0014767919b007246444218e81012e3ffc6f1519b9d5615349ca919b23222ca45cc8d5722ca37c47e2519ba83237348c88b9923353e4e7c98f091d96413c8f6941717d6464461294410a9a4e548398dcd283200e478b8b1f1c7d3e4e755884315fe3a0404b8fff1bc5466e8cd91fa988b2fac6bd8039223d505e01c9417188a2fac8c88c251f26210c74380971ffe43627c9d4171f262fac88f859f1e123c143548f871d96413c8f693e11af6323c22f8eb51e1251046c08d8b1e1a3aac7808b7d1ce23f4471394190eca0d847cd83a51c724f027cdd191173235c46bd8c8f08be425c6d38d2122c93c366ea8c8f08be3ad475d8f092882464490e854d20e600147518f0d193a3e2471394190eca061c6884f0d800a3cbc80d54178072505c9f08f091d96413c8f68f051e1a4aac8b78f9b18063a3c2dc859f0f463e1c6eb8b1f2322323c22f8eb5288246749ca8eab1de22df47e88b991b962eb461d800916ca002c69091c920b23adc9878e6118e240847e58a031c1e33c46798e57230637cc1c090d51e4d46762cf8f091e0a4aac8b787a31f0e3b2c6018e8f1bae3e6c786904f23da4f848ce8f091e0a3c34765904f23da4f84955916f1f36300c7478b1f0b3e1e8c7c39191191e117c75a8ebb173230ec6f8800b261e39847ff80971fc2372c64e8fd126d23aac33f88c51f8a3c746518fce9fc3375c647845f1d6a3aec8c88fe120e6328c3ea80051f4e) (ReplayFast.packedGroup 6 0x372c5b28eb7001239bc78494171db236247828f511ce241d46eb92a89ce33c24a0b8ed91af2362467892a919ae436a7c3cf09282e3b646bc8d891f0d2df678494171db235e46c493e11fa2372c6c58b7d1c0239c45b28eb71f0d39c66bc8dcb20352df67848f011ca63a44a0b8ed927c23f44a208b7d1aae39ac7388d791b122f94a5c8f9920de3d8c73f87011f664024004851d1f4e39bc80f8d329f0f41cc6eb92a89af335e40b5859f1e0a3f047c34d79a322167c7848f051f0e35e470d8cf71652457c69094171db23b2c5cc8c2927c2323c22f9441046a3eac7478cd7297e36dc8b294bf1b6e167c7848f051f0e46446bc8e1b185233dc59482351f563f048f38a05140645cc2dc8ecb1d1e363469094171db250a48f68d951ea2323c22f8eb52882364c6e18bb923423bc47558f011ca650647138e91098e419470082171cae091468394871ec5364ea5f8db70b3e3c247828f87232235e470d8c2919ee2ca411a8fab1f82280ca0b8ed91d963a3c66b8d8d1a4236546c993e1191e117c75a8ebb28823e247e894191eda40c47558ba121f237ac9ae81211af626da8b2ce1921e63c047e894192342355c778916521f237c49038f5c9a0f230c2e78d06a34352fc2cf8f051f0e464467b8b291f82280c8b991a10b7236345cc8ba7252a4aac8d685d523ca44642638d691ab6343c83c8bcb22d52ee666b90f926ba3d72a5fc59f1e123c147c391911af2386c6148cf7165208d47d58fc123ce281450194171db23b2c7478d631b262e646c6915f1a4250a48f68d951ea24f845d38c8f08be3ad4a209295255652fc5dc916b0d8a356c894916d174237aca5a84c720ca3804a1f85411eee38e45009098a87f50fc7e893411d563b4c7238f5aa97f33dc6268c4b27c2323c22f8eb5229247ec3e28e9120364ba28afd15f22c252fa690cf091d9646442cf8f051f0e35e470d8c2919ee2ca411a8fab1d1e36ac6c68b991ac636546c993e1191e117c75a8d21232233dc5948edd1e12167c7828f871af2386c61482351f563b2c7478cf7030e3c24a0b8ed921f2335c2cf8f051f0e35e47a893e1191e117c73a8cd71b923d9273acfd121e638645458ddf13da39d2690cd21232233dc5948f09282e3b642cf8f051f0e35e470d8c29046a3eac7a88d5b25823c247658e8f19ae37247b352c1a7c2323c22f8eb51d763e249604d21a2ca45b42ea8d211ace3aac6ef8da71fa2329c6e48dc120353b4e75a90f31d563b4c70c4dc19b822d92a14cc29285133de2cf8f091e0a3e1c95482351b1a3c24a0b8ed927c232746538e71191e117c75a8cd71f82479c5028cf721f2331c75591ad1a2e372461e8f8499ef3c24a0b8ed919ae4f8464e8e7121e6167c7828d791c3636547a88c8f08be3ad475d867528820ba47b290db1b6e37246e186371a2e33dc9038e911cce131c8328321092238645458eaaa35b3f048d6845b046a2e9c7849441191e117c75a8ebb0cea3c8474e920121da464494a8f6d092240ac48c94829af308d47848d7926e6505c76c8cd927c2323c22f8eb51d763b2ca2091911f7e2f7c6138e8f0c8a0d5c6ed92df193a4ba47c48fd116523a448798eab21f251f465d8ddd226951f60b58fc0a5bf3c247658d792322505c76c9373191e117c75a92df21f23aaca208b7d28fa05ac7388b751b92456c8f68ef119b23b8c3e28ee51dba38625bacf091d9646447df8c271d1e505c76c8d7926e6323c22f8eb525be43e47558f0128822df4a3e816b1ce20d5c5ba941923da3c5c7d252df9e12505c76c8cd925be34ca8dfc99b1ba54b7e78494171db23b2c8c88fbf184e3a3c6ed8d7926e63364647845f1d6a51041ac86371e5e481c6f892df237e3b9475591ed1cca3c04695941916ea1ff48d952df9e123b2c8c88fbf184e3a3c6ed94171db2336431b92691c060d647978c8f08be4b7c8798e1928a636647848c8f08be3ad475d86751e423a74a208ee325da3f046ac8ba302d54b7e1ac8f2f1e125104a298e649f7f3c246bc9373191e117c75a94411f7e2df48798eab25be38648df92a8a5bf4b7c7848ecb232236646b28f09282e3b646bc9373191e117c75a94411f7e2df4755925f25be376c6cc90f919b23c24a208c8f08be3ad475d86751e423a749008f0306b218dc7979269240e380c6f88ba31ab235747718d1c9acb3a3c5b38d649f7f3c24a0b8ed925be35e49b98cd9191e117c75a8ecb23223eac7478ddb1f7e3c24765919125be3eac747925f22c235e49b98c8f08be3ad48ae91ed175e3fac6e48b751e0243cc70c91bf1d553fae96f916123223c24765915d23da2ebc7d58e8f1bb6505c76c925f19b235e4647845f22b63fac6298a8b1c3243cc7808e5323c63364784944128323b8c0048e6f1a653fae7848d79149e0d5c92f92df26e6323c22f8eb528823bc47558e191e02394c7f58fc09f7f39c48798eab21f23efc8df8e1925e636646af8ba31c063c0c737925aa37f376c78494171db2336487c8a8b240e18dc6994b759e125104729941923c73a448f14c53a416481c004863718a5456e8b09191175e293c1ab8f09282e3b649b98c8f08be3ad4a2090f91de23aac70c8f011ca651f47f5ce911406479c8ff91e3140a454c7f58d011dc6369c7138e0116ca1d946a49096a2bb3c24765919125be3eac7478ddb1af20d5c5cc94171db2))) (q (ReplayFast.packedGroup 6 0x338c86082e91bc137be96687c521424d9ca208dcb1bde329c8e58f55198232f470f91511baa33649579353217a116461b4ec3a6ce372c80d87c518b231548a452cf9faa19d492c5229a6ce372c6538c991926330464a869924521f145b283e720864b3c8238ec322a218a48c6914d281a1bec90c4eeb9dd647ec77590ef21da389477493671b96406c71c8a010f8a329c850903b260e2e54966836127fa45446778bce9dd74d9c6e5901b0f8a2d94821939924df3f5433a9258a733316462a945b229138c69668c118d463094a208f0913023d54a468e1f19c6388c20b8fbd18222f6a8a1d3672882372c7848d3708be1f145b291431c62352473e9399259939f671c8a010f8a4d9c1b090990a8239f2850d367001242846e6901b24de2f947488eeb259a3f54733903b235e3e2496351afa8823c2457a947f052e46ba9ccd3991c3237640ab90969ccf42841648c5918aa516c87e526f9dd64b347ea867528823c2457a8d3708be3ad4974926f1cce3bac966944128fe2f9c16493671e122bd47aa8d851caa48cc70f8ded259d428677592cd059234dc22f8eb5251a428463d92e9280248e2850d28d1d2243bc8aa944128de3c2263dc00926ce372c80d50979b4e425c1c18c7b214215b484e53f7812a4fda775c00926ce3bac6e5901a9dd74d9c3ea879b0ca60b246608eeb2216338c6ea909b1b9a516c1b090211e563ca284dd367221637546718dcf1dd61f543cd8653059232646498cc1213651047aa910b19c6387c9b38dd51b9e3c2457a8fd50cea32646498f8917ce049472e8d8728ba3b1c9998f1f26a6336492d899b242e44246e392589cbb4d9c8858dd51b9e3f5433a928d1932324c8aa90ef1cba1f9c90b91091b8e496272ec7d526ce442c6ea8ce31faa3bac946915521de373c3cd86530cea32646498cc11cba266c90b91091b8e35e47048f9d1e5218c484c4e5d8ca6424a84dd09b1cba4d9a84dd109242e1f9c4cd9021213618c464593211e51442e775936728820b243588d3708be3ad4784928d1faa31646278e23221615048868d9b1c021f9c2a68933283e43cca338eab1c3242a4032922f22021a7438d8f2720463e245bf91fd28823c241398fd50cea356477f8a9d1f1d3bfe81d8eff1d2238946978e66a3fb47f48ab92f8a047510478487ff251a344c8118e251e324bfaa0fcf0120463f426cdceeb221615043299098a5f34be47124d2f8d0634ba811d4411ca63a447848af5266642a48115467a8823c2417e8d3708be3ad494690f31d56386453b94671b36507c6ac91fc9dd7316462a90fc9e3f51047aa821b129a4a3a91cd36728823c2457a8f551faa19d46978be728fe399c91c8ded024a4b3c70f50a9a6ce1e2c96750f19b8649925cacbe928823c243ff882317294d9ea2093671d515266a4c9452a26724642139132a6d71c049b55485a90a15048784f19972650f2957cb651d6e1f1464c8c93229a41cc3f38da89cbb371c9634e59a8823d546718e1f1e1226045f18cd926a61a8ca464e55a8823c2457a947f1b0a3b1a7fed4411e12260465e8ffd1fba4d4a97fd3371d3a4bfc72a8fd521de3e2472c4b95972a291468d4d1f9a3e397473592aea5d747fc71592eaa9271d94158949327814d2666f87cd16d608047538f9524d24652779cef71de64d2478c8e1e9bcb505c0b78be524694966748941702de49629ebd41702de2f946c692349e971a646e190ef2076356ca0b82731e9640eca0b8b971ab6313c9eb92ef28313d2e9978f25192a330464c922d16ca0f9c82191bb1d6e3d2ca2d90471d8645546f286291b1642a492b918d1e3d4f5e21b83b5189e1a646e18f6b1a564fcc00487c516ca33cc737904325864f5c8a78daf19ae3baa781ccd72551450694691ff24f6388477b92931d9633f46eb85af1eaa335c70f82e921b618dc4f49141240e3adc6e992ef22a53c166ab80d7012a2e5c8914c7d9b8e04b483a52efa82e05bc5f292ee9ba74e043a181571ba531fe63f8c7d1b3d31be6378c6b2295398e3ea8e6f1c42335c2d78d32998b372c7108dd7194e36ac80d87c516ca38e475b902120e60ce46628ec5187a31d46258e6321fd4a4e9498f049cc7329c63e9453035a0f9c73184a3262549a66ed84ff24d146fe66e823324ba480c27f91bea717166c2d48bd8985b3c1461690371a2a4e2c7aa4e219c424aa26c4c7a71c424aa26bcd41702de3a448d18e669a5f505c57a8d2e99cb505c7c492e919ca3a12a0bcf091e0a505c76c8d791b123c0c73793e11ea2336469953e19e12505c76c82e91e0639bc78494171db235e46c490db19ae4aa2781cd7900121f547818dcb20353c0e7818f09282e3b646bc8d8927c2323c22f8eb51d763b2ca209191193a3e247e88b29283243cc6e68d771f0e47b47008ff10e86055c7558e190c4e12a476e91a69e073c24a0b8ed91af236247818b7d19b234ca5becf051ea23c0c78494171db235e46c492a919ae0ba486d4f03a7c23c0c64e8b291aae46445cc8c8f08be3ad475d8f891e12505c76c8d791b123b2c31b8b7d1b6e371c71394c31be20ff47478cd7240d2df64f48eb727c23c0c64e8b291aae3c24647845f1d6a4ba4748944116fa35e476591911f0e38045f28d8b1eda52e4755906f0a9a39fc04a91ec9e0735e46e5901b1af23c24a0b8ed91b1200247378f031af2) (q (ReplayFast.packedGroup 6 0x3c4c62f8c0b1fba38246d783e71cca40ec7a58d5b222e37c49eb8bd117c62d74905921ea7af51047f34bf99e9239fc42588d717f2356c9eb912d222e2f8c6f8920b1d1e3bf41b08c30a43f33f47474c0b992a505ca208e6f17223014605921f23a2445c55c8cd1119e35c49618ea9202a3b625e8d417192a35bc6b88bd1222e1a2c6f88cf119a646545de914e9fbb51046f15285992a208c73f51eb992a40242458e7f1ca63a4261fcc77282e2fa49078d571722358c6c78c3f20de0c848f590fa9e4b3c949424c99a88232547358f0120123ec4a0c4f25992a3c047924fc9a12a505c6ad8b97222e358c5fc882322462fa468d8fc9215d4de62a6937898633aa47655497a82e2e4456b8d5b292d517ea0b945f23e13dee6158cf913e63dea865d451282d48566eb87a72429388e7118f54a37f332c6668cc928ca46fc03d90ca9c47388c70f511d986244727eac009035a48b2946cbf929013a7e64a8e9e9a6f0fcca0b53679302505a86ec2fd282d30ae442941699b32bd4a0b544182de505a63bc273282d42563ff941698eb31d463b90949e1332548ff92eb1c56423c8044ee39e5e3b8a8eecdcb20354bae64a92ea97db36145f68e78a1f72fe45f487ff1a3642bc89188d7225a477487d4c6d992a1c0473f4ca19abe2e4465050c39a2215d48fd4c6b9b92406a841d00f23f5347e64a8d1e9b3f367c63a90829b3f32547d38d9f18d631b48614c7f992a001475187d518fe15d4688503f8d9640fa850cc951ac6505c3ff903b23fe2fe45cb8e2b2012391c5f4912d11ae42baa29cc9519ba474291dcc952476128c69580091f4e3c4287ecc4d18960024a2990fca6a73b2c8f64e2399c6388a64acc9526a642847378f091c1234cc8508e6f28823d5466c8e231856387c17490dc9e135104784816f1bc532565f28c9526ce5104784898102de34dc22f8eb51eaa4a347ea8e0d0072468c64c8fdd19325104784803917ca26046118b1f1d0d3f767118ce31baa387c7ee84591ffa2f8c5ec8f1f251e4ba47e88f89259a3fb474891f11c4e13fc6c590ef24c245547ac945b23f5326601c8be528823c244c08f551932387c6718e231846373ca208f551932387c784816f0072468c64a93671a6e117c75a928d1faa3c7c50392e91f124b347488e2721de32d46c591551a8e47ea65ad4411e1200e40b78cb49b9f2c7c6944c99993251047848af51856388c6e78d851d8d373e9b38dd51b9e325469b845f1d6a3f547e88f8923e2344c6708c931c4a1e641d892cd1d5613fc2a68ec91402424a763cf1f1d8d324e8508c93192e31cc8e74c99a8823c240b7803923462f9464a9367130234dc22f8eb51eaa3f5464c8c931822210c4e092cd1dd63c7c4b692e91fa23e249b48e9121e63aac7138f270a9a371c74689df2132157c8cb90a89d1b387c6158e231b9e3754746921d133641cc05591fb000a176c8299219233d3bae61294411e12260458f8d28992b325496693672882372c775901b1c721f1469b845f1d6a3c249468c5918aa43fc9378f0f24de3bac62c93672882372c80d8e3918aa43fc7848d3708be3ad49468bab21423e9c38d8c73218d2eae8f88f0128de2eaa787cf0f1e0247c491492cf21de40ec87691551aaa38949cb8b931c464dac6708e0328c949be7758c5926ce372c80d8e3918aa43fc8508fa71a6e117c75a926f0e364b1c78091f118e6431a963d3671b96406c5b290430f8a4e64963526fa6ce372c80d8b6520861f149cc8c591c72315487f926f21de40ec8768e251e6e4d9c6e58eeb203634dc22f8eb521e6450c8f84f379e024b1a947d4411eaa16a420b928e992b4d9c6e58eeb20362d9482187c51a6e117c75a8c9523e23c047879399258d3c3e7298e911e1e3cdc94690ef28de455264ad3671b96406c5b290430f8a32546518dff22a242a42ca8e39140246d479783e7194e326462c8c9318aa313c87f8e7d0a8242643f389331b5248bc8a6919304e20c7c8894c95992a4d9c6e5901b1c721f1465390a118b2324c62a8c97239e2e7491090ff1cfa48a4967936b1c065212910cc971926329c85091cf192a36929b5d4411e124a34877903b21da45549b58e24992b4d9c6e58eeb20362d948218e390f8a329c85091c51a6e117c75a8c9918b2324c62a8c95192e488465193671b96406c3e28c5918aa3e848a45221a39e31cc87f91f1035a1c6c780868b290a48846ea8ee5229a48649cc92c69dd74d9c6e58c5918aa406c3e291491dd633048e18cc11dd64d9c6e5901b0f8a2d9465390a1238a32646498c95192e06b438d8ee90d1633d46518fa099eb52149108dd51dca36a48a651c3a59a30448e19352a44338e450087c5228a4d9c8a8922119ea1f9c84c5485a6ce5194a429150a3874d9c85091c31cde3e9c627871b1f4243146518fa31b4133069b38dcb1dd6406c71c8a0116ca3adc8dd90431e5e1f1465390a1238a32646498cc1192a325c7188eeb26ce372c80d8ca72142324c64b8c731cfa473c9668cdb18224d4a718c1ad0e364e643458e3105d245446ea8cd9229a4fb41b08f2b171538c69a98beb1c6242849b38dcb2396330465e836120a642f48398f9d1baa33c48a84c1197d63042775d3671b96406c79787c521423bac65391c5197a3ba476181ad260e37bc77490a1238a32f472c915121820ba497d4def9bde) (ReplayFast.packedGroup 6 0x47fc71592eb165249ec65393311f32454c6e4901b0f8a2d946a48ce31c02143c38390c329263af440f926723f640ec8048d091ed62e5ca1e81471ddd338e8ff8f9922a6372480d87c524f64cc466b8ce31ece30b2752d11524363bcc68a8ea519ba338a9f8d1bb25264fc47cc9114a377372c9758b2923fe47ec81d8b971ab6445c6f887c91c42375c8dd915327e244546648c5399ae314a8ddce211bae42dc6e581ad245a2d9475b91bb23fe38ac975923b1ed640249468361198a1504a498b8a99c749ec99890371eaa4bac5948ce31c3e0d5c6808a4f1d7a3b9493492069f3349ec9988cd725d62ca46c7849120de3e646368e7f1ec62e5c04a91171d7a0fa487e8fa71cde437487091f105d23b54a4c8c2ca7e34bac59493f11aae49ec77b8aff19b249ec6e592eb16523bdc99e8c33184630b42ca8bad00123e9c8e28c2d17d647fc71592eb163e3a1c61583b1201243747848d9d118a47c464d8c631f3e33e299ecd151c46337422c938b1d7a406c3e28ee528ca13fc9034cd9a526124469b921b1c45481e81d91f1172e3b541f49116a1bb47fc715900918e63c226afcd5f099e4372664c5af1c414d0e5c88d63036a30949a1528d9c424a3473091151992336c5948b911bae16bca3f8637240e37c49e2547f8b5e336c6994bb1976240dca3f8cd899933af45948cc907524cf45f98ebd1992250c82091f1156e33e415a8e61222a04ec81f8e850cea3c8474e8b291f9239fc7488e5328de3e24771931899932fcc74286751e423a747309115251a3af45948be91f92332473f93191d22394c7e88b2917222fa42bf8d1a9fa33e2477192031c412fce75e8bf317d22ca475e8a4519922e4477494971cc244549468fd1266e3d2477192031c413d2698c8e9d1e42409433a8f4927de3f7c75d884b11ae33e49328de524a21b2c0048d6f1c1239bc5f190daa66f2ca475e8be9148a33247e89497172239fc7488e531dd23e2499b8f2d25d23a7498c8f4927de339492c884b19f2369c1da87651bca384c6b88b9f2079480e00282331bae16bc66b8dd3240546de0ab93811c4133265c88a251a354a367e09292a6bb377c9ae4fd19f923f446e1928d204a3f7a7e8ce7f266e3cb474e93191b8a4962946ce9d1b923f2498c4d919b223e24946545fa8be3f42666cccd199236ac6538dcb20361f145b28f2f236e3adc83a9073116646fc6e58cc9199a406c5b28eb720e641d44598ca7199630f462683e7231636ac3e28c6f0012416465c836102ae53148a484a31ed633cc91291511aea519463280171252434c3cf914a9aeb373480d81ad1aea3b8c5b28dad00e2410c6468f29000a41d28dfd1bf22a231f4762866524312fb6a208beca1f743eca0b4ca19942505a9d5d36727553c167829416a26744cca0b536fa6ce4dba752cea5282d4fde9fb9416a7174d9c9c550a3a6ce428a779d3671de5333e64a8cce9e37325478d4bd7a8822f5a73fcc951cfd4c9664a93249bc751046f14cd999b24dea9c1d383282d492e9259416a8a35144a0b4d379a6e32ba90dd36724354f169e29416a4e749cca0b4fb1a8823ec28d1d44123454e6e9cd9416a04b51048125351a8824d42723cc951c8d2fce84a8bf2a87b4254a1e53efa12a4fbaa37d46f282d4bb664a92eca9935324a0b53c3a786505a907d20f282d3986a208e60a1134224a0b4d6f9ade505a9fcd3f9282d2e7e5cf9416a7e34fc4a0b548da6ce52329a5cc9526954d0e9a19416a8135024a0b5303a8824c0a879d4412049445e88b9416a5b74b6ca0b5123a246505a777ceef21e5386670c90f2a3e347c47e85041a0823f427b1cc951ec5474664a91d0998732546614fc1a8823f02793cf2721e53aae7558fd09daf325476b51ff992a47fa900cc9524014c6664a93189f3331dc7cc52f59fa24bd4a0b4e79a88239e27f3d4411fcd404e69b90129f7b4d9c7de50dda1ba3d4a73bd4411ced4946a209250a15f42548575237a88248da680cd371a0141be63b906e9a8343746a04bdba6ce2f6a68dd0951a3534a69b38d289d0f4d9c7434f49a12a3d22615caff0cde23349b38c2b1d0e308c68a8bfd1802340a66eccdd1c41447ea208e60a8a70024a29911ea29f325466b914ea21f0ba48874f3392a6480a6b9d0dd1ae635c47994c158f4e396a879d0f31fa15206a0b8b9907fa445c6ad94809fa33f446c28c149db300e476c4db79b6e39ea6d8cdb12175388e7118eca982b3f44a208be7246e30546f253cf99b24f3a7e8cfd1192a39ac7928d1f1e023994a0b9441192a23140d693c100121f145b28fa7238a410c788908f1b3a506464d8ca3173a318c6308d8b204a1a2c92590391c4e37c47048dc32156411c6698daf2416453a9e0d441278240947134e6b992a4254a2094171e4a39ac8048be923d62e447808d1f1932409468d90af1c4e212c46b8dc5246a49449818d6f1ae238246048fd117c62d7488b82b11be23b8c932835900122d946999043191a33f46d7920b1d1d47aea209095192a505c7928e6b2012326468f8f0117d247ac7e890251c4e0ed43b293f3278200243e282b116ca410c6468c0b1722394c74892851b5e3724a498d631fba38245fc9441192a505c64c8f251cd6347c780900917d247ac7e890251c4e2e447298e91076a1d949f993c100121f1415891c516ca35248218c8d1b5a)))) (q (q (ReplayFast.packedGroup 6 0x486c7ec8c2c9c47388c3548c3123f60d848074fd993be3f6461853c39a963ad422f8bdb24f63bdc98d93c319f94eae5ed93ab1836494263fce090ec630c46e68dd706c241cc00285db18fe3a8c8a4531b98064bac98d8fa70ca6080475387cd230a003c6a58eb508be207c7828e21216e335c87091fb0aea1474795932b24aa26a45c05083a5d64e040028ea32105377e6ef8dcd0b5e4a6a5edcf0517b64d448204f699a7a4f6a5edcf051a962f6c81e927b1d6a117c77b91ff1c564bac59491fb20762e5c7b48d4b24f63ad422f8ef721220d847e08c30a123352c81d91fb25d6128c2ba8eb508be2ca484891fb25d640ec2ba8d4b1d6a117c6a48d1118ca15046168cdd1c42352c75a845f25d62ca481d8b971ab6445c6f891fb0a8230b46ed92091c12378a632d2eb16522e5c6ad91171be23194251927b1a963ad422f8ef7238213fc6168065220a3a9c7308f9519f9424606685c904d2424427f8c2d00ca440a848d0912032051c6fb50199ab62e5c80c91169ed33af49469009103e3da498f8fc118624b540ab8cfd1daa4e6c14b8f891c4e00e48d151c1a122194c2af91c1239241648588f07115a433a5edceb508be4bac59491fb20762e5c5ed8fdb194250f476a8cf91b4e17e412a814724fa38827edd2eb094615d493d8ef723fe38ac804881f1ed23f6c1b0800f0402428c6a48ea719fa36dc7ca9349199e33a25edd2eb094615d493d845f23fe38ac5ed928d19b6402440f8c731b7a39b45b5800f040235247538db122961e7c8704f059a963ad422f8f051c4130368ff8e2b20124bac5949153299230348504fbd9f7a388a782d27b1a963ad422f8ef7207647fc71592eb23f63c147d38e3520123b3c9468e4711f2061c5948d5b172e30fc7e28df1222d30fe93d8d4b1d6a117c77b91ff1c564bac8fd8f051f4e38d48048ecf251a391c47c8187187e0e9481b86e9242a3bca81bd27b1a963ad422f8ef723fe38ac97591fb1e0a3e9c71a90091d9e4a3472388f90aea061c61f8a3920b2472481b8f5518e2128ca588d9119f242144738df311ba3dec75f8e05152e464c0328e1e9f8b3f148438953027633f40568cf89de73f148438c311c12254c09d8cfd19f24dbc7794e358cfe14748624f05a3f649ec6a58eb508be3bdc8ff8e2b25d624dc78291fb1c6a47fc49b92eb190e4bbc8a94f0596d60d9c61f928d201219fc28e90c4987f47ec9758c871c8e19fc28e90c49c8f47fc8a992eb165240ec6028e2b2012391ca648df1187e30c43d3854d1f8938d69758b292076356c5cb91fb24f6352c75a845f23fe38ac75e928d20123c6c71a8f0523fe38ac9758d4b1d6a117c9469009126e19fc8fd927b1dee15d468887431f8230c2782d153012a3c148918d151c0633746ed925c9b231e9c7e08c30a7872fac58f93aaa41f4bac594920f1cfd525e9758b29292e39fa6a5d1ff1a964bac8fd93c31b22461ca568ebb263e2f9487993531c4e3e249818d851d95352e97791529d9702d49e753c3a3fe38ac80493c322a636448c392eb165240ec7e49353a6a64d447e08ea90e863aaa6c8cd9126a23aaa6c8d4ad25d62ca48fd903b172e3aec6c891ff1d96352c8a98f3b23f652b4765918725d619fc28e8b292076356c5cb91ff222e37c4864800f1a923b9c8078fc522a64fdc96591ed26a63cd44a993e919f93cee79d8e412495352e33f851d201e352c8644ecba3fe38ac97590092786454c0c392eb165240ec8ff8e2b2012461ca568fc923da4b2c7658fe71e6a363475453c3a95a40ec9758b2927864a9a8c3d4ad25d647ec25191870aea48dc0c388f9190e0e9451c91d323aa51148128dc507560ed48c990ab2626150492b8f35198540968ff8e2b23f6461c97594ad246e23e47b4900917de321c49b8ecf030e2ca481d8d5b172e3aec81290891c4e36147c45237a6a23aaa8c3d1ff25de454a953d03b23fe38ac9534e4198e619fc6f8800f1dce2dac72087cd230e2f946c5923727f238245f18eb113ca04ec6fb54ada5d62ca481d91f1295a514475554ada95a47fc9779152a95b4bac8fd84a323e23aec6c891ff1c562ca42ba8187295a23e46438937034e28e46a48fa71cde472482c944518e249cc6e68f1b29624024a4093ef26863c9c67e845f19924cd4887914f20ad49ce8fd94ad25d6321c49b91c918e2128c82c8fa7034e3c6ca5894811f8230c2a40d1ff1c5640248f8927b1dee117c9f78f26a963051ca5854ada5d6061c8f891fb1d7647fc71594ad23e23aec6c8903b25d62ca45f7948124e63e22a40d2eb251a117c594903b292e47b46ad8b9721e6520497a9343222e389c9a98efd13da33f46f88dc51f823aa46768d3ea95b4024a5692eb030e40ec594938323da36740078d49187a403aa56cf891b3a52b48798e26987b3f043a18c30a19f433c6fb4bdb9dee44545ed8ebca5ab332496a4dc399ae329c6e192650f8a30f4a299151198e3d9283ac9450bb641cc83a88b31e51452663a914897b72bfc2cd8bdb1846388c322938a97b72faca468bdb082e388a851d2931dee2bfc90d8b1f1c463bcc8518d370d520d5c5ef841b2266404c88b92e6a37746ec9758b29219639fa8ddd1ff23764bac5948d5727e146ee8a98dc923f606b491687c525d62ca481d8d5b172e46ec949927b08663a948ff92eb16523e646ad8d189f33) (q (ReplayFast.packedGroup 5 0x207c6ce8d631a96080471c8c6aa077358c6a5903b040238e4635503ba0764bac6b1881f1b3940ee8ff8e2b201240ec8fd4d5f8016357a81dd2eb165240ec5c890cb25b644ea5c8d2eb16522e446a58d632076445c6f88575223e34ac7b58b651e5e35246508d631a9634ac0048e6f25d63dac5948b91223e46eca1e845f1e4e3ad40a391f123da502c67e4ca1a27607f46508c33190e4cc49754c8788be3ad47558187190e3d848f68efd19fa335c7994ca19ac6352c6958b651a9200249758b29172240ec88b8df10aea447c65081fd1c324bac5948d4b1ac632846958b651a921f1493d928d1a2a38846438cdd24d2410270cc45f1d6a3aac0c38c871ec247b477e8cfd19ae254c905513b9ac64bac6a58f6b22763864619933108bd44ee6b18d4b1a562d946a487c525d649ec70c845f251a34546438cdd1dca44ea998d331251944ee76a8eaa9c33358c6a592eb1d6a386475581872275358e88f92eb1652358c8ff8e2b22a6355c81d8b9718da47fc8a9911f1a964bac5948c611dee33f46188dcb203600247d38e6f18e64c6c6518bdb0cfe517c6998eb51992117a636d00918da53245f4920f22463f2468d90af214230344738c4124261d64103865b194243ea77bd27b1dee117c75a91fb23fe454c9758b2917b6525c33f945e98c34bac8fd851d1a9647fc8a98b2918c247fc8a98d8f013641ba630cbdb0cfe31847828c7328be06b475a845f23763af4820946b25b61f141f3908f1daa464c6518ee52661525e9758f0518e731cc8474f059a96080471c81ad1f5d2f6e97591fb1a9636741008e39035a3eba98dd08f25d551ae6a5946b23f54cc62a08c2c9a9747fc6a592ef22a541be9758b291aae41bc04a8e7ea297452c3cf90da9a97352c75a845f24f64cc477b8fc11862375c6e68c0726363af45ed8f0523fe38ac97594972012207c5f58cfd19ae332496a8e0d2282480c6d38c35232e3a8ca6291fb1ee241d2706d2eb103e352c75a845f24f64cc477b8fc11862375c6e68c071e0a47fc7158e0d19ae332496a90832282480c0ab8c351d465314789907497d71a8c5f58b1f1f7a3094351948ca637352c75a845f24f63bdc5ed91ff1c564c6c8048bef173231fc8ff8e2b263640245ed81b527552e6667e8eb508be49ec9988cd723fe38ac80492eb16522e6477b8fe7278a4b6c6c68df11daa377c6184c7f9a963ad422f927b1dee31fc11a8c30a22f356c88b4c7fa4f6352c75a845f1dee00e467e927b2662398c5ee531b9a963ad422f8bdb24f63bdc98d8cfd1c423094975881f189631fc9e189c119f20cc4862800f1f4e35243298beb163e34a47118ef71866) (ReplayFast.packedGroup 4 0x40f49758d891c42396c31b947f1cc244528eed2eb1cc2445471091dd28fd4d2e9a587c520354bae9758e6122294bae9758fc125254bae7108e9125d637346648e5326a232e46eb8cd724063cbc7318ebd2702335c66487d51cde34ca9c0d381236e38043a18eab207a4104a628ed50cea4fd479092651f122ec4a048b791d3a4c92731d2eb1cc62f72975ce911ca64d44975903d1c42384473b8f88a5d738845f292eb1d7a4de46bd8e78a5d74bac6648e0718a6388466b8f6921b638841748c2d19ae33249ae8e2119ae375c7038cc924122a2c8a286371a654d764f48d32a1b7436c9ae92591cee3cb27b4ce9118a6394c9a8903d1cee3e228a2d1451ed14d766eb863713d239bc8a2935d1d6e34f463e925b1859314e7108e119b96329c6648e11197236ac6eb8cd718a63d946168ec5197249946e18e3919b93b169fa8ec527b6283c90c4cdd98964a4c66e8dcb1faa3884a3292931992398488a51dd86b23cbc8ee4b7980162de45bb94090a962ec45f38d731a82357c9e78bff024a4472a04c29728114fd631b93f520e934769008d1d22aa454c5d2932f1dad51966e581ad245a2d9475b87c528ca45146ea9073241601ec666854d242234f2625cc4b189a43fa748ce9125d74bac594903b23fe38ac6b190091f9239fa6b1cd6325d6))) (q (q (ReplayFast.packedGroup 3 0x4bb27d3ceb500123e9c3e286271e363aaa6bdcd7b189638e475a8e911d7619d466f4d7b965235ec75a8ee9035a38246538c03180e189c7558dab26a2372c916800916ca474475b8dd720e618f497a4dab98623aa47478ed91b563c0c737922a9f3b41cc7ce8dd51bae454430d91d09cdf00243e28e6f1b4a452a6bdceb51d223aec33a8d7b035a47c26bdcc4b1c72337e8788bd6a3e33ad48f88ebb0cea4bbc66f8d7b1b923f9c79090091d3a48048aa4cdf9d6a189c7558c071c1248b400487c523a2337c60a92111d5245447b28ed89d6b3ad49a8c45f26a23f049494faf835a3eba9a8ce9126a22fb472991dd1f12) (ReplayFast.packedGroup 2 0x372c9a58e9f2012378c7048fb11a3a1d0c5eb90f100121f145b28eb71f39367e3138eaa98d7372c63583890e8600245b28d491b3d2f5e5eb8e909d6b3ad49748e909d773ad475d4eab9d6a3aaa68eceb51d7619d468e8f211d39312e6f18eb51d7619d46258d7b1f4e3eba625cc4b1c7231ac7908e9d25de)) (q (ReplayFast.packedGroup 1 0x312e6258ebb0cea3aac7548c311d1e301c6f18ed91b862f5a755cde31d56367c6258c6b1a3a362c5f28e789d57189c7554d9f9bc6367c75d86751896) (ReplayFast.packedGroup 0 0x3f045f68eb51d563aa46258c052551)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040181011000000000040480000000040400820400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040181011000000000040480000000040400820400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  exact peel_all [8,34,41,47,58,66,103,106,114,156,160,168,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b20,b23,b29,b33,b51,b53,b57,b78,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
