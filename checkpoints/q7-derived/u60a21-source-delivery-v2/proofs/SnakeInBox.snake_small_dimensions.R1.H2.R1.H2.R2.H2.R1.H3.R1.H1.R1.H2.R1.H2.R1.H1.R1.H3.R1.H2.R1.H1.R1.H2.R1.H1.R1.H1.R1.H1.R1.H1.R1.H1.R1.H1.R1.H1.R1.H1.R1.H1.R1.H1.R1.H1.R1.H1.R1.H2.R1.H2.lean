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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 66528440148023)) (leaf 66527500755017)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 58384737)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 52828443) (leaf 4473305)) (leaf 62129454227497)) (.fork (leaf 68727060930605) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 48934106505287)) (leaf 4407703)) (.fork (.fork (leaf 4210971) (leaf 135805726941411)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 119311307448473)) (leaf 111610833232003)) (.fork (leaf 62127843385361) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 911196409186092210184164016176)) (leaf 4210967)) (.fork (.fork (leaf 56548065) (leaf 4268551)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 53598585) (leaf 131403384938543)) (leaf 629)) (.fork (leaf 4506093) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53332555735117)) (leaf 55253571)) (.fork (.fork (leaf 464852542219) (leaf 657)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4571523) (leaf 128107668906181)) (leaf 53332287332425)) (.fork (leaf 130) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 226)) (leaf 69826572574767)) (.fork (.fork (leaf 42682916941) (leaf 4260209)) (leaf 4325655))) (.fork (.fork (.fork (leaf 673) (leaf 139105067032699)) (leaf 4440557)) (.fork (leaf 693292364427837485998026178580) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 54712833)) (leaf 132507192058031)) (.fork (.fork (leaf 4473239) (leaf 56515293)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4292989)) (leaf 4456953)) (.fork (leaf 4211023) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 96216999387271)) (leaf 128106595147913)) (.fork (.fork (leaf 51407077454) (leaf 18144022454287)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4358521) (leaf 61027123585067)) (leaf 1188499817268446144018875940960)) (.fork (leaf 110511187435657) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 140204578824415)) (leaf 70926620958785)) (.fork (.fork (leaf 51132995575877) (leaf 55531042086981)) (leaf 55777923))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 457335431929)) (leaf 139105067180253)) (.fork (leaf 48934106505241) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 1134023806189564056888371396682)) (leaf 68727329169461)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 117110136348821)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4555263) (leaf 1109252612881106658073752371264)) (leaf 4342049)) (.fork (leaf 1143928535577249675705230868558) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4391285)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 113811198697607) (leaf 99517815234611)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4456857) (leaf 4538849)) (leaf 52231030431771)) (.fork (leaf 16079734143533146123) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 70926084087873)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4276601) (leaf 643)) (leaf 5218911))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 443375084243)) (leaf 851768033450251791294591041608)) (.fork (leaf 1158785629363652716749034520660) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 673482904471784551806394269704)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 44) (leaf 138003542139035)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 53331750395921)) (leaf 671)) (.fork (leaf 101716973494325) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 128108474425541)) (leaf 4424161)) (.fork (.fork (leaf 67626206978075) (leaf 106115557138605)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 139103322218709)) (leaf 58384685)) (.fork (leaf 69827109511271) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4391293)) (leaf 95111849811981)) (.fork (.fork (leaf 4587981) (leaf 7129)) (leaf 53002939))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 767577834835439091427274276902)) (leaf 452368769771)) (.fork (leaf 30238247673863) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 846815668756404478836625522758)) (leaf 54303183)) (.fork (.fork (leaf 53205321) (leaf 54843921)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 55450203) (leaf 1084509830141125496230477217846)) (leaf 66526426882133)) (.fork (leaf 123709622509721) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 43891023967)) (leaf 70926621139049)) (.fork (leaf 53330676293663) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4407755)) (leaf 53582199)) (.fork (leaf 871577492225609516479488393248) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4440499)) (leaf 35737953558581)) (.fork (.fork (leaf 44964896879) (leaf 48934106112023)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4489629) (leaf 70926084202577)) (leaf 639)) (.fork (leaf 45636067449) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 66524816023605)) (leaf 53778831)) (.fork (.fork (leaf 461496689413) (leaf 66528305913909)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1218209169838954549289179250796)) (leaf 134705544077493)) (.fork (leaf 96218744217647) (leaf 4571551))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 131404458745903)) (leaf 24740152582149)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 693292363247137775041065943048)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 470893077275) (leaf 56154801)) (leaf 822024830477183337389646970892)) (.fork (leaf 4325697) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 136904298930391)) (leaf 139103322218701)) (.fork (.fork (leaf 137997233119323) (leaf 4473333)) (leaf 681))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 461630923525)) (leaf 119309428007063)) (.fork (leaf 4555201) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 688339999733882083300511727622)) (leaf 56531679)) (.fork (.fork (leaf 53565813) (leaf 86322064891931)) (leaf 4506085))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 65427989127267)) (leaf 4260161)) (.fork (leaf 1005271995260933923337441165334) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 58384687)) (leaf 48934106603603)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 54499815)) (leaf 5021748))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 454113813233)) (leaf 4325755)) (.fork (leaf 101716972740661) (leaf 136905775554793))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 62127843434569)) (leaf 139100905971885)) (.fork (.fork (leaf 42334217707533) (leaf 29139004465157)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4325757) (leaf 807196750615330164414538596358)) (leaf 4407799)) (.fork (leaf 1228113899115946189564484649072) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 132506789388489)) (leaf 45501833335)) (.fork (.fork (leaf 53332689936415) (leaf 841863304062557166928214392852)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 30239724216359)) (leaf 25839664226311)) (.fork (leaf 48933703852101) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 47782756376)) (leaf 4243763)) (.fork (.fork (leaf 4587973) (leaf 121510330736797)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 4473337)) (leaf 136904298930377)) (.fork (leaf 58022805) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4407683)) (leaf 99509627953173)) (.fork (.fork (leaf 4334095) (leaf 62129856897071)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 54352341) (leaf 58384671)) (leaf 1109271653573455062324326301760)) (.fork (leaf 655) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 460154348287)) (leaf 4309361)) (.fork (.fork (leaf 4292909) (leaf 69827109511223)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4227393) (leaf 57990033)) (leaf 4473241)) (.fork (leaf 56630687948871) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 53331750363153)) (leaf 105015105675311)) (.fork (.fork (leaf 70926889607261) (leaf 86322065875085)) (leaf 4235779))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 96211495673871)) (leaf 473980461859)) (.fork (leaf 1223161534459014884902752075886) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(endC h 14 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 123709890863261)) (leaf 831958574674898568059919368208)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 53331750412305)) (leaf 4391281))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 911196409186092210183895384112)) (leaf 51944013910)) (.fork (leaf 136904298930329) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 42280214599)) (leaf 57731273482279)) (.fork (.fork (leaf 4530727) (leaf 85218258296859)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 53926305) (leaf 851768033450251791294591041560)) (leaf 18144022437905)) (.fork (leaf 935920755438411884356153589818) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 945862961526514563876414799934)) (leaf 4301323)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 130304812884013)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 438945358537)) (leaf 48933703852103)) (.fork (leaf 4538777) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 1238016210762704572061983604852)) (leaf 846815667870933741150711365654)) (.fork (leaf 4374789) (leaf 4440451))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 46734412161093)) (leaf 67626341195803)) (.fork (leaf 4555253) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 139104933028021)) (leaf 455456154355)) (.fork (.fork (leaf 119307280507017) (leaf 4342101)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 708149458509379421723259224078)) (leaf 1084509830362490931464203714614)) (.fork (leaf 56187573) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 43433863553039)) (leaf 645)) (.fork (.fork (leaf 4473321) (leaf 633)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4407727) (leaf 61029808201775)) (leaf 56628003282983)) (.fork (leaf 100617059360903) (leaf 4391245))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 467671458581)) (leaf 4309317)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4555261)) (leaf 4243739))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 70926621089889)) (leaf 436126442177)) (.fork (leaf 464449839883) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 648721082183211673325238550535)) (leaf 53332690001951)) (.fork (.fork (leaf 127008828317795) (leaf 53975463)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4440523) (leaf 16084304263614980227)) (leaf 70926889394241)) (.fork (leaf 4243835) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4473299)) (leaf 132507057627309)) (.fork (.fork (leaf 140202833862871) (leaf 62125695688749)) (leaf 4211047))) (.fork (.fork (.fork (leaf 54139323) (leaf 688339999733990172990103502854)) (leaf 4407743)) (.fork (leaf 66527500738601) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 137997233135739)) (leaf 46732801122309)) (.fork (.fork (leaf 4522423) (leaf 1105924)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 43435608825863)) (leaf 841863303177095435342177665044)) (.fork (leaf 99517816021045) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1143923699357457876775989264462)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4473317) (leaf 120406926254107)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 58384681) (leaf 69827243663455)) (leaf 931005867666333555936184696888)) (.fork (leaf 713101823203226734181224742928) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 85214097530899)) (leaf 56171187)) (.fork (.fork (leaf 14844279480323) (leaf 95115071037483)) (leaf 70925010329681))) (.fork (.fork (.fork (leaf 4391269) (leaf 649)) (leaf 57731273269289)) (.fork (leaf 70926889525345) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 140203907735759)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 96210421899303) (leaf 4440501)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 990405230067978467210733617168)) (leaf 4530727)) (.fork (leaf 136905775308983) (leaf 47834057990151)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 68725987057749)) (leaf 4407731)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 89619258433539)) (leaf 4325717))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4325753)) (leaf 56892171)) (.fork (leaf 136901614297269) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 62129722662957)) (leaf 434515632827)) (.fork (.fork (leaf 130303739125805) (leaf 53762445)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4243787) (leaf 62127843434573)) (leaf 4342043)) (.fork (leaf 4391271) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1188499817268455151218130681952)) (leaf 57088803)) (.fork (.fork (leaf 140204578660475) (leaf 62129722695761)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 58384741) (leaf 53332287348821)) (leaf 1143928535577245169356555534414)) (.fork (leaf 138003407855771) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 452637237995)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 123709622493337) (leaf 69823216607263)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 52642485)) (leaf 1158785629363639204299945443412)) (.fork (leaf 57613155) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 135805324288227)) (leaf 70926889607285)) (.fork (.fork (leaf 57662313) (leaf 1262776220732490710621275799678)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4407775) (leaf 53328528744465)) (leaf 123709890928845)) (.fork (leaf 46734143692805) (leaf 886434585716887172541300916262))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 96210421899279)) (leaf 53331750395977)) (.fork (.fork (leaf 4358513) (leaf 836910939368709853920291733522)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 140202833862863)) (leaf 70927023743073)) (.fork (leaf 69826572574823) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 441898509007)) (leaf 58006419)) (.fork (leaf 4571549) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 56875785)) (leaf 4456945)) (.fork (leaf 35738356211759) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 99513654517813)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 44535523156041) (leaf 65427854876743)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4276485) (leaf 466060649233)) (leaf 140202833862815)) (.fork (leaf 113809185431687) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 53614971)) (leaf 4506061)) (.fork (.fork (leaf 106115691372719) (leaf 1228113899115955198962762645616)) (leaf 4276563))) (.fork (.fork (.fork (leaf 4325659) (leaf 127008827564131)) (leaf 99513654485013)) (.fork (leaf 70927023611969) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 26941189365801)) (leaf 69825364418591)) (.fork (.fork (leaf 54663675) (leaf 119311441272983)) (leaf 56351433))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 45099130993)) (leaf 39035280089091)) (.fork (leaf 130303739076653) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 4227401)) (leaf 52822711)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4243805)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 48453926946) (leaf 2163392811492445440261135065858036871672676356)) (leaf 136901614280857)) (.fork (leaf 4473315) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 65428391780451)) (leaf 80814775779332)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 812149115899509319876720754696)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 85222151577731)) (leaf 4276521)) (.fork (leaf 31339638497305) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4555259)) (leaf 58384717)) (.fork (.fork (leaf 53795217) (leaf 931005867666333557036501762104)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4374809) (leaf 866625127531766708720460546078)) (leaf 61029942616163)) (.fork (leaf 59928820162629) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 475188568873)) (leaf 5014110)) (.fork (.fork (leaf 623) (leaf 4374849)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 55630449)) (leaf 4399639)) (.fork (leaf 4506031) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 101717107974297)) (leaf 443509318355)) (.fork (.fork (leaf 4456839) (leaf 58384767)) (leaf 53746059))) (.fork (.fork (.fork (leaf 4538769) (leaf 577)) (leaf 31339772813337)) (.fork (leaf 101715094462601) (leaf 96210421866511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4211027)) (leaf 80823433846787)) (.fork (.fork (leaf 55614063) (leaf 53025075)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4456889) (leaf 26)) (leaf 136904835801289)) (.fork (leaf 4489725) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4292929)) (leaf 52229017165851)) (.fork (.fork (leaf 4391295) (leaf 132507057823917)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4440571)) (leaf 990414901474535384244131266576)) (.fork (leaf 53959077) (leaf 734096635537178628))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 679)) (leaf 66526426767385)) (.fork (.fork (leaf 4276503) (leaf 99509896421429)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 54696447) (leaf 4489645)) (leaf 673482905652376172523805573128)) (.fork (leaf 631) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 478275953455)) (leaf 4588031)) (.fork (.fork (leaf 61029808365639) (leaf 47832447000599)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4342041)) (leaf 4440493)) (.fork (leaf 37934560485379) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 432904823479)) (leaf 72019286728707)) (.fork (.fork (leaf 130307497500845) (leaf 124806046703747)) (leaf 57269049))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 57072417)) (leaf 131407277777123)) (.fork (leaf 4456905) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53385567)) (leaf 134705812644067)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 106115288703129)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 136903762043093)) (leaf 4424093)) (.fork (leaf 4497955) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 118210990497927)) (leaf 62129453998121)) (.fork (.fork (leaf 123709622509781) (leaf 70927023824991)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4489713)) (leaf 55958169)) (.fork (leaf 1188499817268455153417153937504) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 39058595863)) (leaf 4587989)) (.fork (leaf 66526426865689) (leaf 4473289))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 55040553)) (leaf 89620063739907)) (.fork (leaf 1059748007188411278803332268172) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 827006209981051255601953849358)) (leaf 52883652708)) (.fork (.fork (leaf 70926889525313) (leaf 72018481422339)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 78624276406403)) (leaf 44535523123271)) (.fork (leaf 1208302022488926717672722595944) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 455858856691)) (leaf 457066963705)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 118207768879239)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 57285435) (leaf 107212249784323)) (leaf 53942691)) (.fork (leaf 4473335) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4538781)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4374801) (leaf 4211031)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 66526963769429)) (leaf 4210999)) (.fork (leaf 120406926319643) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1025081454921766890906921844766)) (leaf 134702322458677)) (.fork (.fork (leaf 99515801968661) (leaf 4587999)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4292973)) (leaf 4210991)) (.fork (leaf 140204713140347) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4243797)) (leaf 4391241)) (.fork (.fork (leaf 31339772813353) (leaf 53332287234073)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4358523)) (leaf 45631544647683)) (.fork (leaf 127007083520135) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4309289)) (leaf 464718308107)) (.fork (.fork (leaf 457201197817) (leaf 4260113)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 4342039)) (leaf 250)) (.fork (leaf 473577759523) (leaf 4505999))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 54155709)) (leaf 68726792233005)) (.fork (.fork (leaf 47834058006599) (leaf 4506057)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 4522453)) (leaf 985462536780692576485103419406)) (.fork (leaf 437334549187) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 70927023743041)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 99516339658901) (leaf 4456849)) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 4571585) (leaf 4571575)) (leaf 4473301)) (.fork (leaf 4432411) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 112705109844037)) (leaf 4342093)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 23641312026627)) (leaf 54680061))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 881482221023039860632889884708)) (leaf 1138976170883411369896697167948)) (.fork (leaf 44535523123217) (leaf 66528037642343)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4555249)) (leaf 57645927)) (.fork (.fork (leaf 44535388905489) (leaf 119311441666201)) (leaf 172))) (.fork (.fork (.fork (leaf 56367819) (leaf 4227369)) (leaf 131407143362735)) (.fork (leaf 458543538941) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 85218258280459)) (leaf 139103053652125)) (.fork (.fork (leaf 58384665) (leaf 66524279119897)) (leaf 54335955))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 1143928535577249675704961974350)) (leaf 123709622509769)) (.fork (leaf 70927023825015) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 140200686117023)) (leaf 4522397)) (.fork (.fork (leaf 4276565) (leaf 109410601984131)) (leaf 4243715))) (.fork (.fork (.fork (leaf 450892194535) (leaf 58219437)) (leaf 54122937)) (.fork (leaf 4276533) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 116008879808643)) (leaf 54532587)) (.fork (.fork (leaf 4325683) (leaf 4366867)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 109411541508227)) (leaf 4522491)) (.fork (leaf 4588017) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 56629748359175)) (leaf 4440531)) (.fork (.fork (leaf 136905641205941) (leaf 53332287348761)) (leaf 4227441))) (.fork (.fork (.fork (leaf 43756789853) (leaf 53221707)) (leaf 599)) (.fork (leaf 4424129) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4465183)) (leaf 4407759)) (.fork (.fork (leaf 53330676293661) (leaf 137997098901595)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 42145980485) (leaf 66524279136309)) (leaf 96214716899343)) (.fork (leaf 76425118900227) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 95118293082253)) (leaf 53331750412361)) (.fork (leaf 911196409186092210184164016208) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4325685) (leaf 70926084202601)) (leaf 1138976170883411369896696709196)) (.fork (leaf 665) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 38521659407)) (leaf 123710025162959)) (.fork (.fork (leaf 35738356211743) (leaf 125908377215173)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 467537224469) (leaf 140203773255855)) (leaf 35737953542169)) (.fork (leaf 69823216672815) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 140202699579599)) (leaf 29140078370853)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4292941)) (leaf 55024167))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 14844950634499)) (leaf 861672762837928402911926845468)) (.fork (leaf 53332287348809) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 48933972287513)) (leaf 4522421)) (.fork (.fork (leaf 4489697) (leaf 66528037642313)) (leaf 4506089))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1089462195056333739222426124344)) (leaf 122608365592731)) (.fork (leaf 4358441) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4391297)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4243795) (leaf 473711993635)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 673482905652448238364382052364)) (leaf 56138415)) (.fork (leaf 55530505150469) (leaf 822053845287203942044074016780))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 124808731320451)) (leaf 4309265)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 128107668906183)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4506029) (leaf 50064736314)) (leaf 4588001)) (.fork (leaf 25840603750407) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 72019286777859)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4571529) (leaf 732911281978543932467369508872)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 42334217674757)) (leaf 4596271)) (.fork (leaf 83022322917507) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 136905775440055)) (leaf 124801482793059)) (.fork (.fork (leaf 4571573) (leaf 47380054034)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 51809779796) (leaf 118209782145159)) (leaf 58383297)) (.fork (leaf 4210951) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 55974555)) (leaf 69823350956063)) (.fork (.fork (leaf 139103322218653) (leaf 4555257)) (leaf 4424073))) (.fork (.fork (.fork (leaf 4506083) (leaf 139104664461493)) (leaf 1084509830362490931463398277174)) (.fork (leaf 136905372803273) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 54893079)) (leaf 123709622493385)) (.fork (.fork (leaf 66527500754985) (leaf 4505991)) (leaf 4407803))) (.fork (.fork (.fork (leaf 460020114175) (leaf 58384753)) (leaf 955748349207967563039883952259)) (.fork (leaf 4235779) (leaf 4325687)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 56695539)) (leaf 4497955)) (.fork (.fork (leaf 96214716899367) (leaf 4309321)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4587983) (leaf 72019286745091)) (leaf 42336097181701)) (.fork (leaf 112711552868493) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4292961)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4243837) (leaf 57629541)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4563499) (leaf 76424849481731)) (leaf 461765157637)) (.fork (leaf 95117218521101) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4456951)) (leaf 66526426865737)) (.fork (.fork (leaf 117111747322053) (leaf 56924943)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 70927023808609)) (leaf 74225826193411)) (.fork (leaf 121506572230797) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4407687)) (leaf 58384647)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 140204310323383)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4440477)) (leaf 47833655336967)) (.fork (leaf 4432411) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4440541)) (leaf 44535388905541)) (.fork (.fork (leaf 34636696870935) (leaf 458677773053)) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 62126769446957)) (leaf 911196409186092209084383756336)) (.fork (leaf 64327403610181) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 693292364427837482149534138376)) (leaf 4227353)) (.fork (.fork (leaf 62125695672361) (leaf 1158785629363652716749034913876)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 435992208065) (leaf 1138976170440675999679115264076)) (leaf 136905372803301)) (.fork (leaf 53331750035473) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 99517816152117)) (leaf 4440573)) (.fork (leaf 131403384741935) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 57056031) (leaf 990414902064898750246649167888)) (leaf 136903762026697)) (.fork (leaf 473846227747) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 472235418401)) (leaf 635)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 68727732084829)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4506095) (leaf 4506059)) (leaf 53332690018385)) (.fork (leaf 4325729) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1084492905179650891422031331382)) (leaf 4505993)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 437468783299)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4211019)) (leaf 53332689952847)) (.fork (leaf 58399683) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 4342021)) (leaf 55401045)) (.fork (.fork (leaf 7194383321030331514884) (leaf 135804250415303)) (leaf 4243821))) (.fork (.fork (.fork (leaf 4506097) (leaf 57730333745221)) (leaf 53330676293649)) (.fork (leaf 29138736029701) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 70926620958809)) (leaf 40669405231)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 30239724199943)) (leaf 4342113))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4424089)) (leaf 85218258313243)) (.fork (leaf 47830836371463) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889607277)) (leaf 86322065793051)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 4473303)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 124807791796355)) (leaf 46843117578)) (.fork (leaf 53823291506) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4292945)) (leaf 54876693)) (.fork (.fork (leaf 647) (leaf 1188490447982663666200514658400)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4555237)) (leaf 95115071070253)) (.fork (leaf 583) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 70926621139033)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 453979579121) (leaf 464584073995)) (leaf 4522391))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 53286355050)) (leaf 62128917192777)) (.fork (leaf 68727597867061) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 16084238292916330507)) (leaf 4260193)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 140204577906811)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 49796268086) (leaf 85221748859011)) (leaf 455590388467)) (.fork (leaf 85214231748619) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 59930430972003)) (leaf 4342105)) (.fork (.fork (leaf 4440533) (leaf 5021876)) (leaf 4301323))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 451026428647)) (leaf 53332555767885)) (.fork (leaf 124805644050563) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 123709622395033)) (leaf 68725718556749)) (.fork (.fork (leaf 58203051) (leaf 1129071441495734758279226654792)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 70926084087889)) (leaf 30238650343447)) (.fork (leaf 70925010214945) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 1208304440340565946931072008296)) (leaf 35736342732817)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4440525)) (leaf 70926621024313))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 140204444672215)) (leaf 4358509)) (.fork (leaf 52212482138) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 931005867666333557035696324664)) (leaf 4309253)) (.fork (.fork (leaf 95115071037453) (leaf 112705378295877)) (leaf 4522493))) (.fork (.fork (.fork (leaf 122) (leaf 140204578889967)) (leaf 53331750412365)) (.fork (leaf 70926084153425) (leaf 901291679798411096616602468428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 28] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 134702322327605)) (leaf 4227449)) (.fork (.fork (leaf 107211712913411) (leaf 443777786579)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 455724622579) (leaf 35736342749209)) (leaf 4358525)) (.fork (leaf 99509359501333) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4211039)) (leaf 124808194449539)) (.fork (.fork (leaf 575) (leaf 70926889590881)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 822053844696854088489839919116)) (leaf 91819355463811)) (.fork (leaf 55073325) (leaf 51272843340))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 122610110881991)) (leaf 58186665)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 58384705)) (leaf 4522419))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 970595771292620742025836265480)) (leaf 85214231765019)) (.fork (leaf 4260169) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 62129856716879)) (leaf 4555181)) (.fork (leaf 57105189) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 1109271653573455062323789299776)) (leaf 470758843163)) (.fork (leaf 56628003266567) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4505987)) (leaf 437603017411)) (.fork (.fork (leaf 4588021) (leaf 4243781)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 47830836387863)) (leaf 439079592649)) (.fork (leaf 443643552467) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1138976170883411369896697168012)) (leaf 66528440279095)) (.fork (.fork (leaf 70927023349823) (leaf 4276569)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 46574649350)) (leaf 4596271)) (.fork (leaf 70926621089897) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 136905775325399)) (leaf 615)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 43433863536647)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 35738356146207)) (leaf 4456879)) (.fork (leaf 4588027) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4522393)) (leaf 35736342749201)) (.fork (.fork (leaf 58384725) (leaf 585)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4538831)) (leaf 871577492225609516479488393296)) (.fork (leaf 4506001) (leaf 12645390409731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 50467438656)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4424177) (leaf 1010224360840251973481320742936)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4538837) (leaf 53332690001999)) (leaf 4260177)) (.fork (leaf 439213826761) (leaf 128107668906121)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1158785629216065251710269030484)) (leaf 98)) (.fork (.fork (leaf 55528894341157) (leaf 127005338427527)) (leaf 4473223))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 625)) (leaf 4571537)) (.fork (leaf 56908557) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4571565)) (leaf 96217938911367)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 125909316690019)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4588005) (leaf 43431850270727)) (leaf 105015105904687)) (.fork (leaf 4227417) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 70925010280481)) (leaf 1143928535060736335292688089166)) (.fork (leaf 53008689) (leaf 4424141))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4563499)) (leaf 123710025162911)) (.fork (leaf 458812007165) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 58384719)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 17043571204103) (leaf 35736342732825)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4227425) (leaf 841863304062557166928214507588)) (leaf 4292939)) (.fork (leaf 96214716899371) (leaf 713101823203226734181224775696)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 127008962797667)) (leaf 4587977)) (.fork (.fork (leaf 4276505) (leaf 87421711769627)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4358445)) (leaf 55056939)) (.fork (leaf 56628540153895) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 34638307647519)) (leaf 35737416605737)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4465183)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4260137) (leaf 1257824460501553204927940493436)) (leaf 140200686117039)) (.fork (leaf 4276535) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 48934106603545)) (leaf 123710025179351)) (.fork (.fork (leaf 50601672770) (leaf 4489665)) (leaf 4211015))) (.fork (.fork (.fork (leaf 4292987) (leaf 15971647750865510403)) (leaf 846815668756404478836625424406)) (.fork (leaf 105015105871919) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 53328528793617)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 120407060602907) (leaf 58039191)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4243717)) (leaf 454248047345)) (.fork (leaf 4342091) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 713101823203226734181090525200)) (leaf 98416693764227)) (.fork (.fork (leaf 140203907735727) (leaf 871577492225609516479219892256)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4292891)) (leaf 96218475782191)) (.fork (leaf 58384761) (leaf 69825364353055))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 53689057392)) (leaf 54494462076)) (.fork (.fork (leaf 4227457) (leaf 62129454243913)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 67626072694811)) (leaf 653)) (.fork (leaf 931005867408065628105368862776) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 762606125262424593148619816980)) (leaf 693292364427837485998026178568)) (.fork (leaf 35737416622125) (leaf 4588013))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 1247920940039705221737177874552)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424149) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33ae5298c7a99d31ba463d4ce7865a31ea672c88918f5338e2858c7a99c304f463d4cdf92e631ea66ec5ed18f5336e1118c7a99b3102463d4cd798f21d8c63d4cd598f20ea463d4cd391fe31ea668cc7b0b1a31e2667cc7b101a31e2666cc79093231ea665cc7b01a631e2664cc7b14ba31e2663cc7b0dea31e2662cc7b066e31e2661cc7b152231e2660cc7b055e0b4265fcc7b0ffa0b425a7cb4f18f532f663d82c318f132ee2528c7a997329a463d4cb78e0631ea65ac34718f532ce39d81fc9963294437380e4995f1b842be85cb0fba0a244a4816b11d62604241808098ff31fc0a04cad91060b7a655c00f19530ef42ac4c7198e217641934ca5990a160c47a8a550be22a1c63b4ca792ce1c042ca8ca30bee124c6538c71187232541ab84a3064e0ebc2ec82b50292060c6524ca786320fec1934ca58d6a3262651cc390c7a326a650cc3b193f1f340858c98993b18f461d8c9b908a32665bf8402992b31b45588ba9174e0a5c0d0874718e5325e5988c97165e2fe45fe8c950d09325e5fd8a6a992b323c3ad8271192729542f88a86992327b433c82c6991f28746478aef15e2263c293808f0999323e6358935020220f4047898f15ea149a646cc85191a160c52a85f111ea31dc5438271011e2ff42934c8d990a23d45968c8b97f21a12642c6ed0452322645e8271143a321c6448af115ea3212644cc8905de1f1c45e836304e229ac0478bcb0a4d322608084cd126a31ac577898f17862f142938a6b0d620d8c3e34c8795e62bdc642caa518d6263c641c83d1269320618c83fb092531fe244839d024a1f84554861301c227f407c892a98fb11542934c79942e31e263dc6a918f31f7c2364c7798ee2cac5fd8a6a98ef2fe43424c7588fe2e943f94c7388fe31643f94c71947e31be4e98c6d95620e1a635c73b0c1931a63a585a298cf23842d14c65834e168a631c9d70b4531862f085a298bf095c2d14c5d8b460b540eb4c5b8b4624840eb4c598b460f0c0eb4c578c0a1a4a62ac23d0d25314e3cb869298a310943494c4f80c61a4a626ca9d0d25312e5408820989322d44104c478a7a2082622c8311041310e25e882098831dbc4104c3f90421a1c2574c3d90420b142574c3b9042037c2574c39904229bc2574c379042227c2574c358b4607d40754c338b460f540754c318b4600540754c2f8b462b440754c2d904220ac1e04c2b904212dc1e04c29904203c41e04c279042249c1e04c2594621a4a611c3fd0d253086349803b05a1307e3498a7905a13076349834d05a1306e349825505a1306634987ad05a1305e349807905a130561e080ad1041304e1e08a3d104130461e086cf1041303e1e08317104130362a580ea981706040754c0987b603aa603c01d01d5301656c80ea980703ac532891c980303ac1a1891c97ff03ac11f891c97fb03ac213891c97f703ac032891c97f303ac54f891c97ef03ac41983c097eb03ac25f83c097e703ac07b83c097e303ac49683c097df1d643494bed87361a4a5f5c8f30d252fa61e0858101d52f9e1e081b701d52f961e089e701d52f8e1e0866d01d52f8649983c097bf16dc1e04bdd802e0f025edcad307812f661d583c097af240c1e04bd5878205440004bd38782260c0004bd1878217f40004bcf878208dc0004bcd87821e3c0004bcb878210740004bc9878201740004bc787822a540004bc587821cac0004bc387820dcc0004bc192ca075a5dfca7d03ad2ef638781d697770d4c0eb4bb9940e075a5dbc69903ad2ed616c81d69767209c0eb4bb1896a075a5d7c1d715ce168a5d6c1d70eee168a5d5c3b903ad2ea60eb82c90b452e9e0eb8a730b452e960eb88a50b452e8e23182d09743026c1684b9f8d7e0b425cec30105a12e6e42a82d0973328342574b978d3e12ba5cac2dd095d2e4e41684ae972312e42574b8f81e612ba5c6c929095d2e2e2d684ae9713072c2574b878d0612ba5c2c817095d2e0e257898d10412e06257860b10412dfe257846b10412df60eb814b12392dee0eb897f12392de60eb85f912392dde0eb823112392dd60c482d096e726ec1684b718c860b425b7c27b05a12db63e882d096d7117c1684b69944a0b425b3c6b905a12d9617f82d096c721341684b6185a201f43494b5f8d2e0b425aec2d105ae1a4a5adc2d109621a4a5acc2d10b4e1a4a5abc2d103b61a4a5aac2d115ca1a4a5a9c2d10eea1a4a5a8c2d101c61a4a5a7c48b05a12d362c8891c9697070c48e4b498cfa24725a3c2bb12392d1624e891c9687035c48e4b4194c2247259fc6fb12392cf6396891c967724743ea80ea9673247404c80ea966f247451480ea966b1af448e4b33923a214c0754b31923a045c0754b2f923a171c0754b2d923a0f9c0754b2b923a00a40754b29923a2ae40754b27923a23940754b25923a15dc0754b23923a148c0004b21923a055c0004b1f923a262c0004b1d923a18240004b1b85a20d6c3494b1993560b4258bc62d05a12c5613482d0962711241684b118002021448e4b0f8002284c48e4b0d80021a9448e4b0b80020b9448e4b098a9a0002583c63f00012c163e7800096070f740004b018042000257fc00112b60f0257ec0010bb60f0257dc21100012be600088ab07812bde000899b07812bd6000861907812bce000843d07812bc6000807707812bbe0008a030781) (ReplayFast.packedGroup 6 0x31746194e7b9a0626043614c3398662e943f983271aee39e61fd8297063139de67b8ae89ce715ac7394e7589ea11dc739c65b11ba31d2738cd57047538e65bf8e389cdf1f7408d4e6d8636001c5d54e6b927a1652734cb510c81399e72084930bee259a64ccc3b1bae3262732cd5d15d1398e56580ce9cc3163c0f14e5f8a7e20ba725cd6d1c95397665185949c971c4c7254e5b9ade1f9a72cc64d10b20982703ce0712cd395e2b08e559b421a02729c92b106a167a728c0b908fe31b43684e4f9a6e1d3c6e14e4d8f7a346a725c65f17cd392632684e50ea20a8c04080bd15761edc4758949139237ac0b585e305b6126c0648e3e9c8f32742ca4e4589ea1fcc721c8dd08ed39062b5829706320fec1934e2f89aa38bc31e4e2b9af618f426a83af0e02128c2ca8357127a38ac3e64e3f8a2630840a14dd18b623742652c1d3194937f66fe801e98e331c433a4dff9bfe0b026ebcdd70d6938f6193887f07f6201a639c56b18e5389671289589c77296c56583269c7330e42018967064e042c56587cd14b61e2a71bc2df1c6b179c3dd4e33877a178a5dfcd670ea62efc1034e3188e60f8c2184e2f864e259c716c3fb1c0d38ae62d847f064e259c32d878b09ea2b2c52d4e2991d6120a701ce030f71389e2ad88589c4b1fcc46e87ea97ef356c5fb4e23898e19441104e21877a1bf270fc4f518e711dc32d88dd18e5387615c86d69b87341c6e14e1b9aae1e52707ca0b1c1d38661de8a269af735ec1934e179af60c9a70ac80710fd384e187875a986730cc1934e118ab61392707cd071a7e23a46e14e0d90e61e826f7c7511bdd382e15c8a629c131e2c3e64e07892617da6d2cda513f93816695895e9c0721cc2fa4c7b9a9631ea63cca67154131ee22887c318f6053463c4e019abe084a6ffcadb1bfb0bdc6ebc1831bae31c415a4deb817a23ac6f589489bf71d443fb4df989120e741878de59bca194a6fbc751085237d632684e49be736fc37e4df1993624340204def85460202637c3fb18de02e26f6c9ef112537ae32689c909ca05ac3a88de705460b6c0404de98b1e1cca6f3ca7b1a321c326f2c06f1256057441a859f094d378e253815d00dd37861f181849867316c23f8c8192ce31b464085f697ef2fdc6168c3303b9377e08589f49bbb27f46edc7e101c2184c5544dd9908a16526ebc14912cd37561f183b29b87020c54b8dc30f71374e6b684d09ba31a2c652ca71049a1d042388ca49b9f2a944c74c779aea13b43f08aa90c2603844fe80f90f7608742f3862b098220d41db859f1036129c450815d086601bc0cc8653146e0c3c01b875b091229540a085f118ee26cc6438a6b150e09c46cf82de9b9b05ac04089c90906372e4a488ea9b9332fc6708dc795562e4430a4dc58b0a338430a4dc390e60cf26e0cd8d0ed136fe1de897c9b7b14540a34dbb97da07426dcc28d1b6f24ac0f38835122d36be6d78aef131e133464684ed0fc22aa430980e113fa03e44954db5975a10fa5f3c93916b20bca5f1cd07187630e41d987690676297c44c85dd19f62f8c5f38c229b672c4c6a183811b6306545a0828a9b5f31ac49a8101191a13b43f08aa90c2603844fe80f9125536b66428a6a9b5734140fc4da98fc224ac55480f90c2627f40704da79786149a6d2c0f91255368e6ae82db1302340c0b34da18792056c4c84c7d9ada19fc5464c8795f231f46434c778e3a103c2f88a550eb631da6cfcbc9179e323a6cec9ef03d9366e5f68c570992223a6c8cbed1856309c4fd8d9112f536664398a569b2f07e449d8a5f0f4215826cac3e308e5364e4f783c89b23295c4398ae29b1f163c2d74d8d90e6085a6c5c7a11322297c4f7893b079207e468886809b131bf41de800e9b0f0f3c28a800899272f4c5e78a6b15f2321c293845518ee26cc3ad8d850e392c9e5928b270d0a29ac3ad8c929b0b29542f84c85950e09c2652c5d3194a25440dc8c84994b32940e682711b072f1c5e68c8e993718f464d4d8188fe0c9c6368d7f86320fea6becd770fe535ee14b831907f6124c2fb89669af313d432d847e9aef2ac43a34c6d98da0682637cc6f015d35d647a8c84991325e46444d738e7627326b8c6c9061135be42e84e89adb04844a64d6b8ba208226b4c3f30061359e56087549acb0e644784d638afe06ca6b0c9e50cd5357e15387fa9abb12140614d5b94a21b9a6acc5090275355e20380489aab2a1438c4d5386ba22e26a8c54102e5353e4d7862e9a9b09b43e04d4b889e022a6a4c5b303e1351e56787609a8b0e9c47e4d4393da19e26a0c2b7101534fe2c48c789a7b06fc63c4d3b93d631e269cc67318f134de1598c789a6b201463c4d338e76188a698c73b04bd34be39d87b29a5b1cec2214d2b98f211a43494d2998f2028c3494c25984a31e2693c5cd18f134960168c789a472af463c4d21872a31e268fc8ed18f134760d78c789a370b9c63c4d1998f220dc63d4d1798f2130c63d4d1598f203ec63d4d1398f207bc63d4d1198f20f4463d4d0f98f2004463d4d0d98f21d7c63d4d0b98f20e9463d4d0998f223ec63d4d0798f21fa43494d05942231e2681c6a118f134061718c7899ff1cec4bb4cfd8e76103267dc73b0a360f0267cc78318f533de2088c7a99eb2a2463d4cf38e4231ea678c36718f533be63d803305a133b663d875705a1)) (q (ReplayFast.packedGroup 6 0x8744d4882f19da0bc42758ef70f3d3c2e6a786809e2b3c542e28ab71e153c5623f865b1aee1fcc4ed838d1e1720bc05c8d250d013c3e7878bd51d7a1eec02286e10afa172c050873517fe3c1c1ab834512ce31b418c8e2d121a01042ca8a6715421f744a488eb017a08744d489f51c721b4462f861b06760ecc6948f0b17aa3af410e89a91c7213d46948d770cb611fc2e28ab7105e02e469286809e171fcc4ed838d017220bc69286809e1f2f5475e87bb008a1b842be85cb01421cd45ff8f0706ae0d144b38c6d063238b448680410b2a299c55087dd129223ac05e8393051227d471c84f518be186c19d83ff0dde16f47878f091e163c545ea821d0c5638e427a8d2917f22cdc6cf827117a62f3c5d2847f1256196c41a856b0b3e2804253815d039a01bc6fc8c770ca60504342830f1daa1a9c6498f0d150e1c142878beb03f23c5c5938daa9e2f34040b588190206043c1f84f158fe635dc788865b174611fa787cbd51d7a1eec02286e10afa172c050873517fe3c1c1ab834512ce31b418c8e2d121a01042ca8a6715421f744a488eb017a0e4c14489f51c7213d461c8c9f0f16317c30d833b07fe1bbc2de8c2b184e3c3c5ea8ebd0f7601143708bff1e0e0d5c4b38c6d063238b42ca8a6715421f744a4839318be186c19d86ef1856309c7858e3f0f6d3c3e71e87f31e1e38fc3db4ed99856309c76c4e3d9aee3c4432d847f173a38f2789cc2d184e05ac6828d390a693c4623b8c2d184e35dc46e865b0ef611fc6778db519ae33dc0b58d050a693c3e10e862b1c7213d44b38c39193e1e2c6948bf9166e367c1388bd517a62f3c5d2847f064e24ac32d83fb106a15ac403859f140221fc253865902ba07340378df918ee194c0a08685061e3b543538c931e1a173c0178a870e0a02d42878beb03f2340440c4f0d907e27440174f0b97aa3af43dd80450dc215f42e580a10e6a2ffc7838357068a259c63683191c5a2434020859514ce2a843ee894911d602f410e862b051227d471c84f518be186c19d83ff0b7a34a45fc8b371b3e30b46138bd3179e1bcc460851708fe05ac32d8de71a0a15ac6bb8d6114021fcc49581cd1bf231dc0a086851daa1a9c55f883f03f22fac3824f099856309c3db8bef18a208aa783cbf917aa2e9c23f8ebd0f760114370857d0b96028439a8ba912561fcc7838d7713ea196c27a8e389e0f2ffc5fe8bfb11360d1455083570fba2cbc0e689490d0a23ac05e8c769e0b30ac6148d590ba93c0e6ae8c2d184e053c69c88ae9e031a8c1db4d7b97522e9c6bd4eff9a9626c270bcd47050d3bc65c08cbf199e3bc2701cced02462d941244ec59d8a380c1b44ca19ae215945c687429da710842684c9b97aa0b7c64d8137174e2ea43fb8ed3193a32843f98d771c2d3b4e7698750994b03e46524efd97da31440e883691df737b40f64eab94fe3aaa77cc7db1a2228ba77bc7e11552184c07089fd01f226a4670882e9deb2a1c31a4ef39d8a1ee4439869d067a2f6a778c913199a0794659856d05f13bbe52087af16bd3bb6035842d154a35ca59ec9930a5a0c6c23c8281113a09240368b43167a2cd2775c0931dd3185c2964ee78a5a185c44e4ee59a9618c2650ce8d193931ce1938bd505be2f1c64b8c730f7613d42f38acb017a296c4758ca1129227d43ee8ddd91362a8264bcc97125637740924ee38fba2522770cb4f049d31be63783269dbf1cec1134dcb817a1f746e54ca199421e2c4b34edd9ab230a4615831098e72e9c5d48c729db713fc66686da9db331444474ed7965a322c09287e11552184c07089fd01f224aa76ac04b0a8a05ec643840f14d5328e31e84d5075e036c1208193060a00ac334896d11061fdc16f875119463b4e27285950c9a1c042144ed18202133449a898f15de31aa6bdcd7b1d9f3a346be4c9b97aa30ec64c82df075e04dc3fb875109ca19342148701094616541ab8c3319353b363e4842a9d97179c1334ec9970232fc555815f148224fc3b58cb319a2244a64ac4f516ee2dec5d38ba9192a31cc36882cf017233d40ec4de39bc6194a5edcd55152e2f6c2ff4c8b94aa1d6c6454dc7969e371a763cb4f043633a41274ec59a0e1a740414e2d864e38b46514ec3973a0f940824ec1984a353c4884d7f992a35fc1934ebf843a18aa75ecbc91b5e073275dcc251a9e27da75cc071199e235a63acc5d18b631b614b8c6d1aee31d275bcd43027220fc4684ddd81f2377275acdd112553ace6b487249d6314541e74eaf8956344c4ff4ead9a9e33b45a28b4d0c1d3a866a78ced1d413aae3f284d09d5321ec34d81309d4f002415c81471d4b35b462882bf15193a8e6b68c51057e2a32750c93719c6183a6eacdd508e53a7e74a8d89192136761e48d9d192138366ae8c2d184e379c5538e0d042d3a766a18b670bd2065274dc9a9105d3a6614b86d09d2f30943404e95984e30a411c4e939a56132462b895e9d23066451b4e8f9a9e30944884df7877a2462656c3571bfe09040c98305005619a44b68cad0fee329c6fb4e8d98b2320623f8c81064d3a2e21587c9069136fe6df89189d13382c4674e559a9e309472a85609d0f353c612855f057e16645468e859b7a00226bac4ed1aea1a12741cca915bd395e6a78c250992395a740c61705a530ce4b385f71866124a73fc7f7026d39f61f180c09867) (ReplayFast.packedGroup 6 0x355420f4f999aaa08e27cbcd5500bd3e566a386c29f2735542ff4afd95fa132a7c8cd7115593e3e5c187b49f1b30540684f8b9a9609ba7c4cd4b02e93e1e6b8868e9f0b35c40734f839ac219ea7c0cd67157d3dfe6a381309efb351c1904f7b9ace081a7bccd670b9d3dde6b383f09eeb35740ec4f739ae20dfa7b8cd710e853dbe6aa809c9edb35542324f6b9aaa28b27b4cd5505053d9e66b88f89ecb35642484f639ada04127b0cd6d0b753d7e6b387529ebb359c0174f5b9a860a2a7accd550c913d5e6aa87d89eab35b44204f539702244a7a8cd4313953d3e57e88c49e9b2ce44824f4b9a8615727a4cd430c9d3d1e6a181949e8b2ebc43c4f439ab203327a0cd590ce13cfe6ac88029e7b341c0414f3b9aaa1e4279ccd6d00a13cde6a181d09e6b2ebc55a4f1b99da3c6a785cc251e15380e6a78e029e672db46e34c959aba325274acd551d293a5e6a78e969c970dd47254dc996da37226f3cd5d1bcd3abe6b88eae9df3351c77c4cb3997e32ca6daccef1b693ae66b88eb89db7351c76d4f319aba247c66885a497cf35b45f34db396ea36ca763cb630b0a3b1a64fcc9f08593cbe6ae8b7716f60ed465d85a49e5b30946918f0a9e5735b41b44f299ad22aaa793cd59149e269410686709e4b2d3c6738aaa9c3b05ac4e489489d272eb46158c271b363a4c70e848c9e47145432a4f2187d633f278fc9f908b53c766ae89f909b62ba278dcd4f00da0a3c3074f199ad2215a781cd031e05322e64385f117aa322c18781cc9b57352c4434b2797da3242650cd4b0a093c4e56f8c251e153276628897a993332641d78701094616541ab8c3319392ee656f8f11877a1fe278ac3ef05453c5e4a78b651d413c2641c8e3e9b4f14e44a487990fb9373e5fd8bfd19223a7c3b88af599f60f8c44c4ec591d235b462a8b811a763b12768c6b105de13347688af515e2373a768cda71da13a4640d88a108663a4271ec02b15ff0c1463ac1931c5f09046ffcdff01b60ebc717831918ea135457f863c9ba337444954c93875e128a76ac73518ef02846fcc5cb195b15f475ac6e1190b32142238eb4994705c4646cc8d194635ec6564aff9af60d5a646cc331945321602287bb080a32126d7cdaf0f76179c5e982de9c6b38d45e28c8c9b5f38d45e28dae9c6b2f440e64c859d7a0b7a5e7cbcf1c6a32125e7cbcf05bd320e6418bc3191b3b442768c8c990b320c5e18dae99072f340e64c6b990631aa76bcd771dae17c26bbcd77190a2bfc5788ef69aef2be464f8a6a9def2a946474ebd97aa3af264fcc9f1dee03ac4e283c09def3bdc48e88e701d53bde00089df0781327e64f8ef70002198c1e04ef7923a0e440754c9f81d6063c1e04f0f9a960c2c4d84e738cc20a644518e3996c62d3c4f48cdb0c293c1e6b48339112e215a716cd710599321e6cf827117a62f3c38e8a871366321c5354c6d92ce31b418c8e2d0b2a2f5475e87bb008a1b842be85cb01421cd45ff8c5f0c360cec7838357068a27d471c84f514ce2a843ee894911d602f47398f0f02ca0874315892b106a3c343f08aa90c26038448b8d4f076634a478589f719aa0a340f38b4f16c627a430a4f0f9e1e2f5475e87bb008a1b842be85cb01421cd45ff8f0706ae0d144fa8e3909ea39cc3bd83bf14ee0594129896718da0c64716859514ce2a843ee894911d602f410e89a90c56120c1c9828900ce1b4461c8c9f0f16317c30d833b045e10c41ff86ef0ee22fe45e48ed1191a367c1388bd3179e20bc77b8bd51d7a08744d4882f0c5638e427a89671872327c3c58bf917923b446468d9f04e22f4c5e78d770cb611fc49588350b3e129c0ae81cd00de13b46fc8c770ca60504342830f1daa324c543850f1c7a3c240138f169e1338e427a8d770cb611fc6768f0910723c545d187b69e1338e427a8d770cb611fc6168c271e122e8c7888bb9092e05ac7898de7017235846728ca09c7b35dc32d847f064e0fec4038ced185a309c43f8203173a3c5471e8bb9164e125c0b58f131bce02e46b0841b19ca15945258080964f30ac6138e3f0f6d3bde3f9832712560fec41a88070b3e129c0ae81cd00de13b46fc8c770ca60504342830f1daa324c543850f1dee24ac5ea8ebd135220bc47181ab1e2e21fa77bcef71c053c365e48ed1191a2f5427681cc9d6733d417e85649e2f02e478b8c091dee253c5b28d6d19da183c267870513f62d3c55582fb1d653c5e7898ef71e2e358419c88c9103214e449b8cb7121e0c8278bcd670ac13c566b180ff1b6a33dc0b54e739ce611da787cd2917fe317c30d833b0766259c5ea8ebd0f760114370857d0b96028439a8f0706ae0d144fa8e3909ea31b436883191c5a16545338aa10fba252447580bd043a26a448680411e1e3c546b1862b08ee2fe45e48ed1191a367c1388bd3179e3c5c5ea80bd043a18ac5e48ed1191a367c1388bd3179e15ac6bb8a7714021fcc49588350b3e129c0ae81cd00de13b46fc8c770ca61a141878c93150e143c7864f178cb611fc5d287f31256237441a825314ee167c253815d039a01bc2768df918ee194c3f08685061e2aa46498613150e038428789171e2e353c78589f71a461b8c692881903ce02e40818597012e3b6a78bc92b19de20bc1788b651dee01b2786c6a71e1a3c2c6918d25103202e4081809707e13c365ea8ebd017a))) (q (q (ReplayFast.packedGroup 6 0x2d3c55551259aca30c406251239aa625a2890cd5101e9386e5be8e1a9ce32df4738511f96ee358c2c5511d9aca2de44d6511b9a8a2c7c49251199a8a2c7c414511799da353c3cf511599da353c036511399da353c2175111969e2aaa887cb4f0c2944366768d4f0491442e6768d4f0c1d44266a78c250b31441e6a78c2513ed44166a68244a20735ac1ec51019aca30c41544be59a822f942b14dbb9a8636ea61acd63185e05da6abcc2b1aae30d440850ff9856355c61a82bc9ab7356c5918a74a1fb01ac293898f0e3a3fc2658cb23196134be6a88c271a5d34ce6a88c271a6534b66a88c271a5934c66a88c271a6143ee5b08a330aae1f5a87ccb610c3e191c3eb50f796c2270c3eb50f599ae22441164f3d9702056c4d38f3ca1e72e0428a86291e7943c65c083bd04ca3cf2877cb8110e61ee479e50ed970205bc79e4ca39256079c65186a30ee532964958ca503cd3c064958ca31e01384e0e68e130d0935d66ba81cc9d233a440e650eb839a0c3c1ce4dd1839a13b42c14e63864e398c43f4e799cf20c9a73fc32707460cd2649c403008221144864dd788060d5c6eb8c92995b100c0208dd70ecd37666ec84029bbf377c2014c7786ae14e463b8a6700cd37f61ab80411bfa128a717c35709aa324a63ccc7906ad3b5676a834506ad389e0b582611c5e389a6fccdf9051205aa708c16b1c5e384263acc750d8a0982737c2611cde32b257fc2df0f6e2bfc1f78e7e9c7b0b7c0408e3d13c204da765c2df105e3b2c6e84dfb85be37ec09b50e98d0a04943ad50e7806e1a12872c47f0172196c4364e259c4a11fa721c0b90fe6390c4364e999d3202e26ffcdff0c0e14e2871c7990a713c563db808115fe3c52870c7b70102321455d8482a1bf1edc55d80bc9d6b3ad41c987b69c5302047148c8498e3259c43f8c710bed38267048966a1bb259c0298094a1b7010426a87669cbf010449e890c991b323472f4b5f8f9218745af4cb38f92135c65950d98f92111286bc7c908b143563e4804ea1a71f2454d50d18f92228a669c61707a6334a867c617021a32ca866c61704a1432e30b8a8ea193185c34650c78c2e1cc2862c61706bd430e30b829ea183185c12e4f3582b6044479a4c5f82b622b462f4e4d82b63932611c15b09ee308a85fc15b15d5310628a81eb188142f628a812b18452bf628a8a1b15f933ee28a880f19f542ee28a8106a173145432550b78a2a241a85ac515007942ce28a836ca16314543d150af8a2a121a856c515091942ae1de83cd1881346e1de80871a3542a61de86af15f9429e1de80d519f542961de8382a1470ef414250a1877a240284fc3bd104942761de82a0a1370ef4063509981ba0be4659509781ba29b284ac0dd0e11424e06e81aca12303741214bab9466248c5d5508f9466267c5af4db5946614dc6da508d946609d2845ca3302c142265198706a10f28cc1a550858b5609ac68d50838b5621bc6114fbf8b561e247df50818b56070467d507f8b560aaa83ec5ab13c541ee1f180251e6941e61f1861b18bd41de1f1883b15f941d61f18568a0e70f8c0da507187c603ba837c3e313e141b61f18524a0d70f8c2404f8f8db218947c74b358db20a0459a4f4f8db20dac7a750698db222da833c6d91485419636c83a0a0c71b644c350618db21b7a82fc6d90881417636c881ca0b71b642a150598db2170a82bc61f078a2eaa82ac61f0026334a829c61f0c8a2cd257dc61f0da62bea828c61f04b636d2827c61f127e32ca826c61f1599412e30f8822a093187c16550478c3e1c8a822c61f02a9410e30f8a0ea0832064156832ea07f2064244850e9913206452a8c889deb29ac382840f02f53b4653587051dea3b4281ec873133a317a81dc873001a310281cc873142a346a81bc8730bba308a81ac8730df233ea819c873117540c643984b2a05f21cc0e2502d90e61c427a2c29d1e8940ae5768f44a05322c46da5027934236d2812c1691b69408e3bd8db4a043077c5d5501f8b522eaa80ec3551f1d406e0f98cd2a03309645af50178a622d7a7a6c0191e9940564cc8f4ca02726fc59a5011831a2cd2807c5551669403602a8f4ea01710ec7a75009908e32ca803c0751965401626e8f34a0070d3c62f50018a66317a7ffc44b1a353ff64ae8c229ff70bb457e4ff983f627d27fbc8eb01793fd6092839c9fe712240a04c6b8a8a31aa7f8c9b318d711546354ec99a861bf424d800f0b393a7e6aa8e9e9de33bc47644e579ace395a706cd671c193ace6b385609b23350c6c84f1d99ea3c72754cd471d5135c66b88eb29b63350c6d84ec39ada3b0a6aecd67154d39ee6a38e7a9cef357473b4fef9abe13e27f6cd5f10e13fae6af85de9fd335740014fe79ada2a327f2cd6d0f0d3f8e6b687249fc335b420a4fdf9ace0df26accd5906213f766ac84ee9fb735644324fd99ab2254a7ebcd4714913f566b484e29fa7350c4fd4fd19a861a227e7cd4312293f365b089889f9735a43604fc99ad20c0a7e3cd610aa13f166b089b89f87358413c4fc19ac2061a7dfcb3911853ef66a188d09f77352c4b84fb99a9617aa7dbcd4710f53ed66b885649f67357429a4fb19a5207e27d7cd5d115d3eb66ae81669f5735741a84fa99ace1cfa7d3cd6711a93e966a384669f47351c04f4fa19ace15827cfcd67154d3e766af81129f37) (ReplayFast.packedGroup 6 0x356a900ce651fd212a47e151ff995244d28fbc5b505b63e646f3887d17ed37365fc8d74990b3214005859b1b9932be6578c84a3d32f3c71b8ed71d9647a48eb8daf1b5a3bdc8ba91f71b4a376a8fbd1f71626133c4a78139222647c41a451f797f235d2669d0c31efe334c1dd91f6a3fb338488751fb9c7638228fccee31cde04cc71451f787d244828facecd23e7443c3f68fbca3e33b347de51ef99ee46fa8f6ce1d1c5147ae3538f76a3c7338c7bf51e99b5e47a40ac834921a23b348f151e9a3d236146d28ddb17f2253c87451e9a22645c46d28ddaa3cf3ef43f691e599c2443a8f1cda51bb636145fc90e91ba245c467081391f7a2cac5e38c7f20b23b5c5a98b131fe2253c1fb820117163b828f0c1bb221d477e5f7914aa2e336142679170a3bb37d47fb90df23b6409c70e51db9bea3fdc86f800b1c3947660dd900aa3af2bcc57b8aa521f93b565ff8ed4a3ab2a643898f54a39f29dc5d186f30a8e408c6679114a04f2c6465d900699331c0464c8d7b1c8d472e7fb8ee30852438c6fa8e1d1cb2437c6f789f9041a098c7ab51c79dc639bc75a820d1c51474e83d8c7388623e9a60fcc0717f2318460f8c2f182a303c5e38c3b1a4a3c2c3b48adf1cc240cc81e9039213a32a47888d390abe47346398c61185e34947858769207a157c56f8f1117f245d46c28bd51072474c6bd8e071c82059438591c723a6381c7208c5118e234946308c2f1e161da481e8c15180e307c607903919ae2d846b191c91d19471e8e191c71dc63fdc71b8da51bb6472c8744c73a29e30d415f8c7306723e94898822512ae4012639cd2518c2301c5fc8d2917fe30546078c1118262f1c61d883918e634946308c2117fe2f1c61d88391e1600243b48eb11b7a42bc7e6903d057e3c82639cf0b00121da47308dbd216242cc7e6903d20720afc2af864117ca25d47f187a92009474e41c8c5118c230bc6928f0b0ed240f42af8adf1e222fe48d691af22ea36145ea8e47236a474c61791ad235e38ec7238d2518c23c2c3b4903d15be3c442af8c7302ca1c2c72391cd193618ac81391731bb6473c6db502797f22f5463c8ee31fee38dc8ba8d851b4a376c8e590e898e731846178d251e161da481e855f182a301c60f8c0f2072335c56f8f1117f22d846b191751b0a2f542b58c731af231e41f28ee3204a409c7fb90d1218a38dc6d28ddb239643a28e9ce151c8235fc0b2870b18f23b8c7fb8e371b4a376c8e590e8a3a3029c7e951cf98e6059471c51cd982a30440948ca0a3930f9481151cb97aa31e47718ff71c6e305460891cb1ade255c0948c77194a078442f91c8a397328471c8ca4a39327a463d4e758ad639d28e3d1ad236a470c6bd8c789e4332447908fe2a38b2fe46c291b91b4a40fc6ed810321d1470e61d91c196fe32b28dfcfe91cee12a46ad51bba376468a8dece071c8246ee0b28e38a3733fd48dbcda51bb545d65e38d7722ea2bcc57b90fca36b30ec31e91b396fe324a8d8ce8d1c0e009c63751af9876469a8d6cbc71bba3b547718c9720533fdc6f251a79c12469a84bca770ad6425c6bc8e99004e33c481451ab801e32a43b8906b1a022fe48b7ce1722de46428d4cc3b234a469e5bf8ddea34b38248d1d1671c75468686f919f95323aaa8ced17d16622cbc8ce919b22e946765979192a33740fc5fc90e6a33334fc03f85b51f59465e5be8b7722da437a8cacb7716f23dec3bf8f78a32732245fc8e12a2e72cc4597917317f245d46ba4de5843a38dc3158de522d546466808f94a31f321c8ba903aa31b385473c9181a30236028c5c62b1bc946268be8b2f21ce322481f8e13190e461e6f18dfb22f146165d48ba723073a64728918198b235f28bacbd122e945fe6468e531bc62cbc6c291731bb6369474d8c9b17972fe47094ed19da22f2c382871d02f52f2e5e28bcb191d45f678088631d22378c8bdcc9b22f318ac7295177a1ce40fa8bacdad1b0545ce6c28b2f22e32fe4874516f949a44c28b6c17f16ba26da8b5cb2f191545a65998b31193e1e741238d72a2cf2ea45d3856b1c3d45968b28b2f17f2384a8b2cb311b0a458e5fe8bfb1b5a3bda8b0c863165e439c7f98b311da23bd46c28d831c25457e5f68c909b2f2cdc6948d9698d701ac293898f14d61c14156888d0efa31aa6e1cb811aaa370a6c5cd4f184a362a6b9caa500d635ca8aec6371a862dc47508e8b11a13bce62a8b811de539566b38e549c9f35545c08e4e9c1f2e046268e0e9fe301ac293898f14d6103c7f8515b80d6149c4c78705009631aa8accced1a9e0fd43074eab9ada2e7c7554e879ada3a1a63ecc4f18f938165d6815b148a38127b3c15b07f23d9a7e6c51506823f328abc3bd15923d9a7d8cb370b560bd47d84f8d87c612547c64f5399861b6402c87269983330430f876b1ea54556661861f08321c9a8a9cbad10e613ec702515190e61d747b3514f90e614847e6514d90e620247c6514b966e21cc49d8fb0a29333040ea8f52a28f330c1198726a28b2eb418e8e04a2872eb40588e04a2832eb436b8e04a27f083c7b3513d8dfe3f3289dc6771f1944e659b85bd1f6144de59b88431f6144d659b81091f6144ce59b84d31f6135c66758d709b8b2d3c5b58dc497e72fcc6a28328a2632fcc6a28134a25f35bc14a512d9ade067a895cb4f086944a65a787a4a24f)) (q (ReplayFast.packedGroup 6 0x4b465ff92d0a5af45ac5ff8c78a5ab3af46438e9b22fe08747fb8ee317fe31e2951d2892546394a969d28717aa3fcc8758bff17f2378c87392d1965e4a92967cce71efd4b3620d8e1ca57f397470392bf1c814b2e6749110a593442462b8009215a08aa5dccbb91f714b1e6688f7ca5774aec7bf52b99dc639747038e41140239e46198ca725714b165968b2b04a64a1c5628bd317924b0463592c3996a489658c9224a583072476d52bf96ce094c3d58bd317923d247ad8edb161a17a45898b1f1fe14af69188c8aa57733ac63752b9a5721a9c2628d7d21c63a3439486f318de2adc7af52b99cba381c7208a011866329c2148e791ef63e0437985171d1a38746be85fb13b631ba95bc51d1e554ad676d8b132567072412352b1a06a378a957c41b0aa6146470e90e318de32dc4878ceb1ef94ab66be86f31d194aae7718e5d1c0e390453b82531866329c2148e79250e2b1428c8553083631bc8718e1d19ca4a9c5b88d9f1fe6410487392a9921e32dc7be52a799ca3c6c88a8d7d004e3a32952cc791ca64a8e77192a30c5530be38084291bea3fdc7718c79251246cc4e88a390e8a30bc72c52a39fee0872950cded1fcd4a5e6148c2717924a5a94fc6ef1b2a3f6a618cd990f4130be91491a7185230ac6178c3124da49e470a86ef0cfe36546ac529785624a5c064529d9c423e4a917cbff194e10a46168c271dc6387491790e2a5370fac7c95299833a385294bd07f1c4233fc7cc52959856309c71f8eb4a5271eac5b88b1502723ef2948cccd200d4a3e4ba8c6ca4f330ac6139278a51b29dc6438bd521d6322c78b903ea517481c88a52899af630cc63c528797aa3c04748528598f23b8a941c67f1fb94a062ba83e5128a460a7a5c7931ec53d267a48b571e9549fe91491a71c82468c7038e531cba18ac10e8ff71dc631e462d8c5d1ce949f65cf8dd2a4f73a8c86f52799c7e437a93bc49724eb33dc81152739746408a938cce702ca2d8c6e3526f996a091a936cc5d18b639e49348d80a4d7394474c9269974a35f2933cb631e49498e5b2894f222549966be8d78a4c33af46438bd522d643ac645903f24c245ac65384291bea358475e810f1446025c93292631bde08745b28e9aa4cb48a48d38ebd185a309c9328ebd1c0e390453b92671c0e39040b28ca7085237d46148c2d184e3fdc6f78e1d1bce258c7058f931ad23c92933c21d1e2e3a6a932ce5d18f248cc9028e3b1dc6379c7fb8963043a382c74d8ce324b649746b48f24a4c346cc91c8e0718f239047718a771fee087478b8e9aa4c7329c2148ebd185a309c9318e5d1c0e31bc930925d067a36346f38e1d1fee08745b28e9aa4c745ac75e8c791dc63fdc10e8b651d3549861f58b6f18e1497e6158c2718a2223a92ecc29184e3e4a92dc1651dd2494444e9114a4b32e7c3c98dd2a4af04e47a452559ca618ac10e8ff71dc631e45bc8b771eb9494e91491a72346372a926d229234e38ec5b88c8b249a04e44a7925122260d247668f48a4a315ac2e2838d1c3d493e7038e4114ee1eac6bd8b71190e36145ea924d1c26378c729862b043a3fdc7718c792492444c4ec8f48a49b1eac5b881391e91492672e92491c0d492e6e58a7716ca2ffc4a78e53222618ac10e8ff71dc631e472e92391c0e49262e2838d1d9e39e2923cbff194e10a46fa8bf917aa087486f8f01162a3a447c690e69b972ffc7208e071ca639743158c791b960872922cbd517f2321c6c28e131ca6378a921cb2d16562f4c5e48db31fe2087c7a452419856309c628888e9b3f2f4c6cf8bc9247f3bd45798af715f2456a91ec00b204d48ee8758e531bc548be9178de6a47330e48e0523797aa321c81f8d9f1e023a44562904117a62fe48738b2b1dea381c72087ab246e2d5c09c8f489d2b382c8578bc919fe3a5291bce071c821eac7c6523597fe329c2148df517f2321c5ea8e5d236648d491491a71c762ffc65384291bea2fe46b08ebd17aa30b46138de7246e37948c48ff71566025c7719185245e438a91bcd61184e30b46f38bff190e2f5463c8ee31fee08743158e531bc643ac6458ff3207e2acc04b8c77245e367c5958bd31dea48a48d38e3b1d3215ac3d59230a46b48cc0879189207e31e48758ee31bc63fdc75f8e52a467329c2148ebd1bf23874814d02918f148be69c922ea4632d9c09c8f489f1b2d9c09c8f50a45f0ffc09790bf1c6613f46948bd31a4a48bc18a895718da451460e8f8ca45f349471651b38c7a48a461c91b2a45b2dbc23e8f60a457321c5ea8de321d62dbc23e8f25207d48a675e8ddd1daa3b8c8145227985a309c69e8fb2a44b166c8034f8da10a330c7c65223a2962b8c7e751a79872469a910cb7f1bb1487e7eb90c311393e766168c291f394876746863c963b35ec31e4b2396462c747f4521b958e3e2290cc55f2211485e5fe8bfb19f5458e81f9162a33f18f47038e41123631346388b69233d485666a8d231a3e40d46518b6524270fd488652119fc631c281acc8d1ca538d66338fde99073c346418e35206936fe7c28dbf1e553dc667a8f70a41f483c8ba8d8517f243a2907cbf91ae948363808b7f1bae3764619863ca4170efc48d91d50e262e7475c8e8d066235f2904c67f1fcd481e47182031d9d48167148ee317fe31e2901cb1315ae36c2900ce651fd24804254836f20ba) (q (ReplayFast.packedGroup 6 0x4c32917ce950c223e82945cb7325154abe6b092aea61b3a5498652c5a50e2fe46cf8ff321ce39746198ca70852381c72092c51ac2212c1f0845d1c3a31bc68280ff245d4c8632f874d1d9d4c7e72e8e071c82246c7b18b8b1ec14c76746849720454c6e2b98f62a6333404796876922963084730852b076641cc0048dbd17f23acc7ef8e871fce0dc433f9124a46339046b182eb01fe360470e8ba324e94c5e72e923925e6381c72087ab262e2c5498a8c7116ea06747ad53179cba394c315821d1c0e39e49438ac51b3e410468093171a024c3c9438bf91b3e3fcc8738b2d16563974729862b043a3fdc7718c33194e10a46fa8e071c8203a45628bd3179248c45b28e5d1c0e390453b894f19c2442a918d0351e5a00246de8eb31ac2225c1b882351bde438c70e89f923ba48c4635820d0a7639647b6867f1ad23f8a98bcc71240e40d497b8bef1072452c3b48f2ca62b2c545fc8e5d1c0e39043d59287190e4c5472e8e071c821eac58a8b6726263ef298ad03f25f6439a989cb671cba394c315821d1fee381c7208a771866329c2148c29185635044ec8875110a396433f8fdd0336273c7308ded1e5a3f9c81a8b6119da4c468858ccb202d4bde72e8c71250e2fe46cf8ff321ce2cb45958ff71dc630cc65384291bea3cb4730852b25ee358444b8371046a37bc8718e1d0fca4c2a97bd28717f2367c7f990e7165a2cac7fb8ee31c0e390440f8c33194e10a45628bd317923e847d382eb01fe35948ee8c6d18d625d4112832b1cb2438c4aa87930e2a3d92985c9f924614c3e5f7883924824c068569132a463381c72080e91866329c2149287158a2f4c5e491dd1ed214ec6354eb39e5a39842958adf1952002485990b11a464a1c5fc8d9f1fe6439c5968b2b1a023fdc7718c33194e10a47038e41158a2f4c5e48eb31f4a3e9c17580ff1a8a31b48ee82bf0abe3a1c4ba822518d6306c72c8be521c60cac32087151a92402a97ac26313f23da297fc95721c54bce72e8c33194e10a46fa8e071c8229dc3d58c871b0a3af45ea8c2b184e378c8758ff317f2367c70992f325fe498c5b3813925ea351c91892b51ac24c046388381261e20e471f82b11b324a5c73087a11bde4c2c97b530f9d7a437c870821d1d2a4c3474d52f597aa378c8758ff31b3e397497992ff1c0e390453b8c871b0a2fe470992631856309c81f8d0125ea2f546f190eb1fe6367c5b38c871b0a2fe47098b2d165639746198ca7085237d47038e4102ca1eac75e92fd21be087474d8f2d1a46002456f90af1c1632a476f8c6f25f633a45899305221d4bd663892f517de20e47d882b11e114c36004861126173e84984d10705d64c1e2af8c6ca60b06ec12352f39bc62f546438d8517f2384c8758ff31b3e39747038e4102ca1eac9798d47251a4bfc9188b6702724ad49808c7107ae499a979cde317aa321c6c28bf91c2643ac7f98d9f1cba381c73c8c2b184e40fc68092f3260a2f546f190eb1fe6367c9798c87207e4acc5ea8de321d63fcc6cf8c871b0a2fe4709813916ce2cb45958e5d1866329c2148df51c0e39040b287ab1d7a437c10e93071bc62f546438d8517f2384c72e8e071c8229dc4a78ce122154c1e74d8f2d1a46002456f90af1c1632a47de8b13048e06ec8948edf221e195c637530598e2481c97a8bef10723ec41588f08986330c47d053019866329c2148df51c0e39040b28f0d1bb63af497e90df043a18ac74d93012607441c71c8db8a6033ad46b08d471bea00247308e950a5643847d0884b01fe387297fcde317aa321c6c28bf91c26381c72087ab162a4bea97ec83917de314492082b10ffe3ec46f68d191d46381463652fb96ce4be609c8fbca5ef087474d52f59866329c2148df51d7a437c75a821d1d363cb4730852b25ea0e0405490e11cb2225c94d52f596ce381c72087ab24ad4a6e7d38fa112ea0bac6364edf9852309c5e4833923224a6c76f52f39cba2c546438bd51bc636145fc8e131c0e39043d58b6702723ef2959cc8717aa43ac81f8d0117de20e47d882b124bd316e729862b043a3fdc7718c7918b6317495952f18aea0f94767528b99c64a2a977cbff20512d262b38f8116923b6a959c57507ca4992967cb2d16564b3c76d8cb525654b1e5968b2b04a64b049618246a31b48a48d3838d10a217148c6526da4da4a925accb2d16564b041238cb523c5445e875903ea0531c042148ebd1cde39648144b4d990e4a1c5fc8de325a2439c81f927124a54bb66438bd521d640fc6718c8b22d64bb45a69115222e3e045ac84eb168e047c363885b1cda430c37992c71b694bb60ac90890d8e3e047af86a725d71bcc73652e9985230ac0539282969b321c5ea90eb191640fc5a68ce3222d4b9e5b28ce322294b965f68c2b184e3272971c2e90f263e0476185751d9d4ab67c08f5f0d4e4ab2970d2a1139d4b7e5b39229234e321c5ea90eb19164b5c81f81391dc63ad494a87ff1bda4ad47208e07236628e43a28e6f1c2a314433f8fe6a56b2cb459587ab04a64ad47de52c9a452469c7868ddb190e2f546158c2721d6322c96b92bd207e3b8c3d5806921223fdc75a856b2186029476d821d1692165c3158f7b1f0236dc6dc8e3b176a34749648d78a5bb321c5ea90eb191640fc5958b2d0272253c78b889d22ba430c95a52db98a2482296cc5171cc9) (ReplayFast.packedGroup 6 0x18ac7298de321d6384c92193171d3640fc9a18d61259d4d0e5f58e5d1c0e39041298c33194e10a498e80ff1c3a4a7465b8c6f19d60bf47bf529d9852309c84d8d2507d64a74789533f973e39747038e4112362da48ea5341946a11348154b1199ea2e7c24b916d8e9a408a8bbc38918ca42f468b8e2ca51739747038e4114ee39e49438c8725163d648bb52c59ac23fdc72e8c33194e10a46fa8e071c820b3c53b8e7916ca4b9c67192a71e3631bc6be878d0a323a3470e8def176a32dc4fc8e769647365c7d08d19049637dc716533ba4724bcc72e932b1ca618ac10e8ff717d62fe46198ca7085237d47038e4101d24a1c64392ab1cb24cec72e8e530c5608747fb8c33194e10a45f59239255639647718df51c0e390407492af1bde08345918d6106720dc411a8c6f21c6387413189f925892c8e72e8e530c5608747fb8c33194e10a45f59239255639646fa92af1bde08346808e071c820b3c25680e91b2e358c17580ff246231b46c08e1d17620afc5d189f9164645b422d8b1116ae2c641238a4f134a4d0472e8e530c5608747fb8ee31c0e3904167881f14ee39e46198ca7254e31bc99f8ccd19b2399465181a50e7204a4871822523a54cfe88591591a9a06a46518f65025235948e95341a06a3cb40048e611b7a14ac7f18fa71ad208948e5533ba07e439c99d90352682358499e82eb01fe31b470e82bf0abe441c0048eb11b7a32447f1872f1ad24cfa9a0cff71cba30cc653842917d64aac72c80bf165a2cac7718e071c824c7417580ff18da157c8838e610a563e9c11291dd21c6091c38a83c723b14cfe6f7820d13f23daa99ecbeb17f24c9c6c58ac306663f7c26f9125057e157c7f191071ad200243b48eb122963244682872f23954cee72e8e071c8229dc5b2894f19c2442a99ccfe3266b0bec7e953379cba381c7208165007e499a995d32b25e64cdc6438bd51bc643ac98a903ea66f39746388b9f17d648e47038e41123630ac6138d01266e20e46cb8fb106720ac46378d9b1b021d34678902303ee2dbc99a53379cba31c46808bf917aa321c6c28de31c262fac6948e071c8229dc0b28e791e1a376c75e8c391eb24cc410e862b1d36348c79680090ed22b7c7308eb122963c442958c911fa60bac26c83890b7e31b47e690bd1c7234246db8dab194208149995335816e3d82999cc651f4d4cc65f58e5d1866329c2148df517aa2f248d08def112e4cbe1b08dcea34339746388b691866329c2148df51c0e390448d91a0a65b246c0b28dd3053644a27acd20724c54cae98a923925e62f546f190eb17d639746198ca7085237d464392b3207e490c9579317043a3fdc6f78bf917aa321c6c28de31c2639746198ca708522fac91c92ab1cb202fc7718e071c82207c074820d265635841b8823521c63874044826313f23d945c58f58a65739746198ca708522fac91c92ab1cb208345fc8bd5190e36146f18e13017e3b8c6808b2d1656381c72084ad01d2365c6b182eb01fe48c46368d811c3a2e8c4fc845b1632091c4d2932b09b64b12995cbaf1ada48e472e8e0718de1aec693827f20c627e47038e41095a30cc653916d1c3626949958de91f4a35148ec532b8a560ccc7d38d65044a4cac0d290e2a657381c72080e9103e3d647b28d691ad627cc908531d9b163e8284dcbc91a4a3c2c789800921363ac467e8c90a62b39747038e4102ca339c5b18dc6a637341407f8d96a62f2fac9578d011cba381c72081651e1a376c75e8c3d187218ac74d8d231e5a00243b48adf1d6236f485c914b1e2237dc7e982eb09b20bec2df8c6d1fc638e47838f191b6e04a46508d0d1c594abe44b83611d3d4b162008f58a5574ba4053819b1b1e3f4a921cbf917aa321c6c28de31c2639747038e4114ee2d944a78ce122154bce91c92f3248648e495592f3258a2c546a38e5d1ca618ac10e8ff71866329c2148df51c0e390412987ab16ce4abc6f79317024e396474a8d610a32106c6378e1d19d632dc7bf531796ce39747038e410f563d6a955d2ab1cba381c91c92f3262e39043d5931b250e2b1498a930f1b3e3404820531b98e24c6c5cf8bef1cba381c6198ca70852394c315821d1fee48c45fc8e4114ee39e49438ac51fe641048738d0122963ec43b484fd1e5a40d45b992a7222a444c6378ccf09d63c0c6be931d1c394c6e6cf8b1516ea06747ad52aba62e48e49798e5d1c0e390448d87ab25562c5498a8b6718e206745cf931b1ea14aae72e8e071866329c2148e530c5608747fb923117f2390453b9287158a367c7f9904121ce4854931903526324bda921ce5d1866329c2148df51ca618ac10e90df1856309c5f78839248638fc1588e611f62344472e8e071c8229dc73c92fd18e24a2c7859034a4874a1c56293232082367c5b38bf9190e40fc8738e5d1866329c2148df51ca618ac10e90df10722fbc7fb8e071c821eac6158c2725fa31c49218def245e38fc6b082b1255639847d890351a223c2a994c33918dd37ce6f98f92a64f39847d893259a223c2a921c38124854c8e72e8c33194e10a46fa8e530c56087486f883917de30ac6138d01226642b4784529ba21627647de4e959d2a184494d52af962a0a4c7ad52c59cba4a1c5fc8d9f1fe6439c6a38e530c5608747fb8ee31866329c2148df51c0e390453b82531e2e40d49628def255e))))) (q (q (q (ReplayFast.packedGroup 6 0x4aec5f58c33194e10a46fa8e071c8228040b28f0d1bb62f249558e5905d23dec6e08e1d1a0a4a2c4b184fd1d6236f48578de919223f8c1f58def19fa0e2c71c8d271f4a438c0218db6a62b31b46be8bbf262a321c51185c1207e3874680928b011a4afa98acdef1b9e4c541b0903ea55b31bc9908e8d1afa276c9564fcd9a0a286495f928aa56f4aac72c52ada55a358404b86b7207e37bc1b08dcea497381489b52bf9f6213f295ccff71dc64bcc72e8c33194e10a46fa8e071c8228046438d6125723dec6f784c5258e438c02d903e9b832fac6438bd5179217040878def265f4cbc81f5273a5e639747038e791c822d94924931326a6048c6678d7d1d1a1bcc93952bb9cba4bcc9a88c711c464aec9798e5d1c0e39045008e79250e2fe46e08d61257e37046b08e5d1bc6492c81a8e530c5608749798c33194e10a46fa8e071c82280473c8d251e1600247308dbd256e37046b08e5d1bc62fe4729862b043a3fdc77192f31866329c2148df51c0e390450092870de63f342fd89bd1bde438c8e784751b3e3dec7f984c521cd4ade7468d811afa313c69a91431ac62efc23a92b71bdd4afe63793211d1a35f44ed92bf13a223046cf91eb248d4afe6b08e5d1bc6394c315821d1fee3b8c9798e071c8228046198ca7085239e49438c871ebe3e04956851701fa439c70e90e31fe6062c6cf92bf207d3ebe9798e5d1866329c2148df51c0e39045008e79185a309c7818c6f26423a346c08d7d1a7a3ebc6b08981177e11d46f75353a5e639747038e4114ee2d949249114a6a339747038e41123639e432c92f116d22e7c54c8f62a69f364c89b534d88a631b28bbc2e91ef54c4e9798e5d1c0e390453b92492225491e8738ff29b8339746f1924b206a2fe4729862b043a3fdc9798e071c821eac6438dc11cba378c92590351ca618ac10e8ff725e630cc65384291bea381c7208a011cf23494785876915be36346fb928b1c3a3f3428b8e8d1b0235f469a8f8507d637bc23a85c1177d37066378dc11b3e2c545b389d1248e3d44989903f012e4afa6e0d2f31cba381c73c8e4126423a346be89db1b02313c5008c33194e10a49438ac51fe6370487388c10bae47ac72c80970cfe41047f38e851e5937069798e5d1c0e39e472093211d1a35f44ed8a011866329c2149287158a30b46138ff321ce1a9c9568f5d012e250c6b190411c3a3cb46e08de6a6431bcc5d18ab726413f3672e8de3249640d46928f0b0ed240cc0048dbd25e6359c7038e4102ca4a1c5628bad18da0afc8e78d9f186a3a1c7f18c211ad2452c680926720814a2e6168c271a0a34e47d751cfa5e639747038e410f562c545b389d11eb5492e5fc92f31ace39747038e4114ee39e46bd928724962d9492490e722263fcc0918d9f1afa473c74652bba5e639747038e410f562f548758ff31b3e322c58a89d11f194c866789022a2db33c48b651179bc6445a99fce5d1c0e39e4990933ea3a7363c2954c319856309c6188e3ea67b08d470e52a796ca4a9a979cb3725e54b167818c6ea3972694123518b843a462c875533ba1d638746f18ff71d7f3afc72953319c7236da995c991189e34d470252438666066c72e8c330cfe31f476e897520054bce979923924864bcc91c932b266239749958e530c5608747fb92f317d648e46198ca7085237d47038e41059e03a497e933b2556472c6b092c5206a4cf46b182eb01fe31b46c08e1d057e157c65b8e77220e27e40048def1d6236f4648872f1fc5472e9798beb2472397497e92ab26764cac729862b043a3fdc7718e071c8203a41298c33194e10a48e58e5d2472394c315821d1fee3b8c5f58c33194e10a47038e4114ee094c73c8b6519c64a9c78d910b22b231bc6be8d4d19460afc690812923a608948718b2301fe387465b88df23c5472e81a931d05d603fc6368e1d057e157c65b9107001239846de852b1fc63e9c6b482252396438c1f588df25754cc67118e5d18e22e7c729862b043a3fdc5fc8c33194e10a46fa8e071c82246c73c91a116d237bc998928b206a3f3420d85191c3a31bc5888e8d1afa197c8ea4fcd9cba31c45f58d291866329c2148e0718724c74175923118da36043a6855f18de441c692800915be39847588fcd1bee14ac7e991771f4d490e5f58bf91cba30cc65384291bea30ac613924318e24d3472993230c564a2c10e90352686437a9a6ce5d248631c45f58bf91c0e390453b82531cf2321c6c28f0d1bb62f546158c271bc643ac7098f59269a20e478482b10dde36646c7907d1f624c9c83987a11fa6344465e8d0b1a0232347d08fdf014e13642df903f1ac2137c8928c651d52328466e8db6a69b39747038e791c8229dc9218c7117f22f546438d851bc6384c7ac90eb1866329c2148df502ca3af486f8eb5043a3a6c9a6934f1ac23ad47718c33194e381c7208253190e0ce4464903f21c6243c76d534f98de4d3c5b4889721c2292c965534fa66e40fa9a6ce5d18e22fac6948c33194e10a47038e4118724c746b182eb01fe31b46c08e1d0abe2e7467b91072046002456f8e610e9a3ac47e68df70a5631bc7e98fa71a4a45da9a5c8d31f4e3684883534998423f9a9a3cb6519c24d168f280b322154d0e41c8f09262f4c9c158524397f239746198ca7085237d47038e4104a6321c6c28ebd17aa4bf486f8eb5043a) (ReplayFast.packedGroup 6 0x2da49798e071cf24bc47208c33194e10a4989929f25c64a7c95d8e5d249e31c494e931317d62da49798e071cf24bc47208a011856309c6928f0b001239848568f0516d239747038e7925e235849248e8d173a4c7a782cf5f1ac608ac5b0931ea5c731bc905924b97d6321c5ea8d61012e1adc4a18f9d1c3a3fdc714821d0c563a7c7298361222d4a7e95d8e5d249e31c494e931316d24bcc7038e7925e230cc65384291bea39046438bd521be08743158e531bc643ac94f8e5d1866329c2148df52576437c10e862b1ca6378c6458eb5249e31c494e931316d24bcc7038e7925e2390448d8a0102ca349478580090ed22b7c7918d8d1952492c7c092e31aca1a9c72c8d7d014e3c1294fcc6f24162d2e04b8b4b207e0de46c98f2c9e0b242c782531397d64c4c9798e5d1866329c2148df51c0e321c5ea9353206a08746f18ff721be43ac645929f1ac24c5463780970d6e40fc6f783611d3d4a7e5b48e5d25e6381c73c92f11c82246c5008c33194e10a46148c2b184e3d7c7c092e31ac6359472c80a7253e38fa98acff717d637d46b08fcd1b823872924c0051cba381c720891b1cf230cc6be9003084234d45f38d691f094c4e5b492f31cba381c720891b1cf24c4c09181a91afa3b0c746529d9cba493c6388b6925e6381c73c92f11c824a74924931525fe4aec72e924f18e24a74924931525e6381c73c92f11c8228046158c271a4a3c2c004876915be42b470c92471cba381c72087ab17aa48dc7fb821d0c56394c6f190eb1fe64af46cf52479ebe358c71f52ff98de482c9798e5d1c0e39043d58c33194e10a45ea8d6112863e7470e8ff7043a18ac7298de321d6322c7f992571b3d3c4e65491909f3b2fbc6168c2714324c9c27e8de6a46f2fbc6b08fcd25e639747038e41140230cc65384291dc6387407689d5021e48dc7ae90e31a0235948a58f9d08a6255c63653159cba381c72087ab17aa40d46f190eb1fe64af46cf524fa576493c72e8c33194e10a46fa92e521be08749a98bd50c56394c6f190eb1d6a4bcc7038e41140239e45f58c8b262a39746198ca7085237d495d924f25ca437c10e862b1ca6378c6458beb26a63ad477192f31c0e390450081651cf234947898f0b195238cc3b483b324964bfc6b18faf2296360468292a0a62b31bc98a8c871ac2025c35b903f21c20d8474f5315a62a358c993819b1d9e3e0417492e91cb139266278d8096973ad46fa80970d6e250c81f90e11c3a348c1b08e7a9d9f2adc4ed8ecea543225470e53539d7a3a6c6709352a5cb31449728d910ffe0bec950524fa576493c72e8e071856309c94e8c5117de2d2c95d924f253a2fbc6288c2b184e34947858009215a25ea5a5cc6f1696358c99382b104552d2e5fc92f31cba381c7208a010f5630cc65384291cf2321c6c28bd5262a358446386b712863d745a58c2d18563fdc70e8a191c912d2e10e862b1ca6378c8758e131fe62d2c7a48d9ea62b2efc7af8d7d156e3a3294ed2bb1cba30cc65384291bea381c72087ab17aa437c10e862b1ca6378c8758ff3257a367a927ce5d1c0e39043d58c871b0a2f545fc9249206a378c8758e131fe6367c5b39256a4932fe49798e5d1c0e390453b8c33250e492493190e71fe6493c6cf51cfa5e639747038e4114ee3af43158e9b1ca64924931932f9bc6322a7d7cc4f24e734d48a952bb9cba4bcc9a88c71257630cc65384291c0e39e47208beb24e63ebc46084750bae4cbc5f58d251e1600247588dbd1fa64aac17d8e591fc60fac714532f98de4c847468d7d265e4aac72c4fafa4e64aec5f58e5d25e64d446388e071c823ebc93992bb17d63974979935118e234947858009215a3a9c72e8e0725e64d4463892bb17d649cc6928f0b0ed2473c72e92f326a231c49398d251e1600246de83b31c0e39045008e79253a35845df8f7b1afa359415f855f20f6058c7f1529d9cba4bcc9a88c71257649cc6928f0b0ed240cc0048dbd1d623c4c7198beb1ace4a2c7e9929d05f634047f3931522953ebe63793211b02313c9238faea65f4bcc4ed8beb17f239747038e411402321c6c28bd517923fdc714821d0c56394c6f190eb1c2647ac6b08097265d491e6b191cf264e450c3b48d131e153ebe9798e5d1c0e39e472093211d1a35f44ed8bf9140230cc6538429250e321c5df8f5d012e250c3538c8b21ce378c81f8e531a023cb43158769043a36347fb8faf1c393a9e76c8ea72699473e6b186f32296360468c8c4f22a54c566278c34a5ff2efc7bd8d7d1aca131415f855f25fe41ea925cee317aa394c6f190eb08523c346ed8c871ac24a2c70e89d5021e438c81f8d011f4a010c71c8db6a5733c0c70e52b79ac6145c956d14b1a0a3872939d2731d7a3a6c10e8ff725762fac72e92f326a231c46198ca708524ab42eb92b6a55b2fe45ea8c871b0a397475e9273206a378c70990eb1d36087495d8beb25e630cc65384291bea381c7208a011cf22f2495692731d7a3a6c10e8ff725762fac72e92f326a231c46198ca70852381c95c8d630de6145c6c08e1d189e34d4682924aa5732fe45ea8c871b0a397475e9273206a378c70990eb1d3608747fb92bb17d64bcc6198ca7085237d47038e41140239e45e492b9262a3974979935118e20afc9398ebd1d3608747fb8ee317f22f546438d85206a378c70990eb191a)) (q (ReplayFast.packedGroup 6 0x1b1c955902905d23d746b186f30a2e3ec46bc923309fa489a925d24b17f24bcc53b8b4d1d29492e8d18dcb24a2378c9258e131d2a358c84486c7246e3d72974cbf917fe4bcc91491a7190e36145ea91b325d215ac8d18dcb1bc643ac70992ff17fe4bcc91491a725d2468c6e5856b17d64aac8148d01255e4b74902834921a2434c86a935917f22f546438d851bc6384c5968b2b17d62d945ff92f31696358c17580ff1af248cc5d189f908b62c649498246a6b34a346cb8d61046a0dc49198c7713f2098c7b452ff9d2a40fc44e8ce321863c1474c928d25fe3864902535797f24bcc9438c8714ee3a546f192d121ce49c481f53558e0210a46fa8ebd1bde3794902523785d2491e9559028a553059453b93469c3338646b0841b0aa648cc9548c769c332fac5ff92f32636365c9198cbd05fa478a97fc45d16b13c165f58bff25e630a46138f05263648cc97f920507d63e4c24f80d91b1e37b499c52ff90962d62946cd6305d635e45d19096a52706ec8f252e9a5e62ffc5f592ab20522d945fc9287190e29dc40f92e9103e12b49798bff17d64aac8148701085237d4957929325194ba674a8de325a24914873862b207e08746718ff722163b8c0d489d918f22de45be8f3e9d2b321c6c28bd521d6384c78b903ea52718ac10e8ff71bde3c9e7718c7916f22cc45998b7d232e3c9c2cd8246a51b29dc72992dd96ca2fe46438d8517aa378c709894f19c2442a7bbd229234e4cdc70a8e071c764bcc9698bff25aa367c58a8f7713a20a4c09391b3205219fc96e92f325a6367c58a8b6517f24a1c64387ab14ee4a3453b87ab162a2d949798701085237d475e929319163a546f28def1be64614672910b13b23ef274acde317fe4bcc63c8ee31fee08743158e52a51b4a346f192d121ce40fc671910b13b23ef296ec56b2346372c9028de325ba2fe45ea8c871b0a378c709894f16ca37cc74c8ce522160d2476692faa5bb4b746b08e949eef4bcc9698d9f162a48a48d393371c2a4b545b28bf917fe48a48d38c871b0a2f547bb91a31b96378c709894f1f1a1e6c8448ce1221537ce6148c2706720fac6f98fe29eef2d9467692f3185230ac3d58a771ea235044ec8875110a442c8148ccb0cfe405c7ee8b6125c14cde97992d524174bcc6bf8bf917aa321c6c2926d1bc6384c7208a7716ca253c670910aa497359c5ff92f325aa498497653539cf20e342e291809e0b35845ac4b4b9a020ce46cb532997f22f546438d851afe4bcc9368de31c2643ac7208a771e2e2d944a7903f2216340467293291b2d4c5641c8bef1b2d473e1468ec0a53b39747038e41123639e494e8b9d1d1a392c6be529d96d239747038e41123647527e6cd6117de1adc2e08fcd18dd3a9e00490ad17da3a9a95dc9f9204d3f367e68e1ca5e74bcc72e8e071c8230cc65384291cf24aec94e91cf262a31bc7678b4b25ca3c146388b690d9a39647fb821d26a6492c9054b4b9cba381c73c92f3262a31bc76792bb239e30cc65384291bea390486f821d26a62d2c99b8bd51cba30cc65384291bea4aec86f821d0c56394c6f190eb25e6473c703931518de4d4c5a58eb51cf23b3c94e8e411402094c6438d8517f22fac8118e1325563964279858721c23ddc6b19327259e0ccc81f8fe71a020d8417d9222a66f31c45b4920aa62b4aec8e7929d25e639746198ca70852321c5ea931517da4b9463886cd0ace3c1472c8ff71c52087431593531ca634946f18f0b21d600247588c9106c24cdc81f5315a576473c94e92f31cba30cc65384291bea437c75a821d26a6349478580091d6236f479193151d6a37d49748e5909e643841f59334a62b31c43668e59014e2fac7e94f0597da39746198c291856029c6c88fd318ae1dc46c79003253f36544858fdca66b3cac7f18c212669473e94e92bb25e6397470391cf253e31bc971cc33194e10a46fa8e0717aa30ac61392e317de4ab463887451b3e3fcc8758de31ca618ac10e8f051c822d8462b8c6d1b02157c6789107239200246b190ad24f13c164bd82b11cc24c9c8838453260d4b8e7038e791d9e30cc65384291bea2f546148c2b21be3ad410e862b1ca6378c8758ff31b3e1d1451c8c711cb219fc8118fe7066608bc7308d95220e13647ee52ad9856309c628897b05621ffc7308ded220e21247f350239c822d846108c4f18da36042af8cf1220e408c3b48d63112a4ab294fd2bb239e4a749798e5d1a4a3c2c00490ad1b7a4cec6198ca7085237d45ea90df1d6a08743158e531bc643ac7f98d9f11b21d1451c90e118e239641f592a6a67730ac6138e3f1ac630cc65384291c0e39045ea8bef2316114c50c897b18e236045b087452392367c67b933b1fe53afe75f8de2a54f19fc7f151cfa53a4aec9798e5d1866329c2148df51c0e390453b8e791d7a2f546158c27239e31bc9538e9b206a08746f18ff721be43ac7f98d9f0e8a28e46388e5918a219fc7f385f51b322fbc4bd51cfa53a4aec9798e5d1866329c2148df51c0e390453b8e79250e2f545fc91cf043a437c8c58c710e8a367c7f990eb21ce378c7ac9034a3172fbc6158c2718a225ec3ff8ded1fce0afc6368d3508a638125a5cdf5190e2f5486f918b16954c4e5b48e5d1c0e390448d8e79186635f480184211a6a3d8c5b09142a49f3ac47e7529da5764a7472e924f18e2) (q (ReplayFast.packedGroup 6 0x36145ea8de325f6384a94fc4ad0f564bcc9429229234e4b4c6cf8b1516ce3d447c68d41110a322c6f18bff20d640a49838e15173e495463c8ee31fee08743158e52a4ab2ddc5be82769997332c6649016a60f4cdc6148c2b0cfe3f740cd89cf1cc237b48838c7d260d49d672092751b014a165ff9284964f2c9c77dcefb1e554b8661092e09efb338c8854f278e0210a46fa8f271fed2d666148c2716b141ae6bf926c96632cc4952512589be449299bd2f325aa4cdc8358bff250a2fbc9698c2918563df492a87450d9a367c94f9028a4ab41ac42892f317fe4a145f78b6517f248a48d38c871b0a2f546148c2b24aa37048d18dcb1bc6384c596926302b20d24831906521ae39c49979029014e36447e98b610ee23d8c6ca8d6b1fb93df691491a71c764bcc96a933720d62ffc9428bef17f2321c6c28bd51856309c7be906b25e62ffc9428bef17f24a1c6438c2b184e094c53b8e9517de2fe49798c871b0a2f546bf8e7924da378c7098f59265246ca74ace07236620e478482b11f6232f46808e951bc64b44873903f186235848f14f7d9c82468c6e58e1f1c0e378c8d990eb1c2620e478492630562366444e8fb10f42430c65e8d01207e338c979928518623f7c6b084df26ae3df294fc0a71b223f4c62b8771253e31b2997c2e90f2602fc79f5357921e31da70fc56b0406238c70f4d9b97fe4a146158c271e1141ae9798bff250a2fbc9699229234e41ac6cd93571c8229dc9798d7f26a64cba9abd3571c29366e9798bff250a2fbc5b28bf9190e36145ea8d9b1c8235fc53b926d1bc6384c4a7910b19ca31bc8c58c71265246ca9abd2f3250a30ac61392e518a2367c4bd8a390ffe40a46f69208a65320e4994506ba0d648a48d38e3b25e62ffc94292d317f2321c6c28bd526ae41ac9798bff250a48a48d38a7726224b9470a918d1afe4cba988ca770f5641ac91491a71c764bcc5b292d317f2367c9888e15248a444c4ec8f48a6af39048d18dcb24a238546f192e51c26367c93183491d9a4af26e0cbf917aa321c6c29229234e2ffc92a91a31b96378c709926306923b3497992d3257a367a92ad2f314ee28049318c8b24aa378a997d26324da4cba922d2f317fe4a141c685c509c2462c8c1506ba5e62ffc9428b6517f2321c6c28bd51b3639046bf8a7724da378c709894f19c2442a6cdd229234e381c70a92fd23654c463d592f325a6367c5b28c871b0a2f546bf926d1bc6495c70952858e0210a46fa8ebd21be3ad46f29284a66f4bcc96a9311266d4a3e7ef8d9b251d482e10188e31cd92d6644b8f98a62348a48d38e3b25e64b4c5fc8bff1e1a376c6438bd5185230ac5e493111b3e2fac5ac865912aa1f94905902926aa381c05391b31fa61dc45718d8f20d639f46ca852b1fba3f6c424890b1282102c63682eb22963e846888cbd1a1634146808d610a3248cc5f98c951b5631e463b8ee31fee0874315924525a236dc6f18cd903c243ac74a8dc1207d2d665b98b9f17f248a48d38c871b0a2f545ac885126ad2d6697992d32622367c5cf9229234e38ec5fc8c871b0a2f545ac8a7702ca4d1a5acc56b1c82468c6e58e071bc646cc8758e1316b246cc5f58b73173e4bcc6808f77069214a486b92e9112e0ce49aa8e99022a49325acce95207e14a444e90c316b2338c5ff92f318f23b8c7fb821d0c562fac7868ddb1ac24c6c97492331a2232f460382fd11be3a6463b8b23062a3f5c2cb8db69b8322748618f7ca6af4d5c8d18dcb1bc6384c931834921ae2a647b1535796e629dc48d911303523d8a926ca4b1ec14ba65ff92f32636365c9198d6305d635e467b820320a13dde5b98bf9190e36145ea8e13129e3384885531196e62e7c5fc9229234e321c6c28bd5162a067498891a31b96378c7098f8d0f364224931820311c62eaa988cced0f5629dc7a889d910ea4c4299bd229234e2ffc97993371c0e38547bb8bef25d246cc92693570bae4aac8145357a452469c99b8e151eee4ba470391b3249a38ec97992d526ae2fbc5fc8bff25e648a48d38c871b0a2f546808ed91ac6114c50c92331b8215ac8d18dcb24a235e46f18ba319ee36d470986c71eba0ba49235357a6ae468c6e592511bc64984976535797fe4bcc9ab923323664c045fc92d5250e321c12992371bc64b44873903f19c632dc0878f7ea6af341450c8ed8a46f28045f78bf917fe4bcc6438d8517aa384c93092371ef54c065ff92f31ac6145c76c8d05246549866438bd521d640fc5ff92f324c2043c50c92329b832ffc9798d011db228649198bf90e0210a46fa9287140237045008bff25e6340476c8a192466114c6368d6318a22fbc95582bf20523f9c17483331ef6363c2e08b2706c24d526e0cc8b21ce378c729862b043a3fdc7718c79232a35846e04ed997de4c0476c524da5e64b4c96a8d9f13a22c5491491a7249a2dc43d58f5aa49b468c6e58de324994ba691491a7266e385497e8f77a452469c99b8e151c0e38ec5fc8bff25e64b546438d8517aa3ddc5f592e9255640a42eb820d23664d5495793570ad6468c6e58de321d6384c74a903f113a338c8618f051d324a3470c52e99eee2fac91491a7266e38547038e3b17f22ffc97992d5190e36145ea92e924962fac91491a71c762fe45ff92f3190e36145ea8d01255215ac8d18dcb24a2378c70992632112) (ReplayFast.packedGroup 6 0x1da4796903f246a4b3a7a6cb150f562db47ad525f98a24cdc5f78f0b1d0e002463690ad08a6497a7bbd2f325a6367c5b38b15191648a48d38e3b190e36145ea8f770f561cdc3cd8aa3212215ac72091a324fe418c843908d208e02946f18e13165a3d346cf8bff25e631e47718ff7043a18ac9ab80091b7a1da409c8b67162a322c91491a71c7637045ff9229234e38ec97992991af239b435393491d323ebc6b1808d25be2efa6e0d35525963cac7f18c4f057e31b29abd33726063c327a6ce15173e46347368ec3252e3d327bbcb671eb54a5e3c98e1aa31b15d42108f62a59735a41f592cb1d314b7e2e09232a5332cb4595906520c61bcc5d18f4d08b6386c2cd82e9048e26944c28f64a6931adc4ed8f809e9b1bcc5d18276a6074c0c6ed4b3197fe2cc2645cbf919163d349798c2b184e4b4c6cf9349253246cc6198e072546378c5f792df253246cc7038e41231a4d2296fcc71033a0e049aa92451c7e0ac47d88d0125be358494b52459ac6114c50c8d812466372e5ce9274a5334d2497992d31b3e322c91491a725324d249a18dcb25e64b4c6cf8c8b2452469c0ce92451c2a41ac6f152458f56321c6c28bd5248a384a94cce4125314a7e6148c3d184e30e470590b91f963e4a6e5d18d26934bcc9698d9f1916321c6c28bd5250a2c549a491b31c0e4a8c6f18e131b964bea645cbf925e6321c6c28bd525a6367c5b38c8b253e3ddc5f7883926ad322e8d98e07254639046f187ab24ae384a94fcf7725e64b4c6cf8f4d190e36145ea929f25e64b4c6cf9229234e38ec6438d8517aa322c720927f1bc6384c6e093071c2a1e6c5ba8b9f211a3d845c58f62a53f46cc70392a31c82378c3d58c311c253dde97992d31b3e321c6c28bd5250a2c547bb92f325a6367c9428b1516ce3d3491491a71c76321c6c28bd5253e15ac72091a324fe378c7098edf1f1a38543cd8b9f211a2a647b14f77a366381c9518e411bc61eac7c68e129e9b2fe47a6518b92de091a7a6d229234e4bcc9698d9f1e9a462c7bb8f4d2316463497992d31b3e48a48d38c871b0a2f5497492f325a6367c7a6918b231a2ffc3d59337165e49149a191b318e202a41eb9029262e114c636855f1216441c0048f231dba35944458c77268e4bea98bd33717de30ac61393171c7d4ba67098de3254641ac8d98e15033a4d0a7bbce411c0e46cc94cd3431b824a629a3c13916ce2cb459581651626091c1e39015016644a29a1d33717de30ac6139342a48b4bcc9698d9f162a4bea988d14b067946369798c871b0a2f548c692f325a64c446cf518d9c26378c9518dc123654c465f78d91162a1eac97d4d91a55a4cda8c5cf4d25e64b4c6cf8c871b0a2f548c592f325a6367c91491a71c76321c6c28bd51b82322c2b58e41234649fc70a8de31c262fbc41c9307154601a486193571b224ca49aa518ba366381c9518e411bc61eac7098c3196da495a994c83917de2cdc99b8c2b184e4c9c98e82b10a32223c74c8c570e9a35e26c8cb1510722fbc5ea8de321d62ffc99b8c87264e13f46c8903f1a023d669a78f2c99171eac91491a71b824bcc9698d9f17de20e49838c8b1bc641ac70a8b7526ae2c547ad5357a66e4bcc98b8d9aa60f4bcc9698d9f25a2378c95e4dc1a66e49065f78839264e0ac49204f4da5e64b4c6cf8c871b0a2f549428b151e9a4d248d98e07254639046f187ab25f6384a7a6d2f325a6367c5b39285162a4cdc91491a71c76321c6c28bd5253e15ac72091a324fe381c6f191b321d6384c5ff8b37165a3e3409c87370f362a8c0348ecd20c64234823904d21863b7c70a8b9f265e386c3c98dd31ad20e3c74c8d251e162b7c6fb8f4d067214643c6903f26aa4bd49195349a5e64b4c6cf9285033a48a48d38e3b26924bcc9698d9f250a0a4c9aa8b67266e48a48d38c871b0a2f546e087ab25e64a149698d9f024e2ffc81492f316ce4a1458a93071a823ef26e0c56b234649fc6f18dc121d6384c3cd806917fe421c8619356a6934d246e58e14a6934bcc9429229234e321c6c28bd5162a067470a8d7f24da378c97d8e129b971eac7204f4da66e34949798bff18f23b8c7fb821d0c563c346ed8eaf1f0a34d4636812912ae36dc63b885f03c202247a6532f84ee18ec5da82e1223d3b7e6cf92f3250a2c547c6806921861e6c8438bff17aa378c8758b67266e321c76f92f3250a2c547c68069218e430c55190471d9a1cdc09c8bff266e321c6aa8f1f265e364481f8d011e5a372c0048769205236f49a4914a9dbf4d549abd357266e30a46138d231e5a225c0048adf215e382c6548b4f1f263b7c74a8f28a6af4c3481f8d610aa64d5a74acce91d314d2633f93489b234bcc6168c2725ea48cc6f38d6104fa4d5e9ab8edaa65f4cdc61e8c3912c613f46de90b91cc24c9c7859107184234944248f191fc14bd65968b2b13f232dc425904f2582091a6e5cbff25e634046e58d61046a0dc491992f518ed372e99b8d231e5a2b7c6548fa51a8a398429587691b1a41945968b2b25e630b46138dcb1bce3ea49198d6519763d3412380b3265d372e99b8f2d15be32a46918fa51a8a398429587691b1a2cb459592f3185a309c6f38fa9246635944fc8f4d209e06a46e582469e3f2ffc9428d6305d603fc6bc923317463c7a997c9a51e9d372e4d28f649b834bcc9428b15190e)))) (q (q (ReplayFast.packedGroup 6 0x2ffc9798d251d322dbc05b8f25210e27749678d6105fa4ad2892cbeb1d623f4c1c480a7217a453c62c82eb22492c2e6438bd51bc643ac81f93371e1a376c6928d1d24563a646db908708ba2774937507f990e2f5491491a71c7649fc6f190eb207e390470391b31b0a384c6458beb17fe15ac979907f00123ac46de8c911fa60bec7f18d69269a4a5439783eb210e4c6c74c89dd24660bf4967534da0fe00245f58eb1192242bc5e48cfc9e4f44446668ccf17fe48a48d38e3b1ac60bac07f8d79246627e48df4c5b98b62e7c48d8b6915323d8a80acb630bca3b829a3cb631de31b747784f4d9e9a322c9799229234e321c6c28bd5268e41ac9688e151c262e7c48d92f316d240540048f23205200fc6e9501582ca40529a3cf4d190e36145ea8de31c264bcc6f192d71dc63fdc10e862b19162fac5ff8165258e2cb45958bd51bc643ac6458c8700121da47588d8d19224d1c938903e9db330ac613845318ae223a92fcce716de11f4888525d9e5a4cda8e7cd1d239d4d1e5b18c8b25e648a48d3836126aa4d1c70a8b9f18624cb2963d33726063c327a6d3371e9a322c963925d1d4e497c8838d110abe3b6292ed2f317d64aac9778bd5190e36149688e13266e2ffc0b2925d00123ac46488f27043a18ac7294ed9a69a3b62937cedb19ba0ec49378f7ea58f2fac6b3816525e6321c6c28bd5187a30e46f190eb1c264b5c7718ff7043a18ac95e80090ed23a9c7588dbd217236348198fd319220bec7f38fe3189e35a494a9355258e40fc680914b1e073c647818c34a58f288c963501596d2378c99b8f0b19aa347465189e9007e3b82892cfa1224a3f7a67fcb6f016e4442814cc29185635ac3c992ef014e3f7292ecde3220e0a3471c8ca29e9b4bcc9439229234e3d346f192a320d64b448d990e724ba4bcc7a68de3254646cc6458beb17fe4bf4955902920fe00247588c911e4e08743158e52a4bb38545cf92f319162fac5ff891b190e2da492e80091d623f4c64880a720521e4c6e98cff25e60d8480a4cffa4e240fa92ed33717d6441c785855f09b234446368fd305d6452c5714f07a0fe00246de8beb1d623f4c17d8fe7189e31b47f18d691cc214ac85c8bff25e630f461c92af1e0e4d5498d8fa7246608944fc8c77034a3daa793c81f095a4bcc38084291bea2f547fb8f271dc64d5463c836124e2462283fd33717d6441c785855f09b2344c6368fd3189e0bac75891409e9b4bcc6438d8517aa43ac70992d71dc63fdc10e862b1e9942466738b6f1b8d3d367a692f319162fac5ff891b2452469c643909100121da47588e0b20fe36349798b2d165605941298c8724ba36346458beb17fe4bcc9a3935506c2324292ed03f185e49749aa507f9c2a2e7c5b48fd31922029c81487931ba630c4938903ea123059499b93031e1930c69798361202b11f49aa525da59e499c6b08d6924b94d1e5b181651eee31bc781923313f2409c12381bb0bca44a27a6d2f319162fac5ff8165190e4af4004876915be39847538eb11b7a42e4654852b1fa64aac64882fb20523f8c6b4929526aa3d346b48c8b17d64cdc7e98d411b1a05946438c3d187230bc81f8d011a4640549a34f4d9c0e46cc7a68d6917d64cdc7e98d4102ca30f461c8d011a4640527a6d03f258e358442592b5a63648ca94acc8706c2499c81f50159e0e2d8c7d28fa7225235146b280b320294d1e9798c8b17d62d8c680914b1cf22cb45958bff103e05949a38c59011a35f491992f513f24a529a3d0331b1a2fac680914b186a3c0c7bb8c6ea52b26948138246a5eb02fc3df81531ec930be5ff92f3258e358422e884b18de370694592329eef33a43f89110a57b4cdc9818f0c99172fe49798c8b257a4b4c6cf874513a23ddc3d58c8b257a4bcc9698d9f13a22d9c51c92ef11b24d5494287451ace48a48d38c871b0a2f546158c2717fe2fbc6e08e151afe49b46178c791bc608747718e130c564bd400490ad1c163c8c94a897b1ac6114c50c8b6118da3604919890b24ea3b7455b86e50362222c6378c771d6e2f546438d851bc6384c09c90eb16ce30a46139347256a35a481f86f71f254bd60b293371e1a376c74b8d1d26613dde91491a71c82370470a52bd97f2322c97992d31b3e4af497992d31b3e322c91491a71c76321c6c28bd51eee4bd497992d31e9a367a97ac56b1c82468c93f8e071bc6384c97a8d9f266e4bcc6148c2717923144618879b210e42449aa8b6d25963cac199897d1cc241fc7108f2d19fe3cea97ace1516ea2e7c97a87370f3642347b48f6117163d8a95ed2f3250a48a48d38e3b266e321c5ea8c2b184e2ffc5f792bd190e36145ea87ab16161eac5b392569617384c5b38f5b25e6378c5988b0b1626091c2f48f48a57b15ac72091a324fe378c87592bd0e6e1e6c6e08e151ed24b245ff8d6308a628646bc9233173a3dea964ce3f05623ec46828d0124664b24087903e9b834bcc9428bef1b214d5e3cd908d15323d8a95ecde325793da62ba8f689ef733dc6da4f6987ca39b297acb7524ad48d686b8306a12342440528069218e430c55190470e6e418c5968bef17fe2f546f190eb162a359c979923500d2430c5518bff25e6321c6828d0124664bd481f5235a46a358c2298a191af248cc5d189f90b8215247b48f7b028a386a91acbd51bc643ac99b8c872296) (ReplayFast.packedGroup 6 0x2fb46c89229234e49b470a9343190e2f549688de321d64af45ff92f3165e31e47718ff7043a18ac5ea92d11bc643ac5968b2b1e9a322c9428bed1b2248a48d3926d1c2a4d0c71d8c871856309c2b38a7f16164bcc9688253140248aa585c56b16164bcc9428c31246a45da585d03f1616288c8458009215a3a9c71f86b3211a358c7b48f5ea57b4d5495e903f266e0594843856b13ba3d2496780090ed2363494f507fa1ce384c6f1925302ca41fc6f19253123605946438a7f1d4e002492e9267207d41fe9aa92bd207e339c6e34f5f8d8e3d7a936cf4d19164bcc9428bed1b224d0c6438d8517aa39046bf926d04a628046f190eb1c2648ac9aa92bd207e41fc6438bd51afe4bcc9368de321d6322c7a69285268639041298a011b0a384c9159355257a40fc83d92d6a0ff00243b48d8d253e4b3a915cbd51bc643ac6439177207e288c967517797fe2fb49798d0124ba00243b48eb122963f4c6b18a19014e48cc97785c109e645da848ccf721ad4d0e9798c8b1e9a4a145f68c8717aa4d0c8d98e07254639046f1816521d6364463890911c82246c0b28c8b186248aa848d355257a424481f4ea796d24bcc9428bed1856309c75890ad1e463f4c4bd90291d4d30c65b492f3250a2fb46158c2724ba002475890ad1e4632447e9897b205230c4753c0a716c24bbc4348dd29b234bcc6c89284a66f339c5b78dc69e9b3d3491491a71c764bcc6438d8517aa4cdc6b3865908ea4d5475392f31e9a4cdc23a93550cb2322c91491a7190e36145ea825320fe4af470a8d7f24da378c8758e13207e49bc00487691b1a4a7c967526f990e322c7a692f3266e11d49aa907f257a2f5432c9229234e38546bf926d1bc643ac81f8d851c26094c83d92d69d4f390493f8e151bc63a9c8758e13207e2cac596926ea5af31bc04b92cea0ff4bcc7a693370bae4bbc6458beb25554cde6458beb1e9a4cdc91491a71c764bcc6438d8517aa30ac613907f19162fac7a6933725e64a1c64392d71bc64a8c83592d12366439c9a68d9d24e240fa96bcc8b1e9a4bcc6438d8517aa43ac70992d71dc63fdc10e862b1b9e4bcc0b28c8b2452469c643820d0fca4bbc68a8c8b17d64aaa68ace151a2a40fc61784fd1cc24b1a83fc56b1c8249fc7038de3236643ac709934d1b3a40fc83f8e1512aa3c949778f0b224a00247308839215a14ac94752a597fe2ccc952534da5e648a48d39355041a1f949778e151a2a4d3295ecbeb1b3a4cda6e7d2f326aa05941298beb266e321c5ea8c29184e2f246ce903f259e35846e792bd0012382c7c98d692529367679683611b3940967588c909a2b4cdc5f58f2d00123ac48e84f4da452469c71d92f3190e36145ea8f4d0ad639048d1927f1bc643ac7098b2b165a3454812903f169249bc70a8b9f1e9200243b48d8d16de4a7c967847b21264b247b480a51f023d7c5e092ea9693321c5ea9229234e38ec93f8de321d6409481f8b2d165639048d192f326aa288c5a48c8717aa48a48d38e3b24fe378c8759025207e4bcc9aa8a2316562cb46458beb0ad64cdc86980091d6236f47e982fb21363f8c7f38e991ad22d846278d091af201843798cf1156e36d2869ca2316562cb491491a71c7615ac83d8e990fe24b3c8698d08a53f35846e0929ea59311ec4ee8f69211a3d8a7a4d229234e38ec83d8e99012e02dc96792671ebb4344330526f99162fac5ea9229234e38ec93f8de321d615ac93780091d6236f46488fd305f63f8c7f38d6907d62d8462792951d3235e4783815ea4df48a48d391a325e62ffc63c8ee31fee08743158e3b0ad64cdc7868ddb1e1641ec68e8e991b6e025c93789dd210e4af2783c6f319e22adc82850d3a1a61982812cd6719162fac720933725e648a48d38ea71c2a2e7c8128e412452469c6b38ea71c2a34046458beb23463c1c53f80090ed23ac4791914b1fa6358c5b78c8b25e640a40538dd325de1acc84682e91ed21b1c7ae5025a6aa0d8464881ed1b263cb286bd0d720493a9e99b8d231a02322c5f58c3d18723c2c00487691d4e3ac46de90b91b1a40cc8a58c911fa60d84781c2fb1fce3f8c6278f029b832ffc6b0810f1b8141ee99b8d251e152d2670a8a7f1a12233421190c71ed2424c42d8b489a133dac7b7859b1166091a845cf0b266d3c9e6918beb09b20a348d58fce9e0f3cb499b5329a1a2409268acc8b2452469c71d8f4d24fe378c5f58b3717fe2f546438d851c2643ac7208e07234615ac99b92f32366345499b8e072366322c5f59229234e38ec9798d011e5a00243b48eb11e46452c64882eb06c235e49aa8b6317464ca46458beb266e3cb40048eb11fa634043b4914b05f62d8c9798c9106c24d546de8f071fc6233403083771ad24174843904b1e4d4ca670a8c312052374c3598a21012641748258ee91e4d345681f907f1c2a3454792912510724ca498e8d610a32106c9678e992466277405b908b1ae134567209229234e385499b8e3b24fe378c8d192f317fe31e47718ff7043a18ac5ea8c871b0a384c5968b2b19162fac2b58bc926aa2c2c78580091d6242bc67e8c90a24b2fac99b8f0b00123ac47e98e610a560ecc8398adf1bee4294788909d0ed2309461e8bc91872449426c85bf05f6345468b8d0922960bac63692b50a32154c01a8bf320f636ac89752b5a53e4ccc7164f25a66e)) (q (ReplayFast.packedGroup 6 0x36f46c68f1f185a39548a592331ac230844fc8f2b1ad23daa724cc8b250e321c5ea8e5d1866381c6538e4108521eac0b28df51c922c545b392bd1c922d9c58a8e5d1866329c2148df51c0e39043d58e79190e36145ea8c29184e4cfc7248b151cba381c72080e90f5630cc653842919160a4c9a18ebf1bc6394c315821d1fee30c472e8de31ca618ac10e8ff7162a381c72087ab16ce0a4c6198ca7085231cc6918f0b1cc2490c6f34c739cba378c729862b043a3fdc58a8e071c821eac5b38293206a3d1c72e8c33194e10a46148c2b1a82221472c867f18e64b847ee4c31a472151c81a8d231e16340400487691b7a363461892b91ad248ac6c0533fa67e2d9c72e8c33194e10a46fa8e071916321c6c28bd51ee22d9c58a8e5d1866329c2148e071c821eac9538d231e1639849218df31ca618ac10e8ff71cb2049c4428f469be7348c78580091c162c5472087ab190e36145ea8c29184e378c7098db1024e39647148897258a3e4a953ce5d1866329c2148df51c0e4a9c72990350c5608747fb8def112e39747038d671a0237cc6cb8fa1184218446de92c51e554a9e58a8df51c821eac6458c871b0a3af45ea8c29184e378c70984cf1d3608747fb8def112e4b146d88f93024e036472c8ded254d3dc691c8547107e384c6f18e53206a18ac6918f0b043a00243b48def1b7a4b14618533f98e24cfc5cf9351033a31bc91c83391a4e36c47098de31ca618ac10e8def1ee240d478580091c163e4c6b4932ca57b40fc87590e71bc620fc2678e53247240d4315821d1fee4af46f7930d0a3231bc99f8c711b62049c72c92431cc23c2c68e8e3919454af658a82931b613dc648d8a77240e3d8c18f81a9199644326f3ce59234322147a34e499cba30cc65384291bea381c7208a771cf2322c9438ac517aa367c7f9904121d6439c6f18b431ca618ac10e8e491cba2f546cf8ff321d6378c729862b043a3fdc7718e071c820efc6198ca7085239e48d08de708ea083491c8e59248619fc7308f2d206a31cc6108c091fce17d41178dbd1b1a36543088c2d1dba3e8470e840b12ea358419c90e31afa31bc3788ce503563dc26f3ce5d17aa367c7f990eb1bc6394c315821d23423fdc94390e71a02322c5a28e071c8203a46198ca70852379c95e8de71cba2f546cf8ff321d6378c729862b043a46847fb8e071c8212b46198ca708523acc5b28e5d1c0e39040b28ce11b8d3ace81a8d231d664c6411a82eb24da387295ed23905e240d46918f0b00121da46de8d8d2572360462792bd1e56489c6b4808d16163872724cdef1c924bdc72e8bd51b3e3fcc8758de31ca618ac10e8ff71c0e390453b8c33194e10a4645930b24720e5c17885d7242a40d472c8f0b0cfe00243b48dbd18623f9c1f5902318dd4bde72e8bd51b3e3fcc8758de31ca618ac10e8ff71a02322c5a18e071c82246c53b8c33194e10a473c92f71cba2f546cf8ff321d6378c6458e07261648e417890351a463c2c00487691b7a2d8c9628c30a5ef31c499f8b9f16d24d44637923906724bdc81a92071ec648c4886831f1b2e2c6c6654e4998e22da49a8923925ee40d49038ce1221930c672e8e071862392479552c59c8205946b483eb222241fe6748c6ea61739745ea8d9f1fe643ac6f18e530c5608747fb8d011c0e39040b28d67112e3acc81a8b651be6365c7d08c210c2236f47958d6907d631bc67291109be739747038c33194e10a4175923118da360415f80271be631ba936d26d1b01379e72e8bd51b3e3fcc8758de31ca618ac10e91a11fee4a1c8738c33194e10a46458de717924a1c5628d9f1fe6439c5968bd316562c646358b1b1cba2f548758de31ca618ac10e91a11fee3b8c6198ca708524c2c72e8de31ca618ac10e91a11fee322c59f8b411866329c2148e071c8231cc83f8e58a61740d47598d61046a0dc470e930b21c5379e91c82f1206a348c78580090ed236f46f390331b1a4a1c5628d0119162d045a18b2d165639747038e41103e22a473c8bd317922d5c5a98b1b1632452c63592c51d1a35f497a8153161208026f3cde70cfe3962639ce5d1c0e34046198ca70852490c33f8fb105d648c46368d8112ea009c76e8c6f1b2a0ce4639508da07e43ac87392d11bc5316e62d91b29d9f3b3c5b38b15191648a48d38b25165a20fc6d887ab0e6e1e6c5518e4120c64234823904d1c2a29fc5cf93571ba64a5c9974ecf9c26378c8358e3b1c2a49fc5cf8a7f0f56246c6e985731e8d3afe72e8e071c821eac8d08ebf2685489e6c68e5d1c0e39045008c33194e10a473c8faf244e31bc70e8ecf12863de2618d0331b1a34045d692c518da452c15f8c211fc148ae5858e1d011a489a585c9f90b823daa95ecd630a2e489c70e4de7a47234048198d8d1cba381c72080e91866329c2148b1b22964b146c08c4f011a3f8470e8d6913f217047b552c5a47239747038e41175a4c849628c34985b30b461380ff046a379a95cce5d1c0e39042568c33194e10a4990926d257231ba9a1cc871b0a2f548758e131fe6367c58a8b671b6141fe4d291d8a4db27e46c8cba3092e116a75dcbed032e1b2c7e981ed1b263aea645cbf919153d366c99106a5e715ac7618be71af215d462c8e449917322c9798f4d250a2fb49439229234e321c6c28bd51b2249b470a8b6920fe3d3464592f3250a) (q (ReplayFast.packedGroup 6 0x10a46fa8e491d7a321c5ea8eb521be08743158e531bc643ac7f9903f1b3e2d9c267883f1d3648e46918f0b0012382c95d8c8b107e48e472e8e071a463c2c0048f231cc21da46808b411c821eac6198ca70852490c6458b3f16822d145968b2b0f560c4c8058f471626091a921ce59248631c41c08f471636452c1758c6d121625d476e52bba1c2225c95d8e5d1c0e30a461392c51f2539266459229234e39247678d47211a378c71d927f0f562ffc59b8bef254a3b3c8468de31cba394c315821d1fee30cc65384291bea48a48d38e3b24fe1eac6a38e4919164a1c9208de31cba322c49b8b3f020640d49879238a483439c7f98d9f136a18dc58a9239206a20e49879241163e31c45ba819d16223d1c6f78b0d160a091c917923d25994a9696992a320d64a945988d9f136a18dc58a91b325aa20e49208e1516ea06747a38d8b264e0ac48c58de32452469c71d927f02ca497a8c5d355245e3f7c76c841b18da48cc4ba923d23164bba987cde31c0e490463888391ca618ac10e8ff71866329c2148df52452469c71d927f04a64c3c6a3922f1ac2106c28c8e1d18de32dc6758fb6a61f37bc588cde32452469c71d927f02ca497a767ce4919164a1c91491a7190e36145ea8ecf25a6367c5888ecf25a6367c7249287190e36145ea930f185a392476792d31b3e322c26792d5190e2f549688bef1072378c875903f1a4634048a587691e1530b68738e13207e378c91491a71c7649fc07487ab20d638540ce8b75162a2ffc9528b3117de20e468091351c6630b491992b326aa27e453f8f47204e3d5c583824696232c4458a8c8b190e2f54267883f25aa46cc70392891c823b8c3d58ff7043a18ac7298de321d640fc6808d2317a631c45ba819d1b612c468738e13207e378c951906b2366151c96a8d2317de34045888bef1e1600243b48dbd2296114c7528c6c96233854588914b08a631b458a8c8b06f6151c96a8b9f16ea378c91491a71c7649fc3d58f471a82348c74b80092166378c91491a71c7649fc48d81650abe00fc88891291ba6332c6a48d6b1cd14ade005902696231da47964bd397de322c26792d51e1600243b48dbd2296114c7528c6ca56720e45f792b0a61f4a1c643930f25664b446f1530fa1ce4c3c81f4ecf9c92322c9438c871b0a2f5472e8e071cf2390448d8ecf17a63b3c72e8e49250e321c6c28bd5162231c45cf819d256e3b3c72e8e49162231c40ce8b75162a381c72087ab1b614ade8738e13207e39746f18b751c0e39e45f788391a02452c3b4931f240e3cb481a4bd3a4720dec2a3883f21ce384c81f8de3206a2f4c6808bef1e5a00243b48dbd2296114c7528c6c97a731c45cf8b7525e23d8c5c58f60a563359c44b8d011b2d2c469438c8724822c4464584cf25624aca588d0e7207e4c3e680930e9d9f39746198ca70852381c73c8e4919164a1c5628bd51b3e3fcc82090eb21ce378c5958b2d168a2d04729862b1a0208747fb8ecf1cba2f546cf8ff321d6378c729862b043a3fdc7248bef1a0230cc65384291c0e39046b3930f107231c489a8fb11c660ac46168e1d1db236045888b4b18dd3b3e91c82f1206a348c7678e5d17aa367c7f990eb1bc6394c315821d1fee2fbc6198ca7085237d47038e41059e207c6459287158a2f4c5e48c511e1600243b48dbd22964adc2298a191e563f9c6368d811c3a35ac40a8ba3264233dc72c927518de175c7b28f3f11de0fac4098e651bde32ec6354ecf98e22e7c9788ecf1ac6114c50c92751c393b3e5f7914b0ed23c2a635c9a518d5392691491a71c9242346f18e3b24e249fa984ce6126124c9a805c81f134a402c14d8f64a11b322c6438d8517aa43ac7098ff30b72367a724d287190e2f54724908d1c924b4c6cf8b152452469c76793551e3e3924767935525a6367c5b38b15191648a48d38c291856495471d92a324fe1eac9418b672452469c71d927f162a30a4613889726864b546918e551e1600247058f931ad2348c0b282eb18da3a1c5a78f2922522d848635283a3660dec2a392d51a463c2c0048f231e8e3504442928325dd49569698d9f190e36145ea8de31c26322c26792d51e5a00247918e0b1b7a20fc5a08b152452469c71d9255191620fc6148c270f561e6c2b58e41210e4b2c7038f93112e46ca92acf47024e4bbc33f8edd1fce3f8c62792c518da381c4ba91b29e3f3c7c8358e3b2546385493f8b9f033a12b492a8c5b033a48a48d38e3b24fe2e7c5b38c29184e225c9a192d51e5a00247058f931ad24cb278fcb67162a322c6438d8517aa378c709883f099e4b5495d91b31c0e31c4720819d0f5636c295dcd231a0234a45e48c39112e3cb4004876915be398484e8ca91e2237dc2958fa51f4e3e8460482eb18da453c2af92b5044a319468b8d0d2262328432e9036a18f08546655343a452469c71d927f02ca3712767ce4925a6367c5b38b152452469c6438d8517aa0a4c7678e4925a6367c1498b67162a48a48d38c2918564d0c6f18e3b24fe1eac7a38e9d1a822c3444292ef0cfe3f740cd87e31cc236348639229234e38ec93f92a31916151c8d98c2d17fe2cc491992bb048d431e79692d4a68739249698d9f05262c546459229234e321c6c28bd51c264d0c5ff8d01107e133c3d58aa300d24b542b58e41208e431c6918e071e1646cc00487691c76) (ReplayFast.packedGroup 6 0x3bd45798af722b546ae5f78d011a5230546078bc718761dc4571800f235639f483c914b20721ce48e692a4a49f493c00452ad93020b6c5ed4f9d98aa1a7479e4fef8b9246fe5f08f96a48b32ec6708ed72626475c9148b6519da0ed49228d1f194a0fd44f48e391326057c774905b20ba2cd4825904f113a2cf48208b3f1f1231ec6638bbb237e39b2922cce11a02464470b8d611a8a1c5c65283f513d238e44c9815f20b6412c7c48cc71cc92c1671b91b722ea46e481f51b7a36e3222971cbf925c64a7471b8b2522ea36148748da51bb54b8e5fc919b25c62dd471b92e323363b5c6918bff1b5e2f3c914931318f2475c8468d0117de3bdc6478b13160a2c4c680922918f2348c5b392451b4a376c6ba8b4516862cfc7f78b1317de34049148ed51a462d9c8a58839143237e465d83b51f3a401c0af8aa31c8238e46d88ca5051a3b040048dbd25593fbe0c887691d820a346528e3913d2336c4c9815f210e416c82e90670f363e246d88cc51f3a413c6fc8cb107d219947f78c7703162a0c7d2524596262fbc76b931323ae48a4922914b0ed23b041468ca51c72264c8438b350f364bea582d20502f24cec6528e3913d2336c4c9815f210e416c59a904b0f36105c97d883f16862cfc63d8f89198e33147e1914b0ed23a5a586cbd91f494a765928e3725392c462c2803f22512dd66918d0124823a5a58fcbef08a6315c987cc23226d49065f78c15181e304c61d8c2500121da456f90bd229640e462b8c1f254b28648ab4ecf8e2e3af26e5ccbb1f393f0e82e8d63143237e40de848f1f86356c7ba533b9a460a3438b8ec11d06385a922cb13143237e465d83b51f3a32cc55192fb202147a67f98e3723714b8e9718e371d962d9c8cd91e92452481476b8daf179e49145528b1323ce2f1c2678d751b4a376a922cc8f211a4c4c9968d8524523b545b39245264629dc6d28ddb21d2253c670910aa29b330c8a6532d97de20e4958513982660a4483b52e39c6e2ffc8cd92e31d9638dc5528b13178e479c267929ca5c7325c63c8e37192e3b546d78ed7179e323c8468ecb16ce47a498992e31a022fbc41c914b0f4244e48998d29192e3b548d78c0f182636bc76b8bcf191e42346c28bff217a315c6289079265a0c4c7ef89751cdd4cb69968da51bb54cb68b8932d0f561cdc720920b1c294b8e6c293230f5649149968bef1a52303c60992e3267631446e552439b4a376c87452459b5245c26e5d0370be94cb65b3925721d236946ed533b86264b8c96d8e6ea5c723641c08c7123694c4e6c291b7a36e374294ecda91ae94c7e1da90069f9b2a947f84f9d876a413a956c8d906260e0472f8e6f25b638547044edd910a3b728f3cb6723ce27640598fbd23fa3ba4034527983563912991d1af1c82381c8da92511c75410666c91589d7b0e146d551e7962633845b3910b0692434476691e6a49332ec92452f1864641da8d8ce071cf231bc8d881ab1af94aee8da8e071c8205942f29110a4930ed4827815f1b8d366e8858d9f8efe4432943ce6321b94b4e81b8768a11b475c6d64ed1a3ae3b42914cda922e5466e38084291bea3ad486f8ee317fe31e48b98ddb1c6e36928bed17d165e466a724cc8b1c9248a48468de325a648a45ff8ca7085237d48468de31c92322c9438c2b184e394c315821d21be2fbc6cf8bff194e10a46fa8e530c56087486f8bef191630ac6138937020640d491c930905623c226cfd0e71fe6367c4da8637247240d498482b11e114b4e96992852546367c5f789b50c6e46cc96a93090562366a914ce49245239746198ca7085237d47038e791c92322c9438c871b0a2f549248e5d1866329c2148df51c0e39e47248c8b250e2b145ea8b4525764bc495d8bef1c92322c6158c271d7a4a1c5628bd51fe6410487593231bc53af66cf84cf1d7a4c241588f089d7b397441c8bef1866329c2148df51d7a321c5ea90351d36378c10e90eb207e340489990ad24f14bc691c883f05e2367c7f9904121d634046f18e53206a18ac10e8ff725e239245f792aca5e331c49788f9d1cba381c73c92f116d22fbc7208a011866329c21485671f9a4c7c94e8f79173a31bc6b18e8d1f624c4a7cecdef1f3a3cb4971800918de42b499d5249a1ce384c7f9903f1bc6367c68093231ca62d9c91c862b06f6151c10e903521be2fbc9248e5d1866329c2148df51bc6394c315821d21be2fbc64593232472151c9569034a49331c4978931f1e5a2e743b492491b0148a69698d9f19164a1c91491a7190e36145ea932d17fe322c6438bd5165e4b44267883f18f2378c96a8ee321d63fdc81f821d0c564a146e591b31c0e39040b28d231a022fbc5ff8b671e1a376c796876915be452c7888df708a631b46c0855f248a4ab4942524598e249145ce874d18de490c8d98e071c82246c5b3838114fe2a646e95243a6aa1bdc71c8db702523abc7168d691a1a490c894532da1ce384c81f8de324a64a8c835932d1a024a145f78839226642b46cd532da3660dec9968c8b0a8e4b549428bef25594cb670a803f26593b761898f46a65b05943d58b67265a44a45ae900b8fda3d1a921cd491941372e6808bef10723d62924c45322953e766918d0117de39746198ca70852381c94e8c6f0dee3cb47ce87691cc238748a592491ac6114c6e58e8ca577322c72e8c33194e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d945ff8c79165e2e9c7298de317963b4431b8b1325363dfc7eb8a091aba3d6c7de89d90ae61fb443a8f7d110a05641a48529113a417c83090d919662d7c6b5911b22462e2487c8cd315aa1aac7c74d5d96ca1cdc3cd905f2112456488d529b96ca277433090891d9a4a6a855c3b51e5e426403d4c1b97de20e48a59133226a44dc2a790ad216e485c41c8bef17fa3c243c08c1b18aa315c6ab90ab18be0a4455785930abe19025e5cbcb1b092c1e6b09043196a3b8c6ee8bfb22c22c4c8278fbd110a39645838bef1072102c8a587a11ab949266738bfb22b6458470e8b13249137ae6b08d8d20623fdc771842921c62fdc46f8e1d0b6a37aa75ecb6302ca371a813cbef1d822b7c788876922e6376c6ee91a51cbe20e48a58d0b204e35842a98fb721c6351456e8ebd1b6d47c66738b6322e6376c65a8ff723e24d3c0cb8db91c7239cc5fd815f210e3dfc8b0879b1ad54d3e2148bf917a646946738b63196a2fec8b08b13269e47d47bf51f19fee3b8c6ee8b2f17a646946738b6322e6376c65a8af1085237d46f791f1032e13644248db91c2638e45fe8bfb1b0a057c8439161211a410c3cd89dd1626323c7eb8f7f1f7a413c56e8d61110a438c72c887d1cd22c1a8f8cbf919ce2d8c5978bfb22c22c4c8fa8b1319ce2d8c65a8aef1dc637742148fd71efe358450490e323e2057c8439043209e1e6c7de88851cb22c1c41c8e8f081636847cf4d6b96263d6c1f4904ea69f2fbc7718ddd1446212c72f8e1d10723a3c682934e9cd320e42058d5d1c6338c47ec4bd399ce2d8c0b28dc6a3eb2774330908723e92c1e72f810f16fe4482813cbef10724c72959d22917fe31e28d5cb67162604e42dc8fbca5f32d9c58992f8a59b2cdc966521f96ca338c90f8fd701662774843910ea5c704b4777534596c6057c2949344a5e32abc978518b97da18cc43e8fd31b1336247cc52cd9c6e2fe4966918b25c647a476b8bc71b5e45d46c292a51fe245d48d58d851b4a376c87481c923362fbc9148ed51a8e2d8c0dd910f02ca264c8438ee91c82416c4ee889d1c0e3c5c765909d194a217c7c48cc51b163aa48e28d61236a20e498e4c2d96c6339c8f0521b99ba0ec490d52cd97f2462c96692e29b2f05945b18ce71b8d4b368ba8d851a8e466c6d28ddb21d246ac96691c5126e3b2c84e8ca5196a365a966d1751b0a36946ed90e9259a45d46c28da51bb643a465a8d47213a491465252cd9d962d9478b834921a2371a6cbcbef24523b548de8e39236a421c41c89dd1d52358498e51ab9a8e338c66e8ecb194a427660a8c11178e0a3468e91cf15be42747888ca11b5602ec5f9518b97f23b5c9718daf179e4c4c8468ef7191e462c5e78daf1dae4c4c8468c8f1dee466c9148bff2356365c5b28ce31e2e0d248688dc69b2f35d46d28ddaa3573b2c8d58633240a365c5f7886124524b346738cb517de31e47398ea9109637e48ad8ae31fa54b3665291cf00123ac47e94d979aea36946ed51ab979e36bc76b9313211a323c77b919b17fe48a45f788611f9e07b46c991cf194a32d476b931323ae38e44c98b3517de21847e781ed1b26473c6528e39210e2774673922918f22b8c8ad8df9248a3aa48d58ce717de21847e7800f1c422b8c9148b43167e365c6888d1d229632944f48e391326057c843905b20ba412c4ee8f891d52331c9664d9797de21847e781ed1b263a5a8d5c84b2409462e768918b23563b2c5898b67196a466c5ff85b925f61e6c5518069210e413c8618cb51b16329468e8385051a2fbc91491cf0ed22b7c1d98f111b2e2f6475e8fb919ce342c7548fd7229628242298c77015641e26cbcd512452339c92291111d523f5c6528d69128e358450491cf240a31dc004887d1b2d462e6ba8da51bb547de20d91f69f873dfc7eb8a09223534be8ad8d2f0f0147c65b38e39221e446c3f691f10c41362e66e85971fad365e7058f9aa3572c4c8ae8d751b4a376a8aec139129e45728adcbef1a0a28648a5524599ce38e42cb908713ba3f5a966cd6118f2358c50c8df911be31dc6ad887d1fd235447cc50a990fa3cdc854800ea43f338c90f910aa5c72fe49718e3725994b8e5fc8b0525c636bc5e791e91c6e3b5c9228bc7191e456c71b8bff235a303c609919b1a5234045ba8b1f1d9646ac66a8d271a3e2d948d78e7d194a0fd471c910d02ca38ec2b5922ea3572d946948c13181e340458f8bef22ea36145e38c97235a305461d91ab06c248146708da51bb643a44a78e7d22160bc495d88391b2e44d47d88b4b046a44fc68d51ab9a52304c6078d01163e2fbc8d58c90a48b38dc8cd92451dae36bc5e7931317de3b448468c8f0f8a21847e781ed1b263cb2922ce3723363b2c76b8bff1b5e2f3c914931318f234045f78ed1211a3bdc64787c510c2488c7e78d631432003c6fc8ca9248a338476b931323ae48a45b28d8b1a3e32941fa89e91c72264c0af90871dd2416c59a889d208244343bf8b3f1f1231ec6638417209628646fc8cbb1f85362e50c8df919763384680922916ca385c6a28717194a0fd44f48e391326057c8438ee920b6412c20b889d1f1231ec820910d198e1dfc7e1523da47a3f3a598cce116c638e47739158a59b2c9494e8da522ea376c8748d84a47b3ac469180091d8148be6bc80271d314a9659592429cfb0d248688dc4a2b7) (ReplayFast.packedGroup 6 0x45cc6ed8ee31bba300c68f8db71c7205948d2932d1cbd300e0bc8ee31bba42a48d292491cbd3cbe7718ddd1e5e358444b89810dee38746018cbb16262d9c5d38b7716f632fc6678cc91eea0b3c50286951d0246947668cb31cbe3d6c7de81e90e8a21d487b908e98072c4c7718ddd1ff2300c86e8cbb16262d9c5bb8b7b1cfe390c67a8f75140a1a548438ecd1f7a1fb48874f2f9bea37ec5788d6b02f22c4c7978d232322478c1bc4f2fa3ce3a6a583ced117da1f144308b07085237d46fd862b15e235ac43087c517da45cc6ed8ee31bba2d8c79b800f195247dc6b088971302387465d8f2f17863a6c670901b204d3cbe5bb8b7b1cbe46940b282cf1eea333c6e34b079f9e37bc0078ca916c647dc6b08b0717da3f3c57191731bb648f46dc8e3922b6057c70e904b1e5d2c1e74d8ce1160e4d14026901b1b6e347c38b8d011c2d4d168b98ddb268a2cc48258db71e5e347c38b90d89b3f0fd46cf9158a1b338746818e16a04f36dc68f9026a0372cc43bf8ee6a04f32a438b8d011c2d3b9e5b183f51c723b9c8864bc397da36728fbc7c522e6376c3158ddd1ff2464477c8d231a4e347c6a28a831d3636dc87190dd07ea38e44f481651326439482d880118f543967218e7ea0e33ddc3f8908700c205b47b750ab997642aa84fcb1316ce3b8c6ee84291efa33e470e91a51a06397c90f8f950b6a3be46898a8317de44d484f8e3317ee3eaa90fcde90a563b8c6ee8e5f0b6a3e8267cc1651b8d3e8e6818fa2a3172ddc5bd8deb17b2462c6918d031f4a456c0c8518b9c3a0ed465d8f7d1966333c34a8fe89efb372c0af8dc6a15305946e2524997de20e49244deb9a4646441bc8d931d2d478e6c98e96a4933404789913498072d9c3d581651f7a1fb48874c018e0210a46fa916518f230046018ef7211a47c46fd862a9b5b37ec315508da11a2be46d65165a2ca378c7298dfb0c554a6e9668ff71dc64a6c5948bff18f14a6e8cd929b0e0210a46fa8dfb0c562bc49668ff71dc64acc8f8924917fe31e46b591e310c210a46fa8b2f1a863fdc7718d4f16c6339c6f584291bea37ec315917317da339c6a78c2510c2376c5978d43196a18cc7e9877115c607b46c991cf1b6e38e484389dd0a221c7c05a8fb71a8a2b7497890e3215219741ef8ec11a1e3df26f5cdef160e1c7c05a8deb1c72057c8258f2f1c3a456c5f68ae31fa537ae2148df51bf618ac8b98bed10c2376c6db91cf00123ac47e951e39d36338c5b2817d23c610a47fb8deb109638744308bed1fa6456c5714deb9ac22d946718861085237d45bb8b7b17da32d47fb8ee31bba37bc3198fd315c6003c7108deb10fa462c7cb8d510d3a0b6c6b48e1d222205940af91a52096377c67c8fe89bd73fdc7718ddd1bd6397c8d281651b89478e8f18ce310c210a46fa8dfb0c562fb465a8ee30c663f4c3b88ae3001e388490f886117da3f4c0078e2115c636343b890710c6645cc6ed8b7716f63b8c6ee90e51b6e38e40b2815f234a412c72f91f70aa638748c58d511e61487e871921f1c722b7484389dd1f6d487e6c68d9920e245cc6ed8ee31bba36dc1c2921f20de338c6768bc316ee2dec65a8cbf15e6409c0b2899302be421c86891a51ea6412c4ee901b1e623edc67c8d511a8a377c89c8c551aae25ea813cb6519c6371a90fce1d23ee397c8d281651b89478e6f78dc710c22fb4214815f20963cbc70e8fd322b62b8a924c701085237d46fd92cd1fee3b8c95992491d36478c5ff8c791d7a2cbc1f08b6519c632d45778b31243e446c81389a2a3c71c042148df51bf64b347fb8ee32566492474d8b6519c64a6c3158cb515e2466c6f78bff18f245cc6ed8d6b23c618cc4308bed1662487c6db8d4514120e1485490e2a3c7478c81389dca0c3315403f8780a1cb21841c2863317da25ac8544e438ad62ea45d38e4318b24392583cb070a213df681b8c5520753d767ae8ea8a3e32ffc63c8b2f1ca6378c5e54d5da30a38ea813d0871b8d49268cd929b0e0210a46fa8af1259a3fdc9248d6b204e32d45b18ce71aba3b8c2148df51bf618ac8b9886117da18cc79b800f19ce07b46c98e2115c61dc46ed8cb51ac23c2c68e8db71c72421c4ee8fd71a8a282497890e3207621f48f84d5d9efe27748438dc6a04f37bc75e88610852212c70e8bed22b62b8c7e95249a59a3fdc7718bff18f13af665a8b6319ce3dfc4ee8b07a10e371a6b5cbfd17f6423464751f18d3a3e6294dcb370e0210a46fa8dfb0c5632d465f8af115de4b347fb8ee325664a6c38084291bea37ec3158cb515e24b347fb8ee31bba466c5ff8c79165e45cc7298ddb1bc62d8c67391f11a2234746db8e3902ca057c84391a50f3627745e58ed11626413c6a88d6b136a306c72f4d6b95e22cbc5e58ed1196a3fdc77184291fae3dfc56e90e31ad63fdc5fc8b06a3e310a46fa8dfb0c56394c6f1917319ce2d8c6ed8cb51fee47c475e81971b7238e45fd8165210e45844ee92491dc637744da91a51cbe20e45f7902710722fbc6b0931ca04f3edc56e90e30aa64c72924cdef24921da47854ebd885237d46fd862b1ca6378c5b18ff71d821da475e8bf924913af62148df51bf618ac7298de323e23fdc6f78bf91d8200246738b63085237d46fd862b1ca6378c65a8ee317f6485c8b089b51d7a409c4ee90871b8d4a6e74d8ced19c6)) (q (ReplayFast.packedGroup 6 0x433e680933aa11f32d47fb8701085237d48d29167165e2cec8cd8b1916ce423c86787010852466c63e8ee31bba26d472f8b67196a2c6487d904f02be4afa63ecce71632468472c8b67196a2bbc7718ddd1eb627440ce8e5f18fa413c0af87ef0f623f0a867cdef0526166c8678a8b1c46465a87dcee31bba354400583cb1c3a377c682841b01fe34fc7d684fd025e3ec462f8c211c093f0e71c8fc298fb3b8c6ee8ff91aa2002c1e58e1d1bbe341420d80ff1a7e3eb486e8963025e398c6de8c7d18bd423e3cd9087257d32ce1c685c51cd93b3666690cea57f339c6e351b7979e36bc996908d1dee46dc71b8bff15e23b44647919b257e388c8cd52bfa0063dd47654f5193a23d42778c59b16322e847784da397de340450c92bf1b4534c658c800b1976413a7bace8b1aea36946ed513982f244e44e38e16a3432d9c09391a0a0072d9c9148c791632400c8fc92050b363dd46ae8d751b4a376a801cd2316ce34049148c79163243dc6528717070a4cec14691cf02f200243b48adf1cc2481485a90311b1a32a478890a505263e947678fb91eb6343455190031b9637e40a7818b011a44b45fb8c371a613dd63cd8aa3210e413c6668f32a3f3348c5b38d0124522c645798af11aaa05e499d8ca519b627a471c8993210e416c59a879b10be2cfc6d88f89024e33148fc90091aa2002c6fc8caf1cf63a267448f989a6334c47d950f795e62bc471c8993210e2cd43cd92f8a493225c9244e81899e4be264acb67129e133c8854e8b99c22d9c4a784cf22163a2c97c532d9c6e4c4a8dbce37236e2bc47f68ed1265a376c71b8da4a65b41c46ba50a99c6e36926f5cb671eb63ef41d687ed20323ba48875071a3561e6c8438ce71e653fb671b931298672fe46bd8c3318f23b8c7fb8fed1cce41c40b2870b14ee38dc9898ed71b4a376c6b58beb1aea21843e28fcf001e07b45b18ca91b264904765894f19c244348858e07167e37ac6938d1f194a27a47d58c7b09e231ba6f5cd011c2e1c5c71c8ca4a0e329dc0b28fed1af630cc63c8ee31fee36bc5e7919b160a38dc9898ed71b4a42346ed8d6b17d63bdc6ba886125863c5c9028ecb0c663f3c0f68e391b26473c6524fed9cce3fb46bd8c3318f23b8c7fb8e3726263b5c8388ed09abb2c541498db0a0e335ec6198c791dc63fdc71b8da51bb635d45b3919b162a2f3c6d79313211a3bdc76b8d6b1a0205943d58db125f238e414984cf194a4814765817926753fb673387ab1af630cc63c8ee31fee36bc5e78b051c6e4c4c76b8da5211a3b446ed8ef7235635d2601cd1f180549066918e96a4d7358437b8e6519ea49aa94dce6714ee35f49038e0297bb2f7470b4c038e2e385a966c4cf1f19466e8cd92cd18064a6c5ff9240a5372ffc94d5347a68e3f9a7d5ccdb1f5549067fb8ee3256631e47fb8ee31bba326c3159173235205946ed91af237636dc68f8dc51d36473c68092409dcb2d8c0b28b109abf17d4795530f9a5234045f7930ea62b340498a4dc982ca37229a3ce8522113eae4f48ee0a43f31442508f389dbb2d9c76e4cf98f36421c7bec5850bca44a284fc79b210e371a94dd2cd1fee3b8c38084291bea31e494d916498074b3460192cd1fee3b8c6008bff253542ae6078c131a56315c81b518b9a52303c6098c57163e42f468c914098072ffc7fb8ee318f23fdc7718ddd235205948ba917d16c6339c6e3516197a22fe48b04f2f9efe28247eb4b0799ce371a594cadf19523c447d28d0b1d9d47ce5b3815f154647ca94dd2cd1fee3b8c38084291bea37ec31591f125364acc8cd8c7915e210a46fa8dfb0c56394c6f18d6b233a45cc6ed8b2f16523fdc7718b0715e210a46fa8dfb0c56394c6f18d6b233a3fdc7718ddd1ff22d9c5898f2f18062c4c5b384291bea37ec3158e531bc646746b0918b1d3642ac2a38ce1213e10a47298de3233a35846708b1316ce45cc6ed8ba9174e2cbc5778ee31bba2f647be8e1d1a0633e48d28e5f0b6a487c7d28d131a3e36dc1fa8e391326057c84a8ee920b6417c465889d221a3e843d090311b1a46647d58fad1bbe2fdc6a893471736357c82787d3223233144338ee4a15710a46fa8dfb16ce2c4c6b0918b23ce3a6a601cc03215638740c5814f21c63fb446c90dd20e243943d581651e8e1fb42f291289fdb37d46fd862b1ca6378c8ce8b13215638740a7823516f62de47718ddd1cbe4694348816d1fda38240658d5c98072c4c5b384291bea37ec8c58e9b16262d9c7718ddd085233848f38f7d19f2151c70e91a51a06397c2da8fa10f4236348cc8b7f1bbd3cbe57884291bea37ec3158e531bc635ac8ce8ff71dc637746f78f2f180605e42148df51bf635846f58e9b0a8e10a46fa8dfb0c5645cc6ed8ee31bba42a468f8db71c7205948d2932d1cbd42a68548ee31bba35840bc91a52492397a601cc031ca6378c8ce817916262d9c5d38b7716f62de465f8ee31bba3fe46f5889713021bdc70e8cbb192a3a041bd90f7199e33247ba82cf140a1a548258ecd1966139c7a381e91ef221d484790fb21ba25147218e7ea1ef2c4c7718ddd1ff243dc5b387ab02ca3d1c3f6910ea1ef437465d8b1316ce2ddc5bd8e7f1c8633d47ba8a050d2a421c7668f470fda443a740d1fb1cbd300e74d85471806225c4c086f71cbe387465d8c9523f5300e6fa8dfb0c56) (ReplayFast.packedGroup 6 0x339c65a8aef02fa406c7978fd72216446c0598b5f134543963cd90871b8d390e69d90ee9c4b27442a38f5a9e83049c44291a11e82419439b4afd9bde0a4c2cd9197236f104c8438dc6a18337ac8d181651b8947f66768cb50c6e47f48608068a65b32d458c89b513a243040348f5a96bf421c5af4deb9c12397a6d4cda91ba14d165fc9344a3fb2c645b38fbd10ea1fb465f8ce11bd647f29a2d345180330047718ff7179e36bc77b932d21193dfe5d18bb508b541065b29040a00717047324da3a2b606440bc8da31a2639ea9a2d34515e2400c38084291bea37ec31591f11ad63dfc8db886115f939fe5b18ce121bb253c8854afd8f8a18ac0b28bff17d6340463c8fcf22e6003c6ed8ca9180638e46db4f7f8e0210a46fa8dfb0c56400c8f88af11da24acc71b919b236e12b47118f7f23361c042148df51bf618ac80191f115e23b449a28d6b256638dc8db8ff7163205943d5870108522ffc6808c7922e6376c71c91a11b6e2bf472c4f7f9bde0a4c2cd919717fe31e257ecd1f0e2e0e1489c4ff99b6e376a9a2d0030e0210a46fa91b717fe31e45e991889e972e7c5b48f4a99a71c042148df51bf618ac8f88af11da21c042148df517fe31e48c48b6702ca4afa801d0031dc63fdc6698b05179e36bc7f6908d191e46dc9a28ecb02ca3712801cee31fee4a747f68af11da238dc6698b05179e36bc8468c8f233646dc0b290031b8a3b2a801cbff1c46400a669cee31fee3fb471b91b715e2334c7688a771ff238dc914919b236e4b0c9028bcf1b5e3fb48468c8f1de22bf27fccecb1e2e35d46d28dda99a73b8c7fb8e370f5646ac6ba8da51bb546de8db8c011dc63fdc5e78daf265a4a1e8468ef69dd72da45884fc39632166c9a750c19dd2430c8608aef19ce3f0a916cb9f16de11f49168eeb222146de8db8af1250e3fdc7718701085237d46fd862b23e235ac6698ddd1ff2466c7bf8ba71752437473f8e251a022fac8b98ddb0c561f147fb8b190852388c4308fcf2446003c0468ca91c3a476c6018cbb269e36da7bfd2871fee3b8c5ff8c78a13334cc877534fa04e38e28b3c993212a3da431c8f6299a74a1c7fb8ee319a62bc49438ff71dc61c042148df51bf618ac8f88d6b256637747fc91b723362e9c5d4917322ce462486e8e7f1c4a4d3c38084291bea37ec7fb8ee32566466c31590991d363fdc7718ddd1ff2437438084291bea37ec315919b1c4605f465a84291efe390c04691daa69f478c175934f1bb63fdc6fa90e516ee18cc6f7534f9d363fec7314cd397fe31e27fdc63316ee37ba731c86117d63fdc9118d0521f6387284cccb522e6376c7fb8b191bea388c87286331bde166c23a909896ef166c65a8b1916c6339c8278b76a133465c84c8784a1cb21845f5924f1b6e38e40af8d311c3a34140469222a5cf42346474f7f96ca338c65a8ff71dc645cc6ed916710c210a46fa8ebd21f23e645988f7f1fae3cbc6f792e71b6e025c6a290e30c6621441c290e510fa398c7d78ffaa1f3339c4ee90871b8d448e79d8dee9d7b288c75e4b5f99c62dac88751599a32452a8f1d1fb1cbd4a1e8db8bcf1b5e4cb48468c8f23c64a1a86ccb9f0cb23d8a8f1ce3717fe48a463c919b17d61f1443091e31f9d4d165f587c510c23f3c0f68d931e5947fe680908f107247fa8f1cd010ee22b8c007914b1952300c6528e3902be34c46fc808d20f1377e4308f36a50f2c149438e37179e36bc996908d191e466c8db8ddf196a48a458c8b631de248142cd904f02be4afa6efcecb126e483c6d28dda9f8f21847e84ef19de218cc6aa8ce717d632d40818b43167e493c6528e3913d2264c0af908720b634c44ee841718f63aa424781bd1f8d4a1e71b9229179e36bc996908d191e466c8db8afd240a32d458c859b209e057c5b192be95fb38dc63e8ecb16ca2bf41a490d1257d2bf678b8da91ae93e661a490d11b8d31f6778863317d632d4922924f19493bc66ba8da51bb5493e430924f239d46de59b91b696ef057c6e3508f82f2225c77c4deb9bd6409e827815ea36f46dc7fb8ee3180246dc7fb8ee30e0210a46fa8af11bf618ac8f88ed1204e1c042148df5165e3fdc6fd862b1ca6378c709908f191246945d48ba716fa2ddc8cd8ef1165e3fdc7718701085237d46fd862b1ca6378c709908f19122bc48f88d6b2566466c63e84291bea37bc0bc8b671a023fdc7718ddd22e6376c8d2916717522e9c5be8b770c562c648d08e591f3204cc0bc8d0122e6376c77184291a464cec1488db713d238e44c9815f20b634c470e8e7b119e0de46c98ec11a9a0f7c57e8d45150631ec0de90e29f333a6c7cc92871a023fdc7718ddd1ff235441e591db1bbe260469f90dd1cfe38940468c531f5a38140975287a1f638744c092870826421c71c91fd1b6e35248f15027a36e3fdc7718bff18f13bc62cd829316ce34047718ddd16323fe47788ddf21ba16142f28e7f225238940af90871a76411c6e58061136e38747b58bef00fe114c6b08bc39f6213f47d651e39a3e1c5c89c52879ff21f2c5cf8ba11bbe383c9434e439632413c0af8dc49f332c648d08e59026605e46808bef21f638744c082db14323e647d8849ea1f734c40af8dc498fb2bc47fb8ee30e0210a46fa8dfb0c5647c46b58def2566433e3cd908702f218ac8b98ddb1c7236dc8678dc51d35))) (q (q (ReplayFast.packedGroup 6 0x45d46c28da51bb643a478b834921a2371a909ccd924254586600919b0e0245845fc90e4a2c3326c3158e531bc6458459d91ad235205948ba8429191e47846808d29162a326c3158b3b235a46a43d591af22e6376c5e38c971bca35ec60a8c0f187637d46919169178e325c6f28ff7167646b48d492b71c3a348c6808d29193618ac0b291af1c7645cc6ed8c15181e46ec6db91cf0ed240e469c8ec7230945a68b48e9d13a20a4c8da8def112e3cb472a91bb0ed22b7c17580ff1b6e36e481c8f11207a47348a851e1a2fe478459d91ad1b9246a28f0d1e122d1323e64d862b1ca6378c8b08b3b235a46a4647919ca54b2db495f51e99b7a3f9a647cb6702ca2c1a5e6cb2b165a1e72872d0e5180245d46c28bcd178e323c5e8919b17fe31e47718ff71c6e47a476b92a5247e1e7459990a922e21eac58a8bff18f23b548ba8d8516ce17a48d08e9d1f7a39bc4e88293033a48148448e0718e219fc79680091b7a4b147f15089a36a2dd48448b3f112e059461d8e390376476465291291aa6473c6b480091cc242d4705852b1f2634b407f8fa0a11343a46d28ddaa2e33b2c58a87ab16e245d42f48fbd22e236946ed50a998022f345e38c8f17a22ffc63c8ee31fee47a4854923ea3c32dc467091e09667466c6008bcd178e323c5e88bff18f23b8c7fb91e9247e2c548728e371dae45d46c292a50f3a36946ed90e9043e2ccc8448d231a0245d46c28da51bb643a476a8e67162a34a460a8c0f182630ec5b38cd31a46340476a91af1c7634a43cd908716ce15ac60a8c0f1c7247846528ce9051a473c74c876915be40e47888d35239a39d2669cdb11d6e0a4c8da9205112e334a844cecb16e245c47de879b211245d46d28ddb22e2361473f90e8966730045e68bc7191e2f445ff8c791dc63fdc8f4923f2153466c8728c0122ea36145ff8c791dc63fdc71b8ed7254a46e43ce9163162a45d46c28da51bb643a42dc92fb0f36421c6164c5d9a0a34e47ff50e5a1ca3fdc7718bff18f143965fc8c0121ca2f345e38c8f17a231746008e37160a42a45ff919b1666348c6808d2916ce31e458c8ed522ea361460a8c0f179a30446d28ddb21d245943d58165256e46846ae8db11d6e38e46fc8caf1cde48140ce8ca5239e0a34004876915be39846de90b71e4640e46548f110a5643fc69e8e7b194240f46318c651ab23e9c2309211236945966918d011a522d9c58c8ed5182a303c6098c3b1cce45946ae8eb7240a46d444b8cd296673b2c8ba8d851b4a376c74590e899a739547858c0905d603fc004876915be42f481c8c1f22ad45968d78e3b0ad63054607879b1546421c6988f0b1bf21da481c8d391d8e3a62854cc011c6e2dd476591751b0a3a2c8748da51bb543968728ff71dc62ffc63c50e597f230045e68bc7191e2f4462e8c0122ea2d9c6c28ce721ca46ac87490a91bb531768f4923e98032fe46005345857e3ce447487f52075367e66c8d9e9803300438084291bea4d1462e8c7922ca37ec3158cd3166647c46b592b31c6e3fdc8cd8ffb231234043e28beb0c5645cc6ed8ddd085221847e7800f03da32a46c98c0323ee49046db8e9b19b6406c87d933d21813fee9a28c5d180231e46ee92b316661c042148df522ca37ec31591f11ad6466c71b8df51ff62fac7fb8b2f1cc621847e781ed1b26157c8834e639d36398c87d8f2f1c3a03fc8604f2f99c62d9487c8f991e5d334e8cd934518021c042148df518ba31e48b28dfb256638dc31591f116663b446699189232e35ac6ee8e2316ce3fdc6fa8ce115fa43ec70e8b6716322df45bc90cf1e8226048d08e251cb243044ba890b052203fc7188f9ea32f340462e8c79166618ac8f88d6b25661c042148e9b1a46157c7608adf1952388c5b38b1922e6376c6fa91971a463fdc0bc8e7b267638748ed8db719764d3a8cbcdef0526166c8cb8a8b1d9a46da669c701085237d49a28c5d180231e48b28d471bf618ac8f88b331da235ac9598e372336377466991a516ce3fdc58c8b7d165e2de46fa932d19ce2ddc72f90e51bde46847a08e591baa47f474d4dd592ea242c148855f220e37547ec4c0197f230026d4cda9191130067718ff718023fb457890711da22f3c6d7908d191e218494e8e3717d6466c61991f91bd63b8c7fb8c011fda2bc48388ed123f22d8c5e78daf211a323c71b919b19ce383c65a8beb1de2493c7148fc31949383e7658f991e2e35d46d28dda9bd72c146808c7d1f9e003c0f68ca91b26300c9208ca51d960fd44f48cdb24523b5458c8af315e218f480d8b311c7205944c9815f1dd2416c59a8d31113a2cfc6fc8f8901fe33146f58fc3269e481465783cb1c1e324a8fccb631fee2f3c6d78c011fda4234647919b16321f143198b051c5232d4673859b209e057c6e34bb9a39e34745dc4f758dee393a6f5cb65221a367c6f551e39952300a8f7c49723dd31f65f587c524453bc67788c7c9bd739046f591e31c3e3852838cb6723363b8c8388e291fee300471b8f7516ce166c58c879b1546421c8278ccd1b8d3dd66ae8d751b4a376a838cc011dc63fdc94e8e3720e22c146808bcf1b5e3fb48468c8f02f248a48cd8f751d9647e499d90f7194941c660090a91bb641c46ba4d199a32385a7a0cd5302663d0472c4e8982f22c643d592b72342387472c898105b639ec0998e889e5f) (ReplayFast.packedGroup 6 0x38ce5f78bff184a39ac71c8db91b6e34748e7838500121da456f8e611b26456c788852b1c3a38cc6748e571976382c5898bef16c622a434890071aa207a42c291291ad22e2c5c78b8d17b608046b08b511fd63fc49068cad0aa6438a72bc56b1cce18f486d8839226e342c6508e570a323a648fd4e579cae40f46328fa69c672d8c6e35199a33237d467d8d851c6637d46c28dad1b0a37d46008fed1ba237ec7fb8def1bb618ac64b91a89b5b36b498991872566264c0af90870f3627746fd862b17fa2fec77b8e371bde2cac5b18afb24760cac0dd81c91e9e3fcc77a85b924ae15e496052b396c64afa719d1791bb637428cccb051bde37ec315923b207e35dc768903f1aee475c7fb8c0122c62fbc589919902ca057c7338dcb0c7a38746828a191f620ac45bf8e32a3332d8c7be4e33a0c2376264bccb519ce2fbc64b81651326057c8438e6720b6277431e8ea91ac2212c5118e1d21b6341450c9135229638cc3b49199239e37646db86dd0eda165c4f492b3269e331c5ae8cc0992f339c5b18dc699f735dc76891d7166e33ec6738b631dae371a67dcaa51ad53fc66838c55217940366448dd11bb62d8c7358b250272394c6f190eb22c62c4c7de90f70f561e6c5518db71c82399c8438d1d0c7a30b46648ccd209e35cc6ec8b1118aa382471d8e151d8a3a1c73a4d7396c62d3c5c38b89225208547774c2d8f36421c5b18dc6a30f2cb48c38bcaa2f336946fd8e9aa487490c6c28df522f22a946738df5165630b44c9908720b637ec3158bfb242e00248e78db70b2e217c4f48c7b256633149228d7316822e648064dad9b5a46a2616caa5185a38e40358c9f1fe233ec7f9800921d6473c6518de2a48736146738df5180232d46fd862b248605948438e672352277431e8b251d5235845f78b7f1bb21a7464b8e1d1a0a286469f8bc2a487339c5b18dc6992f2fbc6b0810f21b620e498e51a99c26394c6f151ad8d3a1e028bcce131bc637ec8bc508d9aee42346bb8ed1166e475c76b92a4a11b2a946b552b390be3e2276bc993210e1e6c8d58b34a5f337446ba8d85165a3b442dc8d6b154a4be43cd9087254945865e78daf1c6e458476b92b3262635d4768908d1dee4be43cd908725492cee7718ff7160a3b8c7fb8e3722c23b5c6738ee31fee36bc5e793131aea3b4484685b91dee4be43cd90871e654ace76b93131aea16e476851619b4a376a600c701085230048b092b3167646b48d4816522ea325c921917e9e4f0894898519d92ea3f7a64bcdf5167646b48d48165178e325c6f2919d1e4e37bc5b18f7ca33b326c3158e531bc62cec8d691a9160e4672959cbf925654cae7208e1f24f23e849958e14a5674acc71b8ff71dc62ffc63c5277974649da921cce116d6371a959d2b31dc63fdc9218ecb22ae05946e25157a5663b8c7fb8c0124863b2c8b09157240a45d46c290e51daa466c6d28ddb21d2253c8d78e3b16ca2fac6708e7d1b8a4434885815f210e4c8c9288b3f168249e419c931b1bf234c45e681bb1166403293cc56b245e3a6462c9278a48745849219157240a30048728beb1a0234a45ff8ed5182a303c61f8c11182630ec6918b631eee059471c8ca5239e0a34004876915be36f485c90bd22963c446308c1f1942453c81e8f1918c63f8a7bbcd011a5246bc6078c130ad638ec7bb8ce919b63a6465291cf00121da485e8c1f22953dde8d78e3b0ad6348c6808d29182a303c6098c3b1eee3cb400487691cc242f48a59039183e318489f8e991af203fc55b92ba9eef15ac7858d29182a303c60980090ed242f48a5903916c2307c6308d6319ae3a646bc93291eed490e8ab9205180243948b08d0125663b8c7fb8ed523362dd47658ce116d6490c6938d1f194a2c7c0b28dc6963f2dac6708d29235e45d46c28c0f182615ac6d28e3b1bb63a648748f7704163ba458f889d245e4432921cb6b19c2490c0b28dc6a48745d46c29243235e38ec720856b17d634046948c15181e304c6708b6b245a38546288b1f261e3ff46bc8d631072286468d8ba325764c8c6fc8cd71b6a11d417885c11ebd455e9598ee31fee439476a91611802455c0b28a771e4e3b2c9588d1f1c723292958d1751b0a4ac46558ce116c639fc4a782f1221a46d41b08beb1a0246c437b8f95204a233a958d0e91b4a376a655c36117d634046555157a5663b8c7fb90e518023b548d7916122ea36142b58da51c76376c8748f2716c63b2c670894f22ae349c74c92b10692434476352b1a35e38ec2b58beb221a4c8c91782eb2561455e76a91af1c760d845f58d01181e304c8ab836117d634046948c9115c6003c8a590371952358c5b08c611f2a1bdc84b5157a21a4c8c655c897192232ac7ca4f2786c22fac6808d29182a303c6098bc71876348c7938ec100121da456f90bd229640e46548c61183e39ec8ab52d3998a32d490d8bcc96470ddc7b54fb79a72255c7164d979ede12ec7b64b0782ca2d8c58350e597f24392916c7e51c3e48b2872d0e51fee3b8c5ff8c78a1cb3b546008bff1c6e2c1463c90e51b2e45846008e3722ea36146d28ddb21d246bc7338e3b0ad6339c5f5909d194a217c71c859713d2264c843905b13ba31ec7c48d6f198a49147db81031ac246d45918d6105fa4c6c6fc4b239d3234946948c0f18262c8c7858c1f25a543967658b6b19ce)) (q (ReplayFast.packedGroup 6 0x42ec9aa4ee39c0e2d8c77190211c2a4b9471f8d4f22fa14448438f7ca2fb45f46b38e2323f63cb43b48009217236f475890331b1a47ec1b08c3d18722fac6808fd31e06452a8bec365164a22fa71fce3b234615ac9aa85e5169e4b54670911113263ba444e8e3f1c7649fc6f18c8b190e2f548be8e3b24a24bf48d9517da21a2d0c5e54e3f9c7e4254211815f25aa4b9471d927f1bc645f459691a318f24d545d192e324f249448d9833917d64c6c955923325de471c4fc8d3123963d5a71fcd791cda380c93c925123660ce417591a6a5c73ba444e815f19da2cf4971910ca04338ec93f8de322fa2cb48d185e5169e408471d856b0bca30ac6138c391e5a00243b48eb1215a3c8c71f85e50fca2e7c8148dd301263ba47754e3fa50a38fc8148bed12f6358c7e98b6118c2029c6bc8f0922b64bbc6ee923310d24bcc1f29090a0434b546768ce11c3e444459e815f1dd222748868e03025a40845ce8eee97ff2ffc90d51a7a656469a6eecdf11bb938be5ff8e2f233e4832919cbff246537f65ff87011bfa2c7486d4dd797fe375a70ace15234d468e8d191a6a1cf45ec8734c5f97fe317a800cbff200141e65ff9078a07b2ffc81e4c7797fe31da91ccbff1c5d38ee71d91a698f32ffc63c4ca797fe329a771cb6302ca3df2972d2e5250945f66438bd516562f2a596cc8717aa2cb45e54cff9fc63cac61082fb1fa542ee5b181651ef94c0e6708b6b22212f266708b6b1b8d41fe1788bcaa3f747ec83f91a717fe47ec6b68c8717aa2f2499a8f0b001242bc67e930302ca364c4c880092176382c85990ad1d621da467f8b6f1b8e2ffc6438ce722fa3b8c5ff8bd5190e339c81f90eb1bc6333c5b78d8d1ada329c2148e5d1c0e394c315821d1fee48e40b28c29187a309c28c8f931f4e3e846b491291a924a2c606850d181604fc7e9910318321902945cbff22f6321c81f8ca70852439c945883916562cb48ee9304a47348e49a88bed1db236045ce91c922b64a82771cc791dc63fdc10e862b1d2533fe0b28cfea60715ac73391a31cba38ec93f803f1bc643ac81f8ce726064ce48d9899321a226548a7851908363a649198d710cbe445a8a7d1a71cce38ec93f8de3260646cc7858d9313222b7c6fb80091d621da46128c391f422fac41c82eb1fa6453c73a8389256a345c85e507fa34e321c5ea8b6f20fe40fc8758de31c7649fc0b2903519c2371a706d1a71c7649fc0b292d519c24ce283fcb6f20fe059495f507fa34e399c72e8e3b25aa49fc6f19288a22f1d347364e93990e40fc5ea923aa6a32ffc65384291bea4d4486f4cffa34e38ec6438bd519fe381c99c8e9319ce445a67fd07f19fd3a4e5ff8e5d267233a48c28c791dc63fdc10e862b1ca54cd68d38c8717aa335499a91a717fe349466a8d131d26469c66a8e3b24fe059499c4e939bc645ac9818b6f19fe381c72e9339007e46cc71d8c7902ca264c0af8ee921a215ac04989951d323a4c3a68b9d19e235c47da8f611eaa41449198d6103fe23dc6b18e0d18ee102c7374e93a34e38ec6bc8e6d1d26197c942842125894cd681f90eb1bc638ec93f816526714b165cf8f5499ff39040b28cff18dd4ce601f8af8a607322c6438bd502062f2a8fdd1fb1cba399c0b28b6326064ce48fd8e5d1c0e31c45b18bc91d6236f48578cfd258a4cd299cc0091e1633546e35303990e2f5472e8e6702ca4c0c5b18e5d1cce059495f5303a07e43ac6f18dc520694a266458c8717aa24dc5e551fb990e2f548fd8e67251231c40b28ee31fee08743158e531bc643ac81f8bf91ca6378c6458c871b0a3c345ea8e1317d624dc96a930324ce00246b48eb11b7a4ce28fdcbf9234e321c5ea91fb21d640fc6738e3b191636147098beb020624dc93891b325aa15ac72093091c2a0ccc6d68bff190e40fc645893725aa2fac984833302062f2475890af1fa633f417d8fe31ad21cbc1f5929526363a64868923305fa198465b8ea89b5b002488388490abe3a4463651fb9bc64b468d3917b17f238ec93f8c8725a2439c938903e971b1a748775149a56e38428b6cb9d22d92e261469108970f2e1c5c49148a52305949488f32a02f2d8c7d54b3b96763e126dfcd37189a36fa8a4cb63197e05948889129199e332410a91491602405a5c7c65f1caf0cc475c4c1b9092442284cd02d21314b6665d800b19ea250c96c4e3396de00fc7aa500d8cbe10847aa51d79fa62f5c648508d96de14048884af996de444287ed10910923f826f2c57b1a4e3e12914c7c51f8d3b5687989629e9725547a54f019a4a3c2a748cc4f1fcd39ae5b4874d23a93b466bb8ed09c1336148bc8ddb1ba1486e7178e070c793bb65968b2b10be362c6628cb524363bb28d3cddd234e30047048e6aa2f7218c6f1917b1e023a426eecddd1dc63fdc76a8de524512bde57b8af3154a2be487e52f99c0e391e5ea8e471801458662a8bef1b321e028d4ca1917de36648305287979e36bc9435145a1e2451259dd0ef0b4146666fa91991bea2cec8d48df522c23fdc97c8ddb211a45e48c39242a35332245828ff71bf636a43158e9b247640fc6bb8ed1235240fc6bb91d7184a32246e88ddb1bea37ec3158c01027240348b18b43167e2d1441f8bff1ad62fbc71981651cce18f486d883916fe37646838c550d3a1e0460d82b11a223984841856f1d81) (q (ReplayFast.packedGroup 6 0x264c83190590c4e2e5470d843904022c646988e2316aa1f2c5da911e9d5b3db459f8ead21a2015c833905d20b2057c6e5904f19623f147008bbb1726407c1008bb3176a264c0af8dcb15e62c3c774889d2216425421190d100ae01a4823906323462c0c65c8cb5166a3a047568b4120ca39c484a842302be411c4c9906302da3d5c1068c269ce33f147b5820d184d41964c98b0f212a108c86880571dd2229c83290631ce20c7c8718fc502da3d0c21c8f56962f404465c8b17209e2bbc7018ee725c6407c8aa8bb720a92c0684a842321a2015c4c9905902be3dac7ab8b95110208047e28b531b952bbe5818af315e22bbc6708b6b169e05944c98be92346482c65990950846434402b90631dd2057c676859b16020ed47388bb1228e16142f28b3107ea3e245928457143e3dbc77488a7132641a4832816523464254868815f0872140c4c2901d177606f480f911d17663d0c43a8eee9edf3dbc82f905b173205b488c8c7a9edf3dbc7e281bd203a0c7c5de90191766407a7c4cce115e62bc47c48cd920353e267738b3113d238e41fa81651326057c77490d1212a468c82d906320ca372c44e8069114e015c2118b351d023c5c5a28b41167e3e2463d8cc517763f0c736920b1ce2009c2f28b93173206f47a18fc508723dba5d8cdcb234633b482790550eda2ec459090f4984f386c71187caa1c742542118ee9114e3dac7b6850308712fa68d18027164306ac7364ba99d6e3b42932cce9012e3aa25d3cba71752499264fcb6d064a33a48884ddf8c66377a712cc4f1e5540be8178d991aae223a59ecc6f230a2ffa5abc4a1207a313c7f052e396ca353c9714b5b96b62d5c59e531d966e4c725a5cd67169547be5d391ee97730a345dc518b97de114c8c553159ace4c5277ecd431ada3bf2769cb691ada3b4a7dbcd25137a3eda5b8cb71162a38928f3cb1323cd367e5b28d9e9f9b327c7e6513b998644ea7a9cb211ea545365fa914ca1ff2fa487f4d5797d2355a6adcb7b1ab532c65bd8cb098e331c431e4e079c0e18f26fcd0e31bf136fe2bd8dbe9fdf0fb47f7522397d6488a6f2cd371bc94b4e42f92d298fb340463e51ff97de47fa767cd1f1d9d46365b4918ca3ab2da48ea4eb796ce3ada5c7c713171d3b9e66c8ee69efb2d8c7be51a1962a4682588cb69162140562c29014a2c7339c6e351c9973a47228e6cd212399484e5b292129cbb39748b151e596d6479272ece5d15ed35ae6bb8d6a9853391c73381651d8d46f672391bd194944b683a90791a6a44b28efcd0108a6477a640d239190218f2951c56b1af238ea61cc56b234638aa735cb9d1cd530f62148e1c98033b9460051fb95be37dc7c2506b87ee3e3a672cce50356380a643c2f102fa439e873903e9cbb40fc59590e797f2439a993d3272285392619c8fa69dcb3b945fc8e489dcb3b9472e8c8717d641ac7728e5d16d633848fd8c3d18723244571800f21464a8c648800f1c422b8c6cc8c29184e4abc74f8f3b1ac21bdc4c08a931ad248cc9428b6b19c230ac6138c5112f641fc6f18e3b24fe0594893507fa0fe46cc76c8e671c0e3604637802724ed4a1694292ab25de322c6f1907f2366399c70381651d8e31ba951d2a326aa2dac670907f1bc6494c0b285e522214a8e9518d011e26452c78c82eb25aa31b2643cc8725a2378a643cc8717aa43ac944903ea54746cc73381651b8d322e6458c39254638ec6ee927f0efe145c2eb8a01232a3de44978c76a0d7397477291fb190e2f548358ee51c1a45aa835ce1518e241ac6f190eb20fe4a2481f91b326662d6424f8d8f204145ae6438bd522d62dac6708c8b17962d0c01f911113263ba444e920b221938367728e5d1a9e38346f14e5d9dca397462f8c711cba381c73c920716e6399c48d816519c200fc770929b1d1a2e745cb8f5498bf3b948fd8e5d1c0e317c5d28d81189e399c0b28fcb1bda3cac6b4930298bf39747038e791cce05946be92d51ad24c0a96acfcb057e37b47f14b2798a22c9a789cd2706724084789800e9dcb3b948fd8c8717aa4b548fd8c5ea5ab4b5464693131d3608745f58c91001e38846538e5d1c0e4cd45b18beb1922003c6548bd51cba394c6f190eb1cce05947868ddb190e3eac9338db7207e34848c886f717914cd699a8c6e994f329c2148df51852309c6b485e522454cd672e8e6702ca3b1a62fcfcb1b26317c7e884d9220d3f2e0f68beb1921317e6f68c2515c63c2c8838d0f0abe317c5f58c4f1d22068c81b4ee59dca38546388e411afe397496a906b1bc62f54875816523f6321c81081ed1f964cd4902903f0bca499a99acd931e5940865f58c909f972fac7e54ee59dca2fac7e5d1fb185230f46138c3919223a7c0078e2121463cec28e8fca9dcb00fc7728e6702ca4b92772ce5d26aa4b5477291fb20424cd478580091d622fac64850219cba2dbc81053339c2a31c47208e5d02ca4d542f29302a0ff322c6438bd520fd3abe4be8dbd1bee18449998eaea3f747ec1b08ca7085237d46438bd51dc639747338165262642ec6f7821d1c7e371467f8e9a9c7f399c0b292e49793397465384291bea42ec6f7821d190e2f549898e6702ca2f2474d8cff25cb2d8c2c2912899ff3cb40048dbd1d6235a401f8cff18e142ee72e8e6702ca2d8c7be4ee3a3f60d849aa8d471a86322c7718e4106c2) (ReplayFast.packedGroup 6 0x2ff686d883917fa44ca890ce41196545767728c67154a390497c93131da22c4c6d28ddb1aea3d3421491a31a8e45748cc5043954a3d342148e4125f232d465d8da91c3a286463e4d7398ce2a945898b630f362a8c84f9087209e33246b9516f98ce05e45b38aa5197e38ec2b58b8118aa1a742c2916f2252264c0af8f532086413c8908f751d3233d467490549d5f39046594ea1941643ba7fccff91911390e62b869d1c8538ce62990eea2bf3b947a684291bea376c6d285e51bde38da57ad25b19c244428b7cc011c8200fc70a8c511c0e38ec2b58b7f0436376474c869d1ee9429e1f28b9d16d2024c54c8f549caf025c72b4bfb99ce2d8c88852439dd2024c7aa4be39a0e2f8a5facd691c8238ec2b5803f1c2a31447428d2504363a625f8cf4d085237d4720803f0bca38547628dee971b315469b8b8c9d0b0afc90c8e851fc12f8e3b48be317e22fd481c4cdfa0b6337c8d18039091e3e446638cf11e1e39b25fed0ad0f01319e7728c671e9a10a46fa8e4125f235ac90b8e09001249047728bfd1c824be47a684291bea37ec3158e5317f22edc6ed8c671ad638247f890df1fee378c8759187248640fa5fecee51c824be47a684291bea319c6b58e0917f22ff45fd90a7001e485c00488cf0cce3fc486f91a322de3b9472092f917fa2fec57a86eb242e00249208cfca2df45bc8af9198a2df2fe46918d01239e45ba633d25b1b8942067729080976f390497c8dd11b0a35aa931c2f124c53fc67728e4125f22f3c6d78fed25cd49ee7208e3b1e9a10a46fa90df24f62fb46288e751e563f9c69584c90e9232cc7f88c432281420e54c8be6a1032ff45fd9080a5c74b8c6838c51184a2fbc9098f2b06663984841856f220d4b8e7728ecb24b637128aace3b0ad640447638e98a427310c6228c511c76484c73a8ea50abe0ccc7309106a4272fbc2298e050ffe1e028e9ce4125f220fc6e64f4d9c82468c5ff513797de20e47a69136a3a3225c8e84e5da1d63972595d03f1ad5482e595920aa3a33b9417591d11f4218cc90b8610a3a32fac1758fa10c223ac46484b6f9ad2316428e874f196639e46be8bbd0aea238c65691c11fca3b946598d7f0852390448d8b9f16de3b2c6e98ff712aa39641758dd79bae30847d091d323a1375e93987a11f4147068e08c00995b3b943a78cb31afe10a46fa8e41123635a46568dfb247d32b63a78cb318b239e46be8e4112362e7c6b48ed30e9e147432c8cac9aff35fc5bf8dd6995b30045bf8cad1fcb0bac6c1cfa10a563984780523f9dca2e7c74d8c7f16de374c0ce8ed11c122f465e38bd1247e360a676ce1518e235fc91c522f8eca066c87f8fdc969f3b9471b9313250d32ce6598c00962f2ebc73a8e3aa4f330045cf8ba118e23762726cd070ee207b483c8d2b1a763932905cbcb1ad548866008c3b18e24882586cee51a02485c5869190a02330047208e070af62dfc6ec4ff99ff2374278dcee502ca39048d18bff085237d46fd862b1ca6378c8c38993166a483e72092f91656483a6bbccbf196a415292dc16524b6461e7728e4123462ffc2148df525f2461c6bb525b980205947208e0724b63c6c86d525b9dca059472091a317fe10a46fa8dfb0c56394c6f18ce116d638ec97c90d124b60bc41398bcb15ee404278dcf1b24162a946b5520b98023b940b28e4125f2468c5ff84291bea37ec3158e531bc643ac5bf8e071bb23c6c5528ce116d638ec774889d13262f2c78b894f242e39748868779241649e470a8b5b86723792907cbcb15ed3c6e6008f1b02ca39042b58c391c763914703920f21b62d6c70a8b17169e48bc6768339189a15ec6f28779217e36f44c88fe499db2dfc6ec4b4f82ca38ec78d8c390ad635e48d18af315e233845b58b4f1dd22274868815f19da4434909894f22aa404465c9055176e4b8a7f2cfe518ce3e9a5adc1651e3630e42b58e3b1af22bcc5788ce116d62d3c7748093113a468c0af8ced1a9e387c5ce910d16b63bbc4b08e32a41f2bcc5788ce116d605948d190d124b60bc41399010962f2dfc6008ee502ca390471d92f923463c6c5ff84291bea37ec3158c390ad635e47038b1715e62bc46708b6b169e3ba444e90d102be33b46ec920f1802059478d8c390ad6390471d8e451c0e376462691a3162e2bcc5788b6b1dd22274868922f0af63a8473f8b372021483e88a910d2426253c8aa9011241e32e450f8ddb20aa36a46db8cf11c6e3a646f78d210a3236fa750cee502ca39048d18bff085237d497c873d1d4236a471b8def0a323abc7954cb39c0e488261ccc591c8a38ea78dcba516fe30045b58ce11dd2227478d81231d42059472089932346380c9058e15187210a46598b1719ca15ac9518e071c76376486d8e990af6469c19c8de50ef236f457751a79dca059472092f91bea057c6d48e371fee37bc28c91a71262132470e8d3121bd3a865798af11dd222740b291a321a23a8450f901095df313c7954b1795e62bc46708b4f1dd222740b291a321a2057c6768b171dd222746708b6b129e4434577816513262fa48d1920b1cfe2d041788f1700d23a0445390590b0a17945808b2516a62c64100898508712c9684a84230bca3ba444e8ce116d6253c8868aef164a01a47408e7f05e22d044c981652346482c2c28f1717d22c047568af11dd2229c0af904d208e))))) (q (q (q (ReplayFast.packedGroup 6 0x4be486f8e371fda36947688ddb253a3b946338aa52676390497c8f4d085237d486f8fed1da238dc6d28ddb22422d8c5fc8d7521860ccc730909ea53b2fe494e8d751dda3d342148df521be38ec5f880091b7a3ad48f490c49d6b3b947a684291bea437c5f880091b7a390497c8c67154a4cec7f68ed116263ad45b190e119f23b7472c9209189a3aba776ce151dda319c5528af3230e468c76b8bfa9ddb36a46918f2d15be32a40048b0d112e438467c8db297e344845f88ee518ce2a9499d8e4125f23fb47688e371b4a376c8908b63213e35d25f8c197220d427e7858f2d19aa2c1484f91aaa187390401f8e151ad238ec862cfe31c4a0afc73a533b98ce2fac8eb8c0117d639047038b3921b6448471d8ae303da364c78591071a22157c8a582eb1ce92ce67a684291bea390497c8b391dd24cec7728b39218a430c5f88c671e9a10a46fa8e4125f235a401f85e51c2a31f471b8eed1b4a376c6e64b399dca39047a684291bea4be45f88b3917d644846338aa515e6461c8d18f451ad200fc2f28e1518fa38dc94e92e3202643843198d9d249e2c146528cb5020649127a2cf4d085237d472092f926763b9472092f917e22ce45f58c6710c244845528af3230e468c4c990d1212a416c3308f4502be412c7208f4d085237d45f88beb18ce3fdc86f8efd18023d342148df521be264c0498e4117e22fac5b18c671c0e38ec8d1856b1ed2429c8018d791cda37bc62b84211bbe3d545718b9b1b32376422991ac9dfb385477e86331bde475c5f88c5117d6319c552877115c607b48378d991bda33dc75d85f29dfb3d342148df521be2fc462891211fee2fac6338861154a3bf46dd91e915c637bc8168d9919ee484c6974f459c6e4a7459a8eed1c2a3da48538e6d084228d43538fd31e8a07b46c991cf0cde329263ec86121be37bc3198efca6772fec80b933b21be31f46e88ddb1dca319c5fd901726763d342148df517e22fac5b191211bf618ac71d856b1b7236dc9278bd91f723a548884c7d97e22fac63388611a86448471d8c8918fa1f14229923d0abe39d299dcee517e244846338e37160a32943e28d0126753bb6772912117e2390497c8e371e9a10a46fa8beb18ce21849718eed1dca2a9492f80091d623f3c3e28b05196a339c7ae525f9dca3cb47858b0519aa32d47ae4eeda1c218cc6ce924f160a32940818eec9ebb288c75452e39c824b8c6594ebba5b6355a59ccee51e9a10a46fa912117e22ce471b8ebb21bd2ce659c8e4125f236946ed8dcc97e32fe47728bf116c644847208f4d085237d471d92f90ad63d746c28fed1ba2437c6ed925f00121da46de91df1cea35e45fa8d7322223d342148df521be44845fa8e411dd2429c7528e149ebb2fc45b18c67154a2bcc8c391a31da22c4c7ae91d31bb647cc6008f4d085237d486f8c67154a2c4c5b18e411c0e33e46168def1992333466d916ea3e72ea48f98ee52242319c7a684291bea37ec3158e3b0ad633a466d8e991b7236dc38b8fb9166e3c6a8f9cb3720a63c6c8f9910f06f6402a8e9cc011e9a10a46fa8f5d21be319c5528b1316c6390497c8e07234635d48e98b3725f643dc67c8c2d1bde3324666916e9ae73b948908c671e9a10a46fa8dfb0c5638ec2b58ce919b63a646db83850e2e04a45dc516fa2de35cc6ec4f5d9dca319c5528b1316c6448472092f91e9a10a46fa8e3b234615ac71b929d1b4a34046ed8d7523a64bec87b8cf9185a329467483850e2e4cec8e78bb91d3205e43b4812921c2477c73a4bf19dca2d8c8908d4f18ce2a947a684291bea390497c91a317f2466486f8e371fda2c146d28ed119ce376c589909f175235d27dccc67070a448468e8f4d085237d486f8e411c76442456f8f111f7204a473a8cb317e24b9292fcf2d22413af68908d231a02452c3b48f0aa2433b948908ecb24b63712911cd0501fe488a8a6d14d207144867728f4d085237d46fd91211d36496c6e2527b8e9e32ca8f4ce4119f723a465950439b0a3b444308c7ca007159c841515fa2be2bd263ecd85191231f47684cf79e9a10a471d856b1ac6114c50c8d791c3a33dc1da8cbb200544866008c67154a3d342148df5224237bc72092f92626410c7688bf91b4a376c6ba8b1316ce437c5f78ff71c0e468c67d8cf91b523adc6d98edd1a02436c70a8e591072314433f91e92265410e6008f4d085237d48908def1c824be45fc8da51bb635d486f8bef1fee319c7038861208649ec6338f4d085237d443091211bde390497c8bf91b4a376c6ba8aa51d7a319c7fb8f4d085237d486f8861208644846f78aa51c7615ac6b18453143235e470e83b50b8239dc50290870bca4b9275ecc7d1b52040c75e527ba1b620e463e91d71b522b8c0f6915b1bda387493d884b1c2a339c7ae925ea24330047728e411e9a10a46fa90df17de3fdc6338e071c764be42b5912118aa1a748ae88610c663cdc3b88ae3001e07b48378d99235245847108ded12f638746b1883908a6355c86d8e751af204cc9a28cf716c63cec70a8d690e9e2a649408b9d21ae3d528aecc011e9a10a46fa90df22421a7462a8bef17f2390470392f922ba36a46808bfd1c824be45fc8da51bb635d49898ed118ce2a945898ba91c824be46338bf91e9a10a46fa90df22ba36a40bc91210d3a315471d856b0f36421c7ba8ec71d31) (ReplayFast.packedGroup 6 0x4cec5528b19196a413c6a88bdaa48736a46938de91c824be45864b17962e390470391d121b6430c5b4933b173e4be428c927b1f0a349c6d4803f17f62a649214b179bde1f9453f908301263ba49724bbd96d2335401f8b38a18700fc8618bbd16d24cec5cf8b170fca374c0498ee91dd52c5e8618b1716d22ce42b58e411c76197c74c8e0723a2436c92d8cd51e9a10a46fa8e4125f2336c6738b6f1bde38dc5a78ff11d9632946d48717067239141bc8d93239d391699d8b19199a33547a684291f4a340c642904e96df34d47a684291bea37ec72092f926762dbc28c8f85000a37a4722929d1d3632946d4871702f23be2722c0051cc23c2a861c03f2186496c7208e0723a2436c71d8e452346415c7558b7f1bb216142b5874d1d3234dc54c933b1e9a10a46fa92f922ce49ec6f78e29169e3b2c58c8d2519a22ed40048adf0016321485b8f231bee47b458890ff1c5a3edc4c98d6f18c631946d38f8f1aa60d646ac8e58a2cf15ac7208e3b2346415c3a68e991c0e2dfc6ec8d371d5639148e890db24b6459c7208e3b1c8a381c8e890db24b6468c82b8eab16fe376454c856b0e9a3a6499d8f4d085237d46fd8b19176a354400591ed16223ba40498b3b1a4a4a74765923f1bde18cc4308bdb1c9e30847644b3b9a6e3d342148df51bf64cec59d8f8518421de40028eb11cc2486494e8ecb247e377c6f75167954a459c7bf50c39c464cea8b3cd2525393dfe7a684291bea390497c8aa5169e4a746f78cd10a3247ea5dacbb5208e411499d8b9f230e3dfc3e589551c3547b628c878d23d93aae5b4933b15323aac0498ee90b0a3af28e8d1a323a215d41f29056a3a34cec32c8b69173e468c8e886f320ae10848b38eea9d7b29fc5b49128a3a3468c99d8659173e474482b8b690842459c77551d196d24cec5cf9051199e468c32c8a9922ce00fc770c5851dc13f96824904b1e9a10a471d933b0ad634e469a8e1d1af2387e0058cbb23dd3f0e90b8d5b85d64502907cf4d085237d46fd862b1ca6378c9074fe9a092412c73285711ab63fa28afca0b21e537e672092f91e9a10a46fa8dfb0c56394c6f190eb165540567a684291c764cec2b58cd71a7234d470e8d79092e414257ac3391c823e1469b8cb2a4b72d9492d8ce11b8d2ede6f48004a0d71f144308beb1f9d33466929218a04f31342148e1d1b4e34fc1128fa90c221e846de8d8d1fc231147d6520ba4160cc48138aa4a41710043008331230e390497c8f4d085237d46fd862b1ca6378c90590eb1fe633447e6906b13263b1a668cb1708024cec58c859b176e3342806cb692019409e7208e07204e1adc86d8b1716fe3764629802309b611746b0933b0b362c642008f4d085237d46fd8ce916c62bd480a85851bf2264c0af8e9b22be416c8278fc3198a3c3c6524bb79e9a10a42008df51bf62edc6ed8da516c633a457a8df91d35409e99d859b16321004668506b916641aa668cb6319d244440af90d1209e26546688bbaa53b3d342148df522f24a725ddcfb517763dca7e1cf4d1f863fdc57a8eca9f87347c2148e1d1b4e3004681804303223e928afcd551c823d342148df51bf64be46448da91ba2457c74d4df99c822ce470a8e070d6e436c01184db08ba35846278c391bf23fe47e1871b21a2405a6fcd33b1c823d3421492f91e161da456f8ca9180238746fc8ff71c6e2d3c7f88da91632166c5418fa5222232f48134c019a7a24c48a94fc3a67639047a684291bea37ec3158e531bc64be46918ff91cba29647e189e9198a3c3a7fccf4d085237d46fd862b1c824be46918d1d1ff133ce67983cb19813e0672092f91f021a9c6e64b35a30e468c0818091166949ee720927a9c13053c59d4ee59dca38228bccee522f1466677291989fdb3b947f64b059dca2c1290bcee5242d2bfe7728afea1b7436c60051c3a38630026fdcee51bf540ee772903a98833b946204dd99bb2300271ecee51c7938de7728e369d973b947654c67a6763d3421486f7029e321276acc01267639047038d5107963eb476a8dd8967330042b58e411c7630e459c8e9908424cec5cf8e0718ce387c210933b173e468c32c91672221387e86d83391c3e024c77491109c3f374c7aa87e51c3e3f948e84c6798023b947208e0726762e7c61c842118ce374c32c90db1c763d5470f87e50ad62ce474c8f4d085237d475e8c011c82381c99d8b9f187210846338dd30cb2436c7aa8e3b0fca06742b58b391d323d342148aa5163244440af8d31218632d4827909f0a321e34642509f98023b947208e07154a4cec1e58dd918a6354471d8e1f1a6a3d342148df51bf6427c6008e411c0e4cec1e58dd918a6354469a8f4d0852360c7808931001232145b790f2a13f3b2c91f8def0c662dbc6e150c39dca390497c8f4d085237d46fd862b1ca6378c8758da9207e38dc7688ff71bde387428c89311dca3e843088eb117d6475c90b4ebd9fe237bc28c8b6f1d7a45e494e51d19dca4cec7a684291bea37ec72092f91d9648fc8e88deea53b376c5db4ebd9a6a34947c280051cc23c2a633c0931dd2444259cc42126762e7c32f8f5501263ba4888512198ae454a99dcc011dca4cec8908e411c0e2ce486d8d4f1e9a10a497c91a318ce2fe48cc8bef10723af2633cc011dca4cec8908e411c0e2ce486d8b6318ce2a947a684291bea)) (q (ReplayFast.packedGroup 6 0x276c4a18eb921021e9c552904b25b1351617590daa3ab3904703933b1d8a2e846ec8d3b2186385462785f522a60ccc7308c391c6e3b1c0af82eb21b63cb47cb4ec59c8230e49058f4d085237d497c8ec5169e3fdc6f791d51c3a35146594d3d9a7a313c35691d0a3ab47547208e07267633d46608e412186385461c8ec5154a381c19891451a76313c72092f91f85451686d89db12863ae44ca90d11d8d33066ec8ae119813b1672090c31c2a475461c920b189e3d342148df51c0e4cec6798dd91a763b147208e07267647546798dd9228a412c61c920b1e9a10a46fa904721b64b6466f8d231f2e38dc7fb8e1d1a8a37ba66fd1d520964cec7208e07208e436c96c8cf31bb234ec8618e15228a313c61c8f4d0852411466f90fd141638747fb8e371b4a395c6278e4125f236a479680091b7a3caa66fce411872276c198914523aa482c7a684291bea4be47148def1c3a38dc6d28cdf1d8d3b167f88ff71bde47a47628d451c3a476c67a8cbb1fd2358c8e8ce251b7a45026a2cd3b1c82430c70a8c4f23d2282c87785f51e553e5e72092f91b4a36a472bcddb1cad43f687990ef001217d487e5045a0964cec96c89db066239048618e1524163d342148df525f247a47148def1c3a38dc6d2915519bf376c4c990d11ba2395c4ca8c8919be3ae47968d03194a358456f871719523e92823ce411c0e4cec8ea8cf31bb234ec61c83311632430c70a9145208e41149058c4f24b63d342148df5230e3e5c99d8e41228a381c8ea8cf31bb230e4198920b1d222fec65a8d3b26762c6472090c31c2a313c8278d511a8a38927cbcf971c82430c70a8d3b189e30e497c8f4d085237d46888cd523a2348c7fc89931b5200e482d8e371e1e3fdc6f78cc523d22ef27cbcf0b1f2e1da45778c0122a647a46428d63099237bc3e5845b1c36049c82b4d45a1e225f25fdcd1d267639048618e151a76313c61c8f4d085237d497c91e91c5237bc71b8bfb1b4a32944c98ddb13d20c2c82d8c7b1a6235142cb8add1c3a35d46d3893108de065c2f78fbf22853a4699d8e412186385461c920b189e3d342148f9715de47a47148d311c3a3004748876918352bbe72090c31c2a313c7954f97866639847855145a3aa390461c920b21863854627925b1e9a10a46fa8dfb1c0e4be499d929d22f23a6c7658aa51bb63fdc6f78b1923d23f946798dd90c020cc479e8d3b203b436c7638585212a40746a991451c82430c70a91e902f2225c7cb80d91bda2bba8a2cda9196a34c48278e1d1aa224c48a24f3d954a412c7208c391e9a10a497c933b25b2387469e8e571b5205e44c08a0b1e7a0de406c8f9b17c23e8a72bc9db241e4cec8c391a31cad3f967208c3924163d342148df524b63b2c6f78ff722f2376c97c8dfb1d364a748618e15241e381c99d9187234634446898fe519aa344c6888e412186385461c920b1e9a10a46fa925b1d9637bc8f4933b253a2a9458c8ff71bf63a6c6278e071a3e329452c89e9202e264c868905b132a3c3c6638cc517763e446b089db21b634c48278e1d12623b527f2cda91fca436c4ed8e579cae025c21b90cd166a216c59b8f8120a623048f54fe5954a32d48f48c4f177b4cec58c8f4d085234c48278e1d1262106c76a51d582be3b1a8e8d0171ff1395e4ed8e5697f7390471b925b1d964be46918bfb1b51430e71d933b0ad62e7c8618a2123a230e48ea8e4123a230e421090c31442057c5b4933b173e496c7a684291bea381c5de803f1da63d5432c87e521b63f946f78bfb202e2dba7f2d33b23a230e45cf90c3144200fc769819d177a057c92d8bfb20ad475674c8713201947468618a2116d24cec7208e071c7615ac6bc91d10e9a1c4c8ea51d19d32474472090c302be496c97c8fe51e9a10a47fb90c314422da499d8b9f20a23d342148df51dd237bc93d85191c82430c0af8b69007e420c71d8e7512ea146485f89911f4d420e6598d371f0a335477050519cb225543c9803f1ba53f9671b8ecb1a4a3c2c0048adf195200fc5fd8da906722c328e8d0db0cb22a647614ee9a676430c5108b69173e1f9453f8a991ba5415e72092f91c6e3fc47658fed1b523b447858d87245147568618a2116d24cec5cf8a991ea9430e01f90c316d24cec5cf91a323aa415c2108f5501263ba497251d5a1862da499d8b9f23aa333c54c8f5501263ba477051d59c8238ec5d68e750ad6475474c8e0723a2436c7f290c326762e7c7a6842925f241446b18497210633041e581cf169e47b47fb8cd1202a3ea2841d08301263ba475e856b1c8238ec8ea8e991c0e376469b933b173e430c82884971ac62eb473a8fe51a4a474486d8f4d085247b47d492189d7b161475e4fa99a4a2b7c6c98df7132238b46328fa8a107430c5b4933b173e2a647aa51d5a1864cec5cf91d501263ba47634fe5a18647445b4933b173e496c71d856b253a2a9465f8b191fca3a64389908319d22ce46bc8cef19e23bbc8288497162e024c77490cb219a2fec7c88fb50daa3f0258bcb69173e0c7c7aa50838ad638ec7f28e990e26430c99d87e52106024c77492e49fcb496c7658ff7253a2a947a684291bea37ec74d90c326763f9458b8e4124b63d342148df5253a3b2c6fd8e9b2186381c8e890db25f21de40028e0b248600fc99d87e52106024c77492e4a48737bc28c927b2486) (q (ReplayFast.packedGroup 6 0x34045f58f0b00122b7c7588ca917ba3f3a725d0c314ee3c5a715d2391c5648747258d7c9ceb430c0b28b63221d4cc66ed90c302ca4cc292dd1751ba245cc6599239167a381c6388d370af639e46268d7d057e3f842fa897d205a43bc6fb8d331912458e861816516c6458a699cde50dee053c6994e258ef236f46598c4d0af63caa59ecb3d1c7540462af91069aff23a47954be390722fbc98e4e5d99322a9472e8be31bc6328c5c49034a4d3159c2ba8be6974f38ec5d38bff190249a473c4cb39afe32ca61cc74f1afe32ca820d0c314ee41028a4d0c31d3645e48a48afea187390471d90c31c2a30e48088e251b7a496c73a8c4f1e55496e72090c31c2a0afc7128dbd1c82430c70a8c3920223f846268cb29c4b30e400487791c4a34947854e259c4a39048618e151872404492d8f4d085237d46fd8e0725f24cec94e8e9b1d962a946d48ff71a4e2bd474c90db1ac2319c37b814f1bde38742f284751a622c8a87ccc4b1f0d389672090c31c2a30e48088e2521f2313c79550f99c7639d47128e412186385461c90111966313415f8fe09c4b496c712929d154a32d499d8b191e9a10a46fa8dfb1d3639048618e151872404470385f521f2344c6908ca5269e35441e58dd9189a43ba87cc97d1bee496c712929d154a32d47208f4d085237d48bc8ddb25f23a646b08b6319ce43e47548dcc9c4b30e46928f0b187239048618e15202200246de8e251872349456f8df7001236f472090c31c2a404471d8e751af23e1c69b8cb29af339048618e15187240446318cb3189a3f8274cce412186385461c90111f0a34dc6594c399872057c2b58e3b1d8e3a6261cd33b0ad6390471d8e99187235e47f88aa5209232fc8618e151c0e2c645d1925b1e9a10a497c821b19e63764626904b1a26413c8258d130ad6390471d8e99267630e46bc8ba31fe22a9410d8cf31d8e43444ca899320b616147038dd919d232fc8618e151e0e436c6788e751e9a10a46fa92f919de347476a90871c5237bc71b8da51b5232946ed848f1ee635840ff8da7044a31ec9a58d7499df412c689856b1c8238ec74c933b187235e45d18ff1154a086c6798ec71326430c70a8e071bb231346748cbf19e233bc92d8f4d085237d46fd92f91d363b2c6d48b771aee37bc7a991e91a963a8408e8cd51295413e70e8ff71c6e3b2c6d49087196a38a482791e91aa243bc6af4c7b90be165c63d5087a09615ac71d8e9926763fc45528ec71326416c843858519d22c649079187234643ac2cd8ff92012123c6628cb91dfe3e2c5a390529dab31348f48ea11abd412e2b58e3b1d324cec61c8d791fe22a948248f4d0852412c76a8e1ca09739048618e151c0e4cec2b58e3b1d3230e46bc8ba31fe22a9410d8cf31bb2313465f8e7524b64be47fb8e371d9636a45bb8e2923d23a12824d0492096387a76ace411c0e4cec2b58e3b1d3230e46bc8ba31fe22a9410d8cf31bb234fc76390d10cc2430c70a8c4d19d232fc78390db1cea483c8c391a3166e341407f90531daa3a5c7428769188a40c46c68fad1f6609f45fb4ed5a6762c6472090c31c2a496c7a684291bea37ec97c8e9b1d9636a45bb8cb51d5237bc8278d6123d23b5265fce411c0e4cec2b58e3b1d3230e46bc8ba31fe22a9410d8cf31bb2341c6748b19197e33c4677925b1e9a10a46fa905526763fc45528d311c8215ac71d8e99187235e45d1821b19e6381c6ec8ff102f239048618e1523d231342b58e3b1d3230e473a925b1e9a10a46e18c4d1a463a126e1cecb1fee38745058d3f1302370a82ad05526763fc45528d311c82430c70a856b1c763a6461c8d791746086c6798ec721a2425421189951c0e37646748f0721b639d45818b991c82381c6ec8c4d1a463a1a5ccc56b1c7630e46bc8cf124b63d342148df51d963fdc6f78e1d173208d47208e3b187239d48618e1524b63d342148df51d963fdc6f78e1d004603fc15f84291c3a340c8135055a09e41542cd8c85198637bc69f8d031d9630946918f0b1a362b7a5cccf7317323db2783cba31e0d3fc62b58e411c763a64659821b19d239048618e1524b64a746128ff11e9a10a46fa8c4d1d8e43444ca8c8323d2310c6f790eb1bf2348c5f19240990739048618e15189a496c94e8ff11fee15ac71d8c391af233c473a8f4d085237d46fd862b25f20afc7428fe11a26348c68e85f51bf2320c8778ddb1b6e123c7b982fd08ba38745058deea1d73b1c84a84230436483c72092f91e9a10a46fa8dfb0c56394c6f190eb1fe64cec8c38b7708ba3f344598d969873086c7208c392416430c70a8c4f24b63d342148df51bf6381c97c933b1d8a2d745d08dd90c020cc469d91d5253a45e474d8ecb154a376c7fb8def23d22d3c7f28f3d20392d3e0af8ec6a3ab39047038c392676430c70a920b1e9a10a46fa91d523d237bc97c8b4f22aa057c7f88f971a46411486d8e29189e3cb43b48c011a6238727cbce411c0e4cec7628ba11bb2430c70a8c3924163d342148df523aa47a46f78e3725f22d3c8aa815f1fe20cc47cb8da921b62fec74851d59c82430c70a8c4f23aa3caa81bcc09206e1da488351d59c82430c70a8e0726763b145d08dd91a76313c2fa9153011a3904703933b1d8a2e846ec8d3b2186385462785f522a60ccc61c83311e9a10a48ea8ff71c3a351472092f92676) (ReplayFast.packedGroup 6 0x362c6524ca1a64a470c61492f91a4a32847858769193210a46fa8ff721be319c8c5915b16c231446c08e1d24420f9444a9274a3034be473c857507ca4602992cc291a4a32847858adf1e221da41d98c99085237d499290df1c6e391c6d591bc9c8f36946ed8e471cce45d47fa8bd3207d4c969928c21182230a46928f0b1b2626443b490ab207a157c5fc8c1f1fbd4c969928c13181e309465f90bd182230a46928f0b0ed22fe46049273206d30466128cbf181e304c6088c21185232fc8578eb1178e324460f8b4b263a146467e4c1197d642f2650cc291a4a309465f90af1d62303c6098bc719423c2c3b48beb217a307c8a58d0118224c74648851919f930468e18c11185234946508f0b0ed22fac6098c0f184a32fc85e8c1f229634048578dbd1d622f1c627903d057e3c82608d2211fff2da47ff4ca197f232fc6508b631c4630a497c8d251e1639843b490b3193618ac6088c13187642746a78c05185234946128c15181e34d474c9039180e49ca602cd81207a1bcc2af8c05227a0afc3208d4126624be472087ab22ea36147fa90e91fe640fc0818f5117a1301697c8c291a4a309465f8e41182a303c60990bd180a40e466b91c91d0e48826a7d2f9185234947858769194242747118adf1bee32fc6a790b91cf230fc61d91c3206e316469a82eb1afa3ebc9108421195a37dc8528c291a4a32fc85c8c3f187614644648fc91cb63e1a656cf85195a3f2281bcc291a4a3c2c3b48d93132230946078c13207a157c81b8c291a4a3c2c3b4903d0abe364c4c88e61197e42cc8588c1118262f1c61d8c1f227a0afc320919d17c940de81b8fdf997e42cc8588c1118262f1c7ef8e3512ea2f943204ca198524be46928c251c821eac8ba8d85182a303c785876919423fd47f98bd1162a2d9c5fc90e91a0204e481c8f471a6a3adc0ce903d2386488474383391842307c98e4ca198523494785876907662b7c7888dab193618ac9984dab985234946128c15181e30fc608828d1a6236ac6508043225a340481c4fff8cb22e7c97c8e41123639e48c68d7d18b236041f28ec317163d8265fcc29001232fc6938f0b1ffe2d0c6ed8e4b238645d46c28c9b240246f473f82f11d353ffe6148cbf1a4e0a9460a8c0f1a6240046948d011a6a3ffa5a1ce4b2386326c31592f91c8229dc64c84291bea45e46cf8db71c96470c97c935316ca0a946148e4114ee39e46708b43221a35f46a691cc997f392c8e182a5193210a46fa9175197e38b48bc8c871af132fe8ba8ddb1fea40fc97c8bd31c8138b60048c291a4a3c2a725c0091852392c6928f0a9c972fe497c8c291c8229dc7258d211c5a32fc39c90011fe248845b48d4d226230a47258d2125f238b465f8d4d1cf21ce46be90011fe248842108b6918220a9460a8bf31f760c546b78e4114ee32648ba8da718ba4374886934119c6439a62ecc991c9630a460882a5182a348497c8e2d17e63eec18a8da70852317470e8cbf0e72400469a82eb2282315c6b790411c821a446fa91751b0a326c8bc8ecb1d36376c8dc90e9167e2d1481f90df11be3fac78b85191bde4b0c29d8bcc9e2f18447d051319fee3b2c58290dd19c64432716cc291a4234a460a8c0f1a0238b47ff8d352001392e64d8e4b1852326c31591751b0a349c8988f17266243a2898cc9b1d3646f2725ce4b25f2390453b8b65226244546148ff1200244c46148611119e199c5e38f17067234047d28f271f4d445691090dd19c24452725ce9b237931766948c29182a303c62e4ff19a6a0bac7f85131a2ea361464d862b266243a286ed2f91cf2080c47191809e2f4be464d862b1c8229dc8ba8f17207e4cc47fa50419852410466a8d2121b941066948c290c22233c3338c15181e2f1c82083391a023ffc7d28d35200238b489882251f4d410697c8e410e16094c8ba8d85193641046ed8ff521d240fc7258e9b19ba45d46c290411bb643a47fa903f1c963b2c7fb92f91a520a946148e4104a632642148c15181e304465f8739200234d47ff8d051c3a2fcc7dd83151b4e237c4878eda99bb329466e859725a63f5a86ed2f91c8229dc8ba8d85193618ac8de93311d3643a45b290dc9c5b0a946984e7fa5f2390453b8c9b237a39fc74d4bf3985232fc39c90011a6a1de43338bc7008e2fcc4648e2c997f0a943338c29182a30445e38cbea0830a943338c29193210a46fa8c9b0c5630546088bc722f241045b28db7197e4be46148e4114ee39e46a691130e7235f480088e31a6a0bac7f89220997f32846d5831517e53fc662791409af330a497c8e4114ee39e464d862b20822d949a98db72226353409191cd1af94d3e97c8e410e16094c8ba8d8521d24b4c6c54d3198521ce48e64b239a3a2e22633cc25181e304c8c58bef217a00248089000a64b30946078c1317de20e485e913300124c92614d2f9185231ba74cd2f91cf231646be8e4112362d8462792210cb246325a1d2f91c8229dc9a98ce11c0548065fc90e8a4f34be4720891b187649e4769922095eb430c3d58aa5178e37446ba8d8515ea322261ecdfd240230f2973c17918053d4658a8f509b5f28648994bcf979e36bc7f692e6a22b44545a1910c95eb46ac768512188a6448294ecb13107e4bea99dcdd11b0a35aa7a6cd010f8a3e525eecb15107e3d42594c717051a2ca48e74fcf8f8a)))) (q (q (ReplayFast.packedGroup 6 0x3e32607cc0f26214c7e98f90c2a53b4c9c94e4dd39ba632fa720cdd31c812f9e5f3927c9fef3fdc93c8c3ca59b4c9c9664b0da64a2c32934cbe724d140365f3900c9c572f9c7154da79b4e3fda60ad325161942069929080a4cb30549324ba9a64e2ea28b6d16d218537369928dcca5cb303c97252639936498a63ecc7d1d9547be93c91eea5b349e496c50d997ce436286ed0dd171d48ee992923a9cd72f9c7355291a522430a7a5cbe71e9538ee93c8e3a9b3f326c6cf4e39981e38e27becc0f1ef94afe60792be96e34c9c5b84c9599363252740d3271d0146ae99391aa9abb4c9c6ae4edda64e3b728d0d32723412f4e5e990c29d133fdc74490c297974c945e54b11981e2c42665cccb218536466e98d90a44b489486152c3a586430a8c6cbe72319480e9939202a5f74c9c97d4f8da64e3e32990d3212185485e992921695ef303c71c5007a00e430a95bd2b721853c7693c8f1c9c4f389c7fb4e1d9c3a3fda86fd0df1d953c5678a8eca9aeb4c946ba518f95ee463a81dd325207531069928c40a05740ac8614ec7981e3b1a72cce591fed37be6f78eca9c274c947094dd1a64a37428c9d32523253aa660a8ea8a3b7476c76551dd9d9647748614eb7a64e3ada6d8d3271b61371e6078dc69e67303c7994ec397ce3b0a73bd2791ced37166078dc4a257303c8955129981e44a27b2cdd304ed3dae6e987ca9ccb49e47324f31a4f23cc2695cd2b1ed53b4e7698f649ec72f9c7b14f6197ce3d827add3271eb538de6e9845a9e8f4c9c7a34db3a64e36ca629cc5319652f3e6078b10a50f49e46678ccd1cc92e463a78b8c97bb4c9c5ee4ff79fee3b2a888cc511e5645641994ecb9d9633848884e79807e385268ccd131a31381e73c8e06a2233b2c6078b6522222e4473a51e38f8a41ac68091e3001d366e64d8d9a9d973b2c6079287179e218471b8beb1fa607b46c991cf1c723292943d325264e303c86192871fda3b445b38b87162638dc5e792a51c723d6c7de8ca50fda21d468f910f225247946658ccd1ad22e147658b6115aa401c1468d5122b22e24199800915be3cac7888ecf18e234348798dd8970f4c9c99292871fda3b4471b8b67162636946ed8b87181e4c9495292871fda2f3c71b8ed126263b2c6918e39194a2ca45898da51bb636a41c287171772473c0048769051a42cc56f8ca91e223b3c6858c0317ae2e049738d0d1b7a0ecc6078b67162646046b48b5116c235a456a8f2b18e2436c6ec8235226e42625a8cb511e652e1e6d88dcc97034c948618c0f1b7a2c4c5c08b87193e31048038a3b189221ac6668b5718de423470a4b51a1864c946658ccd16a2401c3208d5118c6312c83c8e332075460660792e49b534c9c9928eb71b994c4e9928ed1099e37346d28ddaa50f4c4c94352a5981e4c947f68e371da24a946d45313a64a38dc98952219afa436a6dfc5191b7d35f66378e06a30749e473b8e6519ea460a682cc6f1a7e381c6ec4daf97de34146d74e799cf248846be500f9756403a86ec3bf21852f9e48d90c2a4f30b3c8614ed3903e430a6e9c4ad218534ae07490c2993729dc8614c0f82ca430a60ac25321854c9e3d590c2a2b339847964bed97da377a62bc45317de3c2c62b91590ed1315e62b8bef08a64c9a7f7cd251e154cee992933a9b0f361c7e3531199c22dac6e3531f99762c4c98f529da53a3b428ffc17917de340492491ff10724c447f751759a46464264ccd231e1544d65f79134979f4c945e74c29826648be33f922e9ab7314c1759152974b00245d28d13202240046298d5a974b00247854c4f9c0e436a97cc3890cba41da77dcefb1f8d32fe65f845a9c832e7c4aa845a997f180c3e5522198b2360292cd0c312364962992d325244232fc6de8e411ad23cac65f8dbd25f239e46278d81174a35f415f8fe29c834be4720816525c94c965b1932518524be4720891b02ca32642148df51cf245d460a8c0f1ada00fc64d8d2b19364be4720803f16c6246c5ce8a991ba534ae6c08d2b18b234d46be8ed3084249e45b08be721ba46048bc8ecb23863b846ed90df099233546738ff5228640fc6809084993700fc5b192f91c82246c73c8c9b1afa31646c08b9d1eaa405c9928c29193210a46fa917521ba265c8bc8ecb2386376c86f8ff515f2339c81f833926292be697c8e41007e059457c4f5595323d5264dd01725f2390453b8ba51b02326c6708e02993730a469a8d2b264a32642148df519363b2c74d90df18fe315c6098bd10e8a0e048e18def0992146470289911f41380e86e8e02982732fc6078c1317da42f280bd2f91c82059401f901716c64c94614891b193210a46fa8e7919363ffc3f28955238649ac86e89091d963a6c91f8ff71bde329472c85191bae25d47d3852b20fa34c26ebcd7d174a36041758dd6a4d72e7c97c8e4112362a647aa4e3ba4d638ea940d2811c7539467288e3aa307460c71d5185a30a38ea992cc2925f234946128cbf1c82094c8ba8d85181e304c7858769264a470c5fc8ca11c6e31fc6d28ddb2402307c8ba8d8525f2328471b8da51bb6480499291c31852349478587692066309472087ab182a303c84e8b751a023adc81c8b1b1a6a34e461a8f58a13b328471b8da51bb62fe499291c322ea427458291c5269e329260fcbd117d642f460f914b197a340484e8b05238a) (ReplayFast.packedGroup 6 0x329472c8d1f0e2e0e1489c4e89a27637446c28bc51da22db499d8aa51cb635d46fd8d5d1bde3a246ba8dd11b0a2f147688b6d02722f7472d933b154a35746f78179240644ec5898d4722e632549668ccf19aa333467481f72492350c7fb88cf1c164ab2744ce9b15ee329468f8e8923fe32fc214529da6762a946e88d85253a47fc86d513b9ad24b926a1cd751ba236145e28ed126762a945898e5b02f249248c886f71afa2ea486d4bc59cb634046a38d2926762f146e88d4317d641ac82191e30ee22b8c00781ed1d62358c89d8ca9214637b47178e5b267641ac0078df719522b8c819877120da37845e28eb123c644ec6a38d431ba2410c43087c51a0234a46c28e231ace349c70b8f4d17be053c19c8c3518b234d48828e4d2072463c60b8641188e43e26b3ce231cb64cec83581ed1bda351c6a18dd12086358c6c7877110c21f145f58d291aea359c9908fe308523b1c6be90db1a0e2a9458c8ba1079638dc6e984751cb230a46f74d079bb2341c6268c232412396405f85d705d226147698d5306b230dc97c4e2fa1be114c41c8a191c5e43649788fd520f22ebc7178d9520de378499d88610f8a2a948b992690852387465d8e4117c22f7c5418da71ece2f84683869d188636242e4914c9ecf3d9c9108d990b92270481c8c17183a19044bd8c691fb148866c48d51230615c44ea92209fab3f546288fe6a5e34cec83587710f8a2184571800f195243640f692f11aaa34a45f5933b20d61dc457181ed1a8e350c6e8904308a638bc50c88391bda003c8508ca91ac6363c8f188610f8a3404552917320f22ebc83a921f258610a470e83b51976460c26d85c1244141d683a90731b2a40ec988865d0ade3be462a8be115063e0c8978f951a2643bc00d8fdd2202401277ccef920ee3e0c52388771e694bc66f792f11c4237446c2933b17c23cec34e8b83231d4bc69788d191f3a40ea7eccfd91aad39069788ef9207628ac97c9310a1b334a45f5933b20d62b8c0f68dd123c634046c28d2721b2305c8a68d371706463a86ccd291ba236149888b83231d4b0e91c8ced258637f2717c74920f2071c81d93119a0e31546114fe39d8e2cf2990d33b20d6388c0f68ded1a8e350c6e8904322e603fc175932108522e9c15f8fe31fce4c447178deea6434cec8ee8aa49acf4cec5528b191ac645cc6b3932116d243647209259085203fc8ed5321a6762a9458c8d6322e631c470a923908524c8407f82eb23b636045d18dd29acf4cec5528b191ac6350c8b98d6722e643642148b9f16d24cec5528d6315e23d946be916d201a381a7b2cf651c360cfc28f90c9250245cc86c8429173e4cec55280ff05d638748ed8cbb23de39448068baaa503436c32c92811ec62e2c7b04f65973e2c647b28f6b0cb2476c91190da9acf31c470a923918de10a49908d6701fe0bac70e91db1b0232ec78e90490a5e01cc6c853219c2a31bc63890db26424b640468e1ca01b02dc80650d996d2358c91c8b3d22da320470382eb0cbe108486c8dfca4b3255492c8f4b071e4a049104c379506369a7eacfd5186e35a408c5269a4722cf4640931122da31c2593d1e7164d4c866388e1521b631bc9908d809cb737448b18c889b1318cc6c48bec9f0f236c2d08f851f0e213c72d5347851a19fc9a34b9d8f1a3842961ca7f0ace4b0c5ce8e070c0249a2961cb69231a3d841f28e0699d74cec6e88aa51b0a33ac9618c891a46361c8b98d2b167a374499d8aa519d64b0c6448e2f23ce45641998f2a9b0f33b46c38fcf1da1361e99d8aa51b663732695cdd126762a9467592c31912361469582931da21f146c38c989a5733ac99d84011ba22a949618c891a46166c796800915be32a46958d61182933ae6e88ceb26762a9465a922e99d732246918ceaa45f48bc5b88b3c99d748bc59e933b154a37346758dcd1ba2361499d8aa5191245647858fcf0666002456f8ed119522c4c6d9931f197e305476e8ced046a389c70892db21bd33ae65a8ceb08ba3aa2917cdd11b0a4cec692922f17f2349499d8d4715ea3c2c5f580091d62475a917cc891e163f3c0048adf1da232a465f833918292dc6675845d1d52373273bccbb092e39da8f3c57b1965498e66a8f32997f32cc65f8b1119da49f46288aa5162634dc2bd8b2f0bea43bc6a89290965f15ec6288f2a97ff2cbc5ff5353a2e637345ffcbff26a6498a93ecdfd154a49f41bd91e716e237f493e88d91e2a437c51c8c7505222c446768133245e0dec57f862b1ca6378c5528b1325f637346ed8da517a63a6c8ac9192a4fb2dc457f862b1ca6378c5888ced197e37f45528b1316ce3e3493e8dcd2326376c6d29327154a2c4c5b385471eb54c9e74d915921da32ca5b8cdfd16e22d9c5528dfd13a249f45898f8d1c462c446768cbf264e452471c915921da32ca71cd1931bc6394c71c862b1e8e46846518dfb0fda21d463a8b891cea44a433f8009199635a46de8b611fc145265528dfd16ce274493e932716263e346e68ddb1b4a388c74d9035191a45e46f191931e8e46848a493310fda31d468183850e2e39d489c8ccd244a38f2876c005043234dc2bd8c4d1a6643b293ecb13136a3d6a65fcec716793a8669f8ea0a62323a4659532796263e349938d1d262238e465153279b9a40d46468de32326347c99853119bc6348c8c94f8d907e)) (q (ReplayFast.packedGroup 6 0x1a74878897d1afd390e60785fb23b944266fa85e51bde2e0c6b4910900121da46208c551722390c637903d1d0a39e26facdf5181f10a46078ec71679303e6ed8f7d181e36947f78e9b1c7a479c61c8cb3171a17d45978b1119d93fbe8f38b1119da32cc7f78b2e99a334dc7c3c7691a4a2c8c6688f86a3cf479c5888ceca3cf479c7638b3ca3cf32cc8f38c4d1e56313469b8de51bfa479c7be83330bea25f48408df7154a3fbc8168e531b3e40d43158d211bf638f457f8f851d4235845798e10a05b376c7f785f5205a25f46fb91e71a6e31348778d331bca0ccc840927d1b1e37f46d28f7d1bc6458c87391931da22ffc74d8ddf1c793fbe1998e611fdd37966598ec7167a379469491e715ee2d8c7be8d37189a38946e38dc5257e33546df8e5d1f0a37bc78a92b71739379619c8cb31c4a3792873d0e7207e2ffc6464dbd9b7a4002579c00b15e62bc459b851717fe2d949438f311cee366c5bd8123201d367e81a8d9f19453236646923a9bb7376c99dd33b154a2f3c6e88d8517d63b446e68b131d6d2fae5f5933b0f8a3f1c5f58e5b03da364c64c4bcf97d6396c5e781ed1b2632625e7cbcf26762fac3e28fc6979f396c5f58d23179e4cec5529173249210a491c8ceb1bfa33b4796915922ea002456f83331bde32a45868d61046a38445d3921d1cee3a8c78a4ba79cb62fac7968769174e314c17591531a7632ca924cdd11b0a3b4472d8beb1a462f3c99d8df5249237d46e88d851da22fe46ba8b6723563ac472d933b17d605e45528d231cf647725b3cdef16ce3572924d0df249237d486f8bef1cb64cec5528beb1a464c7c70e915b1b5e28640c890ad182a418411a91c0a49337bc0bc924921b631c46288e871eb2114c81e8beb1cb6348c3b48f0a9eb3396c5f58bef1a023d6273bc00b1ced3ac65f5933b154a368c95b8e1c9c77358471d51ab9cb62fac69183791b263c2a5f5cdd11b0a2fac6e6933b154a37448d58c8897d73b445f58e5b1d622fac99d8d1123ae2fac5718c2522953ac678580091d62475c99d4c2583da364c5718beb1cb6309478591072022343c2b7903d18c2308a8bad33b02f2396c44b8f2d1d0645d272dcdd11cb6458c6444e5b9cb637d421491732472310c6fe8d471ba236147c68ed116d231c4680933b0f8a396c6fa842922e6483491c8ec71afa34dc6938b83178a37446c28d6d189a479c593906b24b643b40a78baf1bd242646018f8696d319645b48a991d862e7c32c918c9887396c6fa842922e648e46a38dd11b0a310c7688b6d25222d6c6e88d8518863b446a3819d17cd4a466388df5085245cc9068c4d1ba23614768933b154a2c6491c8f3325224adc6748d511c2234fc6be4b5b9cb637d4214917324722d6c10d8d7c96b745cc72d8df5085248e401f8c7122e648347128b5a9887396c6fa84291a8e45cc91c8c4318e232cc99d87c52452460c4aa8c75061a3f445718eb10c22320491c8bad1cd639245d34c81990234ec6ad4e4992ea39246be51839cb637d42148d4722e648e4621918318e12f9e6a38be7172e44a2914cd690e2635f46938d3706723e143bc80051bd22c32621ce5b1bea10a4659933b0f8a313477d8c43245207b46f68fe715c6356c15f8ba6a0d74cec6f287791d6241aa69fcd3f1a4e15ec7044d47978a351c7be8f149a8f396c8b98df5085248e46e88d85267634045f78d47107244d48a5913319522b8c8358ed11d8e35f419c92631619351e5e28e5b1a8e38f46fa84291ba2361499d8dfd197e4d4c7688e9b23c62bdc6524d479a8e45cc6fa8429247237446c2933b154a4b0c6e68bef1a0245cc6fa8429247237446c2933b154a20e47d8914b06662b8c8358ed116263b746d98c7525b631c2961d2c3197e3b4482187c5164e358c50c8d7d1c22136c67a8cbb076a39925e2ce5b1bea10a45e28cb29d873b0c7034bc5a2e6396c6fa842924724cec5e28bdd1afa34dc57a8ddf2676396c6fa8429178a45cc91c8bdd1afa34dc57a86331ba2003c6548f9522c632227cacd011a4e1bdc7ca4af597f237446c2933b1da22bd465f926302f2340444b8f95176e3e125eecdcd17f245cc6fa8429247237446c2933b17ba37348b98df5085248e499d8a991cd6381c6408e2b146a0cc432f90dd1a7640ac6b29341218535966b08d650a0e1efc6ff8dfd18ea21f41758ef305223e7c30890b71e4643fc7ed4bdd98e231345ee8bad174e0afc79c833312fa37a46c78e211bbe3b4457a8cbf02f2423c44b91be97bb48e47038c81146a18041988bdd1a7631346ad85f51afd2f766fe86a713b640aa6efcbeb1bbd2f168b98e5b1bea10a491c874f1d8e35f28c1cb6915322f9a7c6d33b154a2c644e88f8d1b9938ee71d8baf2305396e5fc8dfb1ba2361499d8d751cb634045e28ed116da2f748d0913b1cb64cec8ff8e5b26763a2489d8dd11b0a2f147688b6d154a35d46fd8cbf08524a747458e9aa53b2fbc99d8aa51ba236147688b131a022bdc94e8db1194a347c38b83851b464b9c89c8e1d119e396465d90ad216e02a48038d5718e2354464e51a19efa37ba5eed0df1aba37bc5ee933b1ba236147688aa523423a0474d51a1912e4cec0bc8aa51ba236147688d0115ee4adc8d08ca51a3e1c5c1c28c03227237a4713852b01fe3e825eeccbf08522f7499d8e8b15492f7674d8af72342) (q (ReplayFast.packedGroup 4 0x37ec315923b16fe3b1c8b18d7d18de394c644903f1bb238546f18e13189a23a477d8d7d1bb22a945d491dd174a34148af52e597da2a949728d691a4a37ec3158e4323ba4cec69c91fb16452fb65c18b1117da2a945bf8b911b462dfc5c88c71256e38746288bef1ad2086c8848f2b1a7a157c6de4bef97de37ec31592b71c3a0b6c6db8cdb073e44aa638cdfb0c5648ec70a8c711ca631bc6f18ce91e663b4481f8bcb196a3aa49328d6117c6436a6d1c1791b46387465d800b1a4634045f78f0b18ae1da456f914b1952358c71d919097232e4462883eb19a23cac81d85f4972331c45c88dd897db2fb457181ed1b263c2c8088d13224240f25c8cb911a6e1d3c7c34c0f981e2fe47638b7f21be2c448c290df1a4a310478551859afa31bc8c28dd91c2a23a46aa9110981f3df46f75111a222303a6b5d3251ad52e966378ba5189d36de6288db71a3a2c8c9a38e870ed240bc356903c9df7313447486331df535566aa8cfb1be94cee998933a9beb37d463e53259bea4c947724ddb9bea45e46ed4c0f981e4c948cc4e1d981e387286fcdf521bd37ee6fa8dfa9bdf37d46f74db79b6e376a8eecc0f23b936e66fa8ddb1bf618ac6dc4cd197223342620c0090ed22e4462051099bea35a45bf85e51bde44246898d251afa31bc6ec8e7918aa) (ReplayFast.packedGroup 2 0xce11b8e2dac6ed4ce199c2376e6ed8d6b1bf6485c0048d231d822bdc6dc4dfb9bb637ec315923b22c62caa6edcddb17062fb47be8dee97072e0c6074bed954a2fb49728d2302f23c2c56f8ca91cf64772972d2e516222fb45528b1917f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040181012000000000040480000000040400820400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040181012000000000040480000000040400820400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  exact peel_all [8,34,41,47,58,66,103,106,114,157,160,168,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b20,b23,b29,b33,b51,b53,b57,b78,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
