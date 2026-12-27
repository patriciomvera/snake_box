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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 70925010083873)) (leaf 55073325)) (.fork (.fork (leaf 59930162520133) (leaf 70925010329693)) (leaf 802244386511814691661852196868))) (.fork (.fork (.fork (leaf 58384713) (leaf 1084492905179650891422031331382)) (leaf 98)) (.fork (.fork (leaf 99515801968661) (leaf 57629541)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 66528440148023)) (leaf 54532587)) (.fork (.fork (leaf 54663675) (leaf 4571575)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 4473305)) (leaf 4309351)) (.fork (.fork (leaf 4374813) (leaf 103916265447477)) (leaf 4440517))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53188935)) (leaf 35738356211759)) (.fork (.fork (leaf 119307280507017) (leaf 767577834835439091427274276902)) (leaf 4473301))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53332555735117)) (leaf 4587989)) (.fork (.fork (leaf 51353703) (leaf 4309255)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 432904823479)) (leaf 99517413531813)) (.fork (.fork (leaf 4489679) (leaf 53025075)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4456857) (leaf 40266702889)) (leaf 48933703852103)) (.fork (leaf 4538777) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 4260217)) (leaf 4342047)) (.fork (.fork (leaf 4506083) (leaf 127008827564131)) (leaf 419212944143))) (.fork (.fork (.fork (leaf 47961801) (leaf 95118829920301)) (leaf 4309253)) (.fork (.fork (leaf 61029808365639) (leaf 130304812884013)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 128105521160329)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 46734412161093)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1049828770395719859609753681960)) (leaf 4358529)) (.fork (.fork (leaf 56630687948871) (leaf 4555257)) (leaf 128107668906121))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 54319569)) (leaf 397601252055)) (.fork (.fork (leaf 140202833862871) (leaf 4538831)) (leaf 4358451))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 478275953455)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4211071) (leaf 7129)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 1143923699357457876775989264462)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 53795217) (leaf 53331750412305)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 4571543) (leaf 45099130993)) (leaf 56892171)) (.fork (leaf 458543538941) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(incC false 9 18 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1129071441200555326253214793800)) (leaf 4243835)) (.fork (.fork (leaf 122) (leaf 119311307448473)) (leaf 112713566560333))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4342045)) (leaf 134702322458677)) (.fork (.fork (leaf 58384725) (leaf 29139004465157)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4505987)) (leaf 51138609226)) (.fork (.fork (leaf 51407077454) (leaf 99509359386645)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1109252612881106658073752371264)) (leaf 436126442177)) (.fork (.fork (leaf 4309329) (leaf 4489665)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 950815326183454880137596502112)) (leaf 52883652708)) (.fork (.fork (leaf 139105067245789) (leaf 62126769446957)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4227401)) (leaf 35737953542169)) (.fork (.fork (leaf 44535523123217) (leaf 4309321)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 136905775325399)) (leaf 457066963705)) (.fork (.fork (leaf 4276505) (leaf 1208304440598833875863278780520)) (leaf 4325657))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 131403384938543)) (leaf 134705544077493)) (.fork (leaf 96218744217647) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4440549)) (leaf 85214231748619)) (.fork (.fork (leaf 4407791) (leaf 121510330671253)) (leaf 54122937))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 100615985504407)) (leaf 4260193)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 110512261243017)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 50467438656)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4210971) (leaf 48934106112023)) (leaf 4260225))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 688339999733990172990103502854)) (leaf 62128917192777)) (.fork (leaf 1228113899115946189564484649072) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 132506789404873)) (leaf 69826572574767)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 96211495673871)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 101717107974297)) (leaf 4588001)) (.fork (.fork (leaf 439213826761) (leaf 106115288703129)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 96210421899279)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 68725718556701) (leaf 43433863536647)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 1257824460501553204927940493436)) (leaf 58384743)) (.fork (leaf 861672762837928402911926845516) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 470624609051)) (leaf 58384761)) (.fork (.fork (leaf 450892194535) (leaf 1138976170440675999679115264076)) (leaf 599))) (.fork (.fork (.fork (leaf 4391291) (leaf 1138976170883411369896697168012)) (leaf 57731273482279)) (.fork (.fork (leaf 137997233119323) (leaf 18144022454287)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4440499)) (leaf 134705007239381)) (.fork (.fork (leaf 130303739125805) (leaf 69826975031351)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4325757) (leaf 51132727140421)) (leaf 454248047345)) (.fork (.fork (leaf 464449839883) (leaf 52631811)) (leaf 4522461))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 87421577519247)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 35738356211743) (leaf 48338679)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 70926620958809)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 45636067449) (leaf 119311441666201)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 467671458581)) (leaf 50796579)) (.fork (.fork (leaf 58203051) (leaf 62125695688749)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 35736342749209)) (leaf 653)) (.fork (leaf 931005867408065628105368862776) (leaf 4407751))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC false 8 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4260119)) (leaf 48934106505241)) (.fork (.fork (leaf 138003407790235) (leaf 4325753)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 48930482233367)) (leaf 123710025179351)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 52480950366)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4473299)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 1049843277800703140339202981928)) (leaf 57269049))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 139105067032699)) (leaf 673482905652376172523805573128)) (.fork (leaf 110511187435657) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 1242968575345848894931856703606)) (leaf 4243763)) (.fork (.fork (leaf 67626206978075) (leaf 127005338443943)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 85214097530899)) (leaf 120407194820635)) (.fork (.fork (leaf 25840603750407) (leaf 70926889590881)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 475188568873)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4555261)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 62127843434573)) (leaf 990414901474535384244131266576)) (.fork (leaf 53959077) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 463107498759)) (leaf 4325725)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4211019)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 601) (leaf 127008962797667)) (leaf 35736342749201)) (.fork (.fork (leaf 4522451) (leaf 54843921)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 47782756376)) (leaf 24740152582149)) (.fork (.fork (leaf 453979579121) (leaf 4522395)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 990405230067978467210733617168)) (leaf 39035280089091)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 95115071037483)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4456937)) (leaf 123710025162959)) (.fork (.fork (leaf 4587973) (leaf 4424089)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1188499817268455151218130681952)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 4235779) (leaf 140200551833759)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 460154348287)) (leaf 4505993)) (.fork (.fork (leaf 457201197817) (leaf 69823216607263)) (leaf 4522391))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 70926621089889)) (leaf 4596271)) (.fork (leaf 70926621089897) (leaf 4440565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 69825364353055)) (leaf 458812007165)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4555237)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4440541)) (leaf 53331750412361)) (.fork (.fork (leaf 131403384741935) (leaf 66528305913909)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 452637237995)) (leaf 54303183)) (.fork (.fork (leaf 461496689413) (leaf 134705544192197)) (leaf 4506089))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 85222151577731)) (leaf 66526426882133)) (.fork (leaf 123709622509721) (leaf 405521064685))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 43354087511)) (leaf 4309265)) (.fork (.fork (leaf 4374801) (leaf 48933166964805)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4563499) (leaf 62129856716879)) (leaf 4522491)) (.fork (.fork (leaf 53332555767837) (leaf 980510172086854270676569718796)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 66527500738633)) (leaf 48934106603603)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4456841)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 66528037642341)) (leaf 47832446984199)) (.fork (leaf 56908557) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 64328208916533)) (leaf 4497955)) (.fork (.fork (leaf 55530505183301) (leaf 140202833862863)) (leaf 4571537))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 119310501748873)) (leaf 70926889607285)) (.fork (.fork (leaf 127008828317795) (leaf 99509896421429)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 139104933028021)) (leaf 72019286728707)) (.fork (.fork (leaf 136905775554777) (leaf 4374841)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4374829) (leaf 708149458509379421723259224078)) (leaf 47833655336967)) (.fork (.fork (leaf 4506093) (leaf 585)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4334095)) (leaf 56628003266567)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 53221707)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 4506029) (leaf 648721082183211673325238550535)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 56187573) (leaf 4276569)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 911196409186092210184164016176)) (leaf 135804250415255)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 4260209)) (leaf 54335955))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 139103322218709)) (leaf 55958169)) (.fork (leaf 105015642808479) (leaf 66526963769431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 95119232573485)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 134702591025205) (leaf 4538849)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 467537224469) (leaf 1158785629216065251710269030484)) (leaf 66526426865737)) (.fork (.fork (leaf 51132995575877) (leaf 70927023824991)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 394513867473) (leaf 226)) (leaf 35736342732817)) (.fork (.fork (leaf 53330676293661) (leaf 55040553)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 26)) (leaf 4473241)) (.fork (.fork (leaf 95117218521101) (leaf 58384767)) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 403910255337)) (leaf 4538783)) (.fork (.fork (leaf 52232238784587) (leaf 53331750395921)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 470893077275) (leaf 140204578824415)) (leaf 4325661)) (.fork (.fork (leaf 53823291506) (leaf 53332287348761)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 62127843434569)) (leaf 68725718556749)) (.fork (.fork (leaf 4587981) (leaf 58039191)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 43756789853) (leaf 443375084243)) (leaf 1109271653573455062324326301760)) (.fork (leaf 655) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 7 15 2 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC false 13 27 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 817101480593356630685620125706)) (leaf 4506001)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4243741)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 452503003883) (leaf 29139004497941)) (leaf 139103322218701)) (.fork (.fork (leaf 140204578660475) (leaf 4374849)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 140203907735759)) (leaf 4424165)) (.fork (.fork (leaf 4473317) (leaf 52271319)) (leaf 4522389))) (.fork (.fork (.fork (leaf 4588005) (leaf 48722395174)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 130303739076653) (leaf 4407779)) (leaf 4276487))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 901291679798411096616602468428)) (leaf 635)) (.fork (.fork (leaf 4440533) (leaf 16084304263614980227)) (leaf 4260129))) (.fork (.fork (.fork (leaf 455724622579) (leaf 673482904471784551806394269704)) (leaf 439079592649)) (.fork (.fork (leaf 124805644050563) (leaf 56515293)) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 85218258280459)) (leaf 645)) (.fork (.fork (leaf 132506789404841) (leaf 106115557138605)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4522495)) (leaf 861672762837928402911926845468)) (.fork (leaf 70927023611969) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 55417431)) (leaf 48933703852101)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 51675545682)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4211039)) (leaf 443509318355)) (.fork (.fork (leaf 57105189) (leaf 713101823203226734181224775704)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 128108474425541)) (leaf 124801482793059)) (.fork (.fork (leaf 4473321) (leaf 65427854876743)) (leaf 4243739))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 65427989127267)) (leaf 58383297)) (.fork (leaf 4210951) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4473271)) (leaf 132507057627309)) (.fork (.fork (leaf 130307497500845) (leaf 4342041)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 43891023967)) (leaf 4260177)) (.fork (.fork (leaf 4588017) (leaf 657)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 945862961526514563876414799934)) (leaf 46732801122309)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 66524279119897)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4522453)) (leaf 841863303177095435342177665044)) (.fork (leaf 101716972740661) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 89619526868995)) (leaf 4555177)) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 67626072694811)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 50198970428) (leaf 123709622395033)) (leaf 134705812644067)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 120406926254107)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 38521659407)) (leaf 4210967)) (.fork (.fork (leaf 134704738771141) (leaf 4571571)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 466060649233)) (leaf 629)) (.fork (.fork (leaf 47111585806) (leaf 56924943)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 12645390409731)) (leaf 69827243729007)) (.fork (.fork (leaf 44535523156041) (leaf 105014032031887)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 414648984323) (leaf 4374811)) (leaf 53332690018385)) (.fork (.fork (leaf 443643552467) (leaf 1129071441495734758279226654792)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 131404458745903)) (leaf 54494462076)) (.fork (.fork (leaf 96214716899367) (leaf 68726792429613)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4587983) (leaf 57072417)) (leaf 53942691)) (.fork (leaf 4473335) (leaf 55990941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 886434585716887172541300916262)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 70926083956785) (leaf 4440571)) (leaf 671))) (.fork (.fork (.fork (leaf 4309295) (leaf 56629748359175)) (leaf 119307280490633)) (.fork (.fork (leaf 53008689) (leaf 4358455)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 124808731320451)) (leaf 68726792233005)) (.fork (.fork (leaf 123709622509781) (leaf 72018481422339)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 119311441764563)) (leaf 1188499817268446144018875940960)) (.fork (leaf 713101823203226734181224742928) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4260121)) (leaf 80823433846787)) (.fork (.fork (leaf 107211712913411) (leaf 53332287348821)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 132506789388489)) (leaf 46843117578)) (.fork (.fork (leaf 122609976598687) (leaf 136904835899561)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 846815668756404478836625522758)) (leaf 4587977)) (.fork (.fork (leaf 57662313) (leaf 66528037642313)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 400822870753) (leaf 76424849481731)) (leaf 4456953)) (.fork (leaf 473577759523) (leaf 48990863402))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [64, 40, 24] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 734096635537178628)) (leaf 138003407855771)) (.fork (.fork (leaf 4571585) (leaf 87421577420827)) (leaf 4210991))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 137997233135739)) (leaf 51132458639373)) (.fork (.fork (leaf 411561599739) (leaf 836910939368709853920291733522)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4211027)) (leaf 69825364418591)) (.fork (.fork (leaf 4571573) (leaf 1109271653573455062323789299776)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 866625126424957557949212508190) (leaf 51133264076869)) (leaf 851768033450251791294591041608)) (.fork (.fork (leaf 4424133) (leaf 50042823)) (leaf 51714195))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 56335047)) (leaf 121509793341517)) (.fork (.fork (leaf 17043571204103) (leaf 673482905652448238364382052364)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53331750363153)) (leaf 53332555767885)) (.fork (.fork (leaf 4489725) (leaf 54499815)) (leaf 399212061403)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 34638307647519)) (leaf 4506061)) (.fork (.fork (leaf 647) (leaf 443777786579)) (leaf 4555191))) (.fork (.fork (.fork (leaf 50976825) (leaf 136904835670185)) (leaf 47601309)) (.fork (leaf 132506789388457) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(monoC false 26 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC false 10 20 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 767577834835439091427274178582)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 57729796874309) (leaf 42334217674757)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 54139323) (leaf 53385567)) (leaf 4555181)) (.fork (.fork (leaf 35737416622125) (leaf 4489631)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 69825498701903)) (leaf 70926621122649)) (.fork (.fork (leaf 106115691372719) (leaf 69825364418639)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 134702859460661)) (leaf 70927023743073)) (.fork (leaf 69826572574823) (leaf 4522487))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 29140078338053)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 457335431929)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4358521) (leaf 39058595863)) (leaf 4358525)) (.fork (.fork (leaf 136904298930329) (leaf 30239724199943)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 455858856691)) (leaf 128104447402121)) (.fork (.fork (leaf 4440475) (leaf 4440525)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 55630449)) (leaf 61029942616163)) (.fork (leaf 4424129) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 16 7 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1138976170883411369896294056012)) (leaf 935920755438411884356153589818)) (.fork (.fork (leaf 48453926946) (leaf 66524279136309)) (leaf 4555235))) (.fork (.fork (.fork (leaf 154) (leaf 66524816023605)) (leaf 4440531)) (.fork (.fork (leaf 48051224604) (leaf 53332555702301)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 827006209981051255601953849358)) (leaf 58384647)) (.fork (.fork (leaf 4276601) (leaf 649)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4489723) (leaf 52451565)) (leaf 51944013910)) (.fork (.fork (leaf 4456905) (leaf 4243805)) (leaf 66528037642343))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 53328528777233)) (leaf 4440461)) (.fork (.fork (leaf 136901614280873) (leaf 1178586625400023222798062420060)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1025081454921766890906921844766)) (leaf 69827243532351)) (.fork (.fork (leaf 68727060930605) (leaf 4571567)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 53328528793617)) (leaf 58186665)) (.fork (.fork (leaf 44535388905489) (leaf 35736342732825)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 56367819) (leaf 4374837)) (leaf 136905372803301)) (.fork (leaf 53331750035473) (leaf 131403384971311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 58384657)) (leaf 70926084153425)) (.fork (.fork (leaf 4538769) (leaf 46574649350)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4506095) (leaf 4555259)) (leaf 105015105675311)) (.fork (.fork (leaf 50601672770) (leaf 1158785629363652716749034913876)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 58384719)) (leaf 434515632827)) (.fork (.fork (leaf 53205321) (leaf 990414902064898750246649167888)) (leaf 4391281))) (.fork (.fork (.fork (leaf 435992208065) (leaf 58384753)) (leaf 4342043)) (.fork (.fork (leaf 118208171548823) (leaf 4473257)) (leaf 62129856897103))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4456911)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 53565813) (leaf 70926620893241)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4506097) (leaf 48934106603545)) (leaf 425253479199)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 105015105872015)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 70926621139033)) (leaf 57645927)) (.fork (.fork (leaf 55528894341157) (leaf 124806046703747)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 35738356146207)) (leaf 30238650343447)) (.fork (leaf 136901614297269) (leaf 4587993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 62129856700463)) (leaf 4555201)) (.fork (.fork (leaf 4571561) (leaf 107212249784323)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 56695539)) (leaf 40669405231)) (.fork (.fork (leaf 44) (leaf 47380054034)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 1134023806189564056888371396682)) (leaf 4309317)) (.fork (.fork (leaf 47834058006599) (leaf 4563499)) (leaf 4506085))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 881482221023039860632889884708)) (leaf 53330676293649)) (.fork (.fork (leaf 58384693) (leaf 55531042086981)) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 120406925860891)) (leaf 455456154355)) (.fork (.fork (leaf 96210421899303) (leaf 4292973)) (leaf 53582199))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4522393)) (leaf 140202833862815)) (.fork (.fork (leaf 136905775308983) (leaf 132507057823917)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 70926084087873)) (leaf 4456887)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 1010224360840251973481320742936)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 476933612333) (leaf 66526963769429)) (leaf 103915996995637)) (.fork (leaf 53332287348809) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4440469)) (leaf 4506055)) (.fork (.fork (leaf 57056031) (leaf 4342039)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 100617327796375)) (leaf 45501833335)) (.fork (.fork (leaf 132507192107241) (leaf 437468783299)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 48933972287557)) (leaf 139100905971885)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 125908377215173)) (leaf 51533949))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 124807791796355)) (leaf 4407799)) (.fork (leaf 4407711) (leaf 131405532487823))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 55810695)) (leaf 4391241)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 70927023808609)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4243787) (leaf 70925010280481)) (leaf 4391289)) (.fork (.fork (leaf 69827109511271) (leaf 871577492225609516479219892256)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 122610110881991)) (leaf 464718308107)) (.fork (.fork (leaf 575) (leaf 643)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4571523) (leaf 61027123585067)) (leaf 250)) (.fork (leaf 583) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 136904298930389)) (leaf 130)) (.fork (.fork (leaf 4424185) (leaf 4489713)) (leaf 4358453))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4555249)) (leaf 44535388905541)) (.fork (.fork (leaf 4243795) (leaf 4506057)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 51132995575837)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 139104664461493)) (leaf 4268551))) (.fork (.fork (.fork (leaf 50419701) (leaf 140203773255855)) (leaf 866625127531766708720460546126)) (.fork (.fork (leaf 29138736029701) (leaf 112705378295877)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 57252663)) (leaf 139105067245805)) (.fork (.fork (leaf 49108821) (leaf 822053844696854088489839919116)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4538837) (leaf 136904298930391)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 69823216672815) (leaf 51129505521691)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4342021)) (leaf 4227353)) (.fork (.fork (leaf 131403384971431) (leaf 4473303)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 54352341) (leaf 911196409186092210183895384112)) (leaf 111610833232003)) (.fork (leaf 62127843385361) (leaf 136904835899593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1119166712108022117865006071876)) (leaf 4432411)) (.fork (.fork (leaf 4374815) (leaf 72019286745091)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 4555263) (leaf 4358503)) (leaf 70926620958785)) (.fork (.fork (leaf 53332689936415) (leaf 633)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 950815326183454880137596371008) (leaf 70926889607277)) (leaf 66526426767385)) (.fork (.fork (leaf 105014032031895) (leaf 58384737)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 57285435) (leaf 95110776004621)) (leaf 140200686117039)) (.fork (leaf 437334549187) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 125906229502117)) (leaf 123709622493385)) (.fork (.fork (leaf 123709622493337) (leaf 58219437)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 16084238292916330507)) (leaf 45631544647683)) (.fork (.fork (leaf 53332690018337) (leaf 85218258296859)) (leaf 70927023743087)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 4571565)) (leaf 52229017165851)) (.fork (.fork (leaf 136905641205941) (leaf 693292363247137775041065943048)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 53926305) (leaf 140204444672215)) (leaf 55056939)) (.fork (leaf 4211023) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 4342033)) (leaf 4276533)) (.fork (.fork (leaf 47832447049751) (leaf 1218209169838954549289179250796)) (leaf 4489727))) (.fork (.fork (.fork (leaf 52828443) (leaf 54712833)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 70926889607261) (leaf 137997098901595)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 54893079)) (leaf 4522421)) (.fork (.fork (leaf 42334217707533) (leaf 56875785)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 451026428647)) (leaf 4456879)) (.fork (.fork (leaf 70927023825015) (leaf 140204577906811)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 1010224359954776731096469012504)) (leaf 437603017411)) (.fork (.fork (leaf 55614063) (leaf 461630923525)) (leaf 4456945))) (.fork (.fork (.fork (leaf 42817151055) (leaf 931005867666333557035696324664)) (leaf 4530727)) (.fork (.fork (leaf 53332690018391) (leaf 1188490447982663666200514658400)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 679)) (leaf 53778831)) (.fork (.fork (leaf 4522423) (leaf 113810124972175)) (leaf 55827081))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 57730333745221)) (leaf 52231030431771)) (.fork (leaf 16079734143533146123) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 11 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 41743278143)) (leaf 101716973658265)) (.fork (.fork (leaf 70926889525313) (leaf 454113813233)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4571533) (leaf 92919001391241)) (leaf 58006419)) (.fork (.fork (leaf 66526426865689) (leaf 1228113899115955198962762645616)) (leaf 44532435656717)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 134702322327605)) (leaf 4407759)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4440501)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4309357) (leaf 55237185)) (leaf 96214716899343)) (.fork (leaf 18143888236565) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 440556167885)) (leaf 80814775779332)) (.fork (.fork (leaf 7194383321030331514884) (leaf 136904835915945)) (leaf 54680061))) (.fork (.fork (.fork (leaf 54696447) (leaf 1238016210762704572061983604852)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 99509359501333) (leaf 53975463)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53689057392)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 140203907735727) (leaf 53762445)) (leaf 47415999))) (.fork (.fork (.fork (leaf 4538779) (leaf 53286355050)) (leaf 4596271)) (.fork (leaf 30238247673863) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC false 3 6 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4571551)) (leaf 4424105)) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 438945358537)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 4374817)) (leaf 124808194449539)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4465183)) (leaf 127008828055651)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 472235418401)) (leaf 52232775721031)) (.fork (.fork (leaf 58384665) (leaf 85221748859011)) (leaf 4407803))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4506059)) (leaf 131407277777123)) (.fork (.fork (leaf 120406926319643) (leaf 138003542139035)) (leaf 4325687))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 822053845287203942044074016780)) (leaf 473846227747)) (.fork (.fork (leaf 44964896879) (leaf 53328528744465)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4424189) (leaf 4489647)) (leaf 53554823278)) (.fork (.fork (leaf 4325729) (leaf 99517815234611)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 112706183602245)) (leaf 4325759)) (.fork (.fork (leaf 100617059377319) (leaf 53332287234073)) (leaf 4506063))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 52642485)) (leaf 101717107974313)) (.fork (leaf 1188499817268455153417153937504) (leaf 70926889590897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4243757)) (leaf 105015105871919)) (.fork (.fork (leaf 40132468775) (leaf 79724190736521)) (leaf 56138415))) (.fork (.fork (.fork (leaf 4276485) (leaf 4391293)) (leaf 4588031)) (.fork (.fork (leaf 14844279480323) (leaf 62129454243913)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4243797)) (leaf 4309361)) (.fork (.fork (leaf 4358513) (leaf 1247920940039705221737177874552)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 841863304062557166928214507588)) (leaf 461765157637)) (.fork (leaf 631) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 62127843418185)) (leaf 4374791)) (.fork (.fork (leaf 4424177) (leaf 1242968575382764907675556167798)) (leaf 4227357))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 70927023743041)) (leaf 4440557)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1262776220732490710621275799678)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 136905775440055)) (leaf 99509627953173)) (.fork (.fork (leaf 69826975162455) (leaf 4268551)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4407775) (leaf 1143928535577249675704961974350)) (leaf 42336097181701)) (.fork (leaf 112711552868493) (leaf 47830433718279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 139104127590573)) (leaf 101716973494325)) (.fork (.fork (leaf 95111044505613) (leaf 61029808201775)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4292929)) (leaf 52822711)) (.fork (.fork (leaf 95115071037453) (leaf 125909316690019)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4407707)) (leaf 55401045)) (.fork (.fork (leaf 4473237) (leaf 4407755)) (leaf 55433817))) (.fork (.fork (.fork (leaf 55450203) (leaf 55531042054213)) (leaf 122608365592731)) (.fork (.fork (leaf 4588027) (leaf 4456849)) (leaf 4555183))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 812149115899473287231209766920)) (leaf 35737953558581)) (.fork (.fork (leaf 69827243728991) (leaf 4555241)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 140200686117023)) (leaf 4342049)) (.fork (.fork (leaf 58022805) (leaf 4260113)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 62129722662957)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4473239) (leaf 4366867)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 1163730740281207899548793618518)) (leaf 99513654485013)) (.fork (leaf 85214097530891) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 24740957921293)) (leaf 136905372803273)) (.fork (.fork (leaf 66526426882073) (leaf 43435608825863)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 673) (leaf 42280214599)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4374789) (leaf 112713163448397)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 116008879808643)) (leaf 5014110)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4243781)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4325659) (leaf 50064736314)) (leaf 105015105904687)) (.fork (leaf 4506031) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 53332555800609)) (leaf 56531679)) (.fork (.fork (leaf 56548065) (leaf 15971647750865510403)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4227393) (leaf 441898509007)) (leaf 58384685)) (.fork (.fork (leaf 57613155) (leaf 33538661785629)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 693292364427837482149534138376)) (leaf 54876693)) (.fork (.fork (leaf 4530727) (leaf 140202699514015)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4440523) (leaf 69827243663455)) (leaf 95115071070253)) (.fork (leaf 4210975) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 51129237069837)) (leaf 140204713140347)) (.fork (.fork (leaf 58384741) (leaf 4374835)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4407683)) (leaf 98416693764227)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 464584073995)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 99513654517813)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4243837) (leaf 577)) (leaf 4211047))) (.fork (.fork (.fork (leaf 4276583) (leaf 47830836387863)) (leaf 4210999)) (.fork (.fork (leaf 4325697) (leaf 47832447000599)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4587991)) (leaf 66527500755017)) (.fork (.fork (leaf 4424109) (leaf 21442020302851)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4391277)) (leaf 639)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 62129856897071)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 48933972287513)) (leaf 4407703)) (.fork (.fork (leaf 4391295) (leaf 812149115899509319876720754696)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4243717)) (leaf 53332689952847)) (.fork (leaf 58399683) (leaf 106115288703145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 51272843340)) (leaf 70926889525345)) (.fork (.fork (leaf 112706183635021) (leaf 4358445)) (leaf 4505997))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 135805324288227)) (leaf 56171187)) (.fork (.fork (leaf 53330676293663) (leaf 4538845)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 65428391780451)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4227457) (leaf 68727732084829)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4407727) (leaf 4358523)) (leaf 931005867666333555936184696888)) (.fork (leaf 68727597867061) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 54628696190)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 140204578889967)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4292893) (leaf 55974555)) (leaf 4260161)) (.fork (.fork (leaf 128106594902153) (leaf 458677773053)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4465183)) (leaf 132507192058031)) (.fork (.fork (leaf 4473267) (leaf 119311441272983)) (leaf 4522419))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4489645)) (leaf 1049843277800734667185996464168)) (.fork (leaf 99517816021045) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4456929)) (leaf 6425)) (.fork (.fork (leaf 49796268086) (leaf 14844950634499)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 72019286777859)) (leaf 57088803)) (.fork (.fork (leaf 117111747322053) (leaf 58384705)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1247918824308831417896466317432)) (leaf 615)) (.fork (.fork (leaf 623) (leaf 48319692832)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4473337)) (leaf 123709622509769)) (.fork (.fork (leaf 52212482138) (leaf 841863304062557166928214392852)) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 5014111)) (leaf 68727329169461)) (.fork (.fork (leaf 42682916941) (leaf 2163392811492445440261135065858036871672676356)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 53598585) (leaf 4456951)) (leaf 136904298930377)) (.fork (.fork (leaf 96214716899371) (leaf 931005867666333557036501762104)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 54155709)) (leaf 66528440279095)) (.fork (.fork (leaf 4571529) (leaf 66528440164409)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4374809) (leaf 56154801)) (leaf 4571547)) (.fork (leaf 119307280507029) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(limitC h false)⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 15 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 1178595087880760525202285363292)) (leaf 665)) (.fork (.fork (leaf 136905372803241) (leaf 625)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 713101823203226734181090525200)) (leaf 4440573)) (.fork (.fork (leaf 4407767) (leaf 57432909)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 30239992635415)) (leaf 53331750395977)) (.fork (.fork (leaf 70927023349823) (leaf 5021876)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4588009) (leaf 53332690001999)) (leaf 85214231765019)) (.fork (leaf 4260169) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4538829)) (leaf 4424161)) (.fork (.fork (leaf 4489697) (leaf 44535522664463)) (leaf 49682331))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 762606125262424593148619816980)) (leaf 121510330736837)) (.fork (.fork (leaf 4432411) (leaf 473711993635)) (leaf 48932092846103)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 43433863553039)) (leaf 58384717)) (.fork (.fork (leaf 464852542219) (leaf 69827109511223)) (leaf 4489627))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 43431850270727)) (leaf 49930502200)) (.fork (leaf 46734143692805) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(monoC false 15 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x347c2738d209b0b34840738d1e9b0734845828d1e9b0334843b08d1e9aff34841bd8d1e9afb34845a38d1e9af7348417183129af3348443e83129aef34841808d1e9aeb13d46904d7381ea34826b8cb111a4135be3b88d209adb0e2c6904d6b922a34826b4c7af0469359e3a785c50c4e217415c89df032225bc50884d101213596695815e9ac723f41914d619a3e24ec21d89990e6e004c6afc4050b49345e68b863906c935764698d211846307c6914d4387d231fc63d8d3f10f62c4c3298bb11a661e346a1856c9ab334dc69885cd12ee2bec06e8653166634726adc9fb0ede17846ab865d09c6356c68b8cd91a9a0e7c279836507f218e41768165035635626adc357088e0d926acc72b1a9d355e66c86a91aa1355616e8879199233344eb4d538d52336c6a8c8c91a9f30b42284d4d9a262d8462a8c530592074c3e08d189a9734c45f28be317ba352c5f18bdd1a7e0c0a6a5cb13192a0c0c38287d701b9352657d8d478ca62cca6a2cd0f138e2f9c5f2807508f6288c2b68b131182116c6a1ca45094535065bd8bdd0dca0c0a69fcd3107d2037443d87d70ca61c145998c971a7b0a8c5d64d3b918a23ea692ca8f0de60c1a5d6cac1175a2e9c5d48a230ada027c28b4bad9a1e271c08d88c1013e288c5d6856c9a7334c469c85cd01ba34945eb83029a4b1d5c2e68afb0ca603744bb8d249a7334c42e680dd17b60c0a69bc7571a63098c69ac93d05462b046998d3517522eb46984d359a6a0cb4420893d07560a8c589809f18ee15b269ac11b0a2e271c6878ba7144534ce5d58baf1a63343c5118d2f9182271a696c357088e138a695c4db07d204f44308b5d0cf603ec5528115136d34a626d8c9916f600f4372870517ae0c0a693c4a30ad934963828d1d192e2ccc2b682a3013d348e15280769a3f2afc68f4d218e42347e42f84b69a3b34745eb83029a3b1c1464a830317b22c4a68dc4cd18a221ba68cc4cd19f621ba68bcae51a2b29ac689cb61079d34460758a951306107c5c44d0f8f5e19d2686c9650be5342e0eb85f29a1329bc2f94d078c7a17ca682c2510be5340e22585f29a030a2c2f94cff8be60c541084cfd8be626a41084cfb8be6103c1084cf98cda1c4267bc2750e2133d640b871099e711d43884cf180da1c42677cb530e2133b649788a499d7161c4524ce995722292673c8b51149339628688a499c704444524ce18fe2229266fc8a50e0e140266ec8a5060a140266dc8a501f2140266cc8a5162e140266bc8a51232140266ac5f30452040a669c5f3083a040a668c5f3002e040a667c5f3170e040a666c8a5115a102a665c8a50a0e102a664c8a50216102a663c8a51366102a662cad50e21330e224871099831c440208312997f1c445908312997b1c443bc831299771c441ca831299731c444908312996f1c441448312996b1c4441283129967102c05f88a49963102c57188a4995f102c3a288a4995b102c1aa88a49957165c0814ca98352040a653ca4d02053296353810299470aac0814ca19092040a64fc4f1020532760818b0d1349326e08183871349326608185691349325e0818a1d13493256081866f1349324e08188b708153246081850f0815323e08181130815323608189b90815322e1f387109913102c2e58102990f102c0f48102990b102c54381029907102c37181029903102c0b6800098ff102c509800098fb102c332800098f7102c136800098f3102c406800098ef102c236800098eb150c1084c7393ee0842638c257042131be226821098db01141084c6b964a0842634c77d0421319e1cd821098cb022c1084c63955e0842630c31b0421317e455821098bb14141084c5b84222e6c2f94c5984221fe42f94c578806084262ac211061217ca629c211163617ca628c211123a17ca627c4ad06253136057831298972b341894c498e6a0c4a623c3430625311646b83129887023c2804c41956a140261fc3210a0130f64578500987714242804c39936a140261bc5fd0a0130d6100850098671c0c2804c318a0228844524c2f8a0219cc4524c2d8a0212d44524c2b8422059c4d24c29842228344d24c278422197c4d24c25842209a44d24c2396ee0c4a610c1b30625307e5288312983b1abc1894c1b95920c4a60cc72f0625305e19e8312982b0c4c043871098271c4c1894c1186260c5c3884c0f8626041c3884c0d862626ac3884c0b862617dc3884c098626085c3884c0786262e643884c0586261fdc3884c038bb62692600c1f513492ffe37c89a497fb13ac4d24bfb81da26925fccb0913492fde3b389a497eb203c4d24bf3969626925f8c79f13492fbe1dd89a497db2694429810297d72694056810297d31ccc4d24be7934a23540814be5934a04cc0814be3934a188c0814be1934a10c40814bdf934a00ac0814bdd934a2dac0814bdb934a0f5c0814bd9934a25a40814bd7934a16fc0814bd5934a15ac0004bd3934a05d40004bd1934a287c0004bcf86260e943884bcd83320c4a5e5ca3d06252f2634c8312978f0a6c1894bc5906e0c4a5e1c49906252f06000809913492efe000871d13492ef6000832713492eee2cc8000977306b40004bb7949e00025dac84d00012ece00089ed08152ec6000891f08152ebe0008a2b08152eb6000868508152eae000848508152ea6000808508152e9e0008aad0815) (q (ReplayFast.packedGroup 6 0x212c58088089e4f3c9c5a64f3d81fe000c2ad87fa9e770c8c79cc647106939fe6f48cf91bf227c473f835d1e6f10143204f358ab6000a76ac7cd0abe3b52799ce250fa231ac1224f31897610ac23f4f2f86ca27ec796c4471df53cae7138ea89e5311c408f4f2789da3a8c5544f2599fa13341b289fb0d96202429d8b7f16013c8e40489fa9e4325bc2684e3b9aae38ec1b24ef59dea20c276dcedb01993c7e0778f1d82f2103278dce191d813c6628986c104bd3c5e20287689e2b14ec68cc4c30d96258468c4f1385ee1d22750cdbf1d413c4670a88149e1f10145654dcf9bd239dc32d8b07088618ec29f89f11b9e36de6418db69e1b38ec1b24f0b9c760d92784c88711f53c1e1a687d69d873b0c1b24f058b4e14ba781c8ef103d3c063e68ed49dff0bdc5854efd9012212a77dc4e30cb93a067408aa49df337a44f84ef793e20ec429f8ef591de196a73acdbd1ce93bce72887fc9d57345c3768eaa9de311fc777c42b067d3bb627b8eeb869a05ec03d86c49a4338246904d1f961e2d5263acc7118ea3486250883d1a4205a468f4ee9971a3b9e19a8eb583563ad468b82ec9d9f03344b78ecf13bd3b963e688729dc7136c1f4834d1d933b243624ed98f9a3b62770c7cd08ee3b7e35d852e9dbb3a743b44edb92de17844ef876f10ba11dc5aa86bb14b6244c2978191131a1f340258ed985b211ac0484ed79aa226340254ed585b20242769c4471a2a0322768ca9312153b3e35d8a5b0a5e06443e68ecb05b20c7c0484ecd8bb21e9a765cb231ba21dea764c07b136e05ec45c85eb09ed3b1e27b817b00f53b1621581ae9d8733f42668d2d93f6344c696865c9d83324c6668cd30431373e6e68dcf19853afe0928a9a9d7b357c13f4ebb954a3ae643080fb0cf62d7275bc8c90bc13ad60b289fa9d6706bc758c42b07f93abe1278cc29d5b124418e8b9c9d4302545a68ea110613aae32e89fa9d5338ac28d4ea78e16356658c82810f6a12e46ac4ea593be25ba751c5d904253a8647783829d3f39443f44e9d880a282a74dc55b02c53a666de820c9d2f05e40a54e95857a3a4e4db821f1172266a744ce89174e288c28b8d390a6a21845ae867b01f62a9408a89b69d2331642454c0b9396302c1984e8f9b7e336c66c83fd0fd20dfc583890f0c7636cc6418c87198534fe6988d3f0fae2c4c64a87049d1b2f0c6ff83cb1d1707145fc82ba9d13343c4e3811b1a7214d44308b5d0cf603ec5528115136d3a1e69b8b129d0b21844db8b5d022a19ec55280fa9cbb38346628b97082a2c1c17b863b00163972741c65310f60c0a740c115136d39367268ba29cff386c18f8a111b72061a737c40d1cde081a73ece69141539ee60e8dff094a0aea73cc41302f2289273bce2b0dfa2cea73acde31341349e5d88d271a6539ce6d1832f11a611f268ec3e90f1a116c3298afb10f61f5c68e4e639c1a398a738cc7b175939be54982229cb3322c7358e59154539b66458e6b1cb20c1a735cc8b19f214544844e69880a2e8a733cc8b1996331c5518e59141139964778afc9cc7071c4c84e6182c6156c33c4e5f885612ea72ec9910b6e330a72dca930825396657e88ef172d395e1728d251cab17643024e538706394647782549c9f1da4726c4050025392e20a855b001539265d18e47880a2e426a1cc7f18f62c4c5d88bdf1a6615b46a184a31a3a29143eb8e450f1935265eb8bd90e0a2c4c3eb8d489c8b2bec3294d3796660a8a6acc6311ab227940f58d369ab3356410182a31c8731e45d64d518d523542720c4cd06ca344c71fc357088d38f671a886e9c770b241ab844709c619744fd4e398a761b2c2664e3784b603344b789df10ba2d5458785e10d52355c28f83f909e611dc35d852f0f9a21cc0aa83229c6b2d843e04d139a26074a68acd15018138ce4bb8d369a6303746984d35940e34d2718c7af14bd38be39f83489c5b236c2994e2b826e2782714c62d048d389e21f80369c4b2dd43e94e2387ca25d2710c5c903c9387e54186de9c3b0b7443c4e1b89aa035270ccaf30ea1385e2a7815a9c2b115402a4e1396561e12708c3a7126d383e2c6819e9c1b28fc34d4e0b853e20ea704c49f0139381e08c89c09c0b18241134e03970a1f7a700c3f312f937fe54786f29bfb0bcc4464dfb8ba2347a6fcc1ef1a3d37de5458d1e9beb1bac68f4df385d6347a6f8c8851a3d37be3d7868c9bdb1ebc4154deb8f5e123a6f4cd1f09661c42662ccc51a3d379e3148d1e9bcb090c68f4de38876347a6f0c0331a3d377e5b88d1e9bbb1f3c68f4ddb87c6347a6ecc9711a3d375e2e38d1e9bab078c68f4dd38652347a6e8cd1f117634826e7cd1f0a2234826e6cd1f137a34826e5cd1f044a34826e4cd1f082e34826e3cd1f170234826e2cd1f0fba34826e1cd1f07de34826e0cd1f0ba634826dfcd1f10d61c426decd1f09821c426ddc7af012d36e638c8d1e9b6f1ebc5bc4db58f5e19426d9c7af0ac2102a6d8c8051a4136be22f8d209b5b017c6904dab967234826d4c78f1a41369e1d78d209b4b348401c83129847308c6904da39a421f541894da195ea34826cfc9031a4136762a88d209b37280c6904d998c9a34826cbc4571a41365668f87e11a41364e68f83f51a4136464bf8d209b1f34842eb8d1e9b1b34840f88d1e9b1734845488d1e9b1334844478d1e9b0f) (ReplayFast.packedGroup 6 0x34e2814ce891a5f31e41014d0f9a5e343a699cd3320522eac5d78074a01741648058652a0b3416469b8bb3175941665d890551625415e64083229fcf32047f35055a0aa415c0818a550815415e82b89a512d6040a82bc00114ee102a82ad05520ae000436a840aa0af26941ed8102a0ab040c0de840aa0a738241a58a40a0a338bc1864d279ce20a8c63f8c7b0f1a2ccc5228d271625413e8028d39190214d4101504d9b560cec2d7504b9c4e2b42824ce0d0e0140366658cc72019411e6658cc91c2e18ca822ce1b199a331c0b58df512493f5e7038dbd1bfe3f5c4cc4d2b98f22eb41518c7d16262ccc6578d2b0aaa39d444c5043888a24b441650419c5637fc37e80b900c240c4384503f9bfe004c50587090672018281ec71b0801400e62a8c53200540ee7048a409a6334c41815039990a321c3554f0b9c060ada77acda30272305c13e4ff39fe63bd41d8501b9c5e16bc61c87b69a7b04f41f484db02be32746a48d3ca00f11c428d4f9d982e368c4b38471118a09f47ce84a69fff32041918fff02aa314c62a8873200e354c80d886f1c6a3c2a803d0070f9940de6578cad047e37942f74d59822a356281ace2f1b1e361c5af4ec19c3226b47605033984635cc445826ea0633b44111502f9c6e0e7a816cccf19aa24227e7cb271f9d40ae42d8dc915a540a61f48d3f09b615b40af84a31a3a2912813cc2b184a31242f38594a04b2ccc34f5023839e31241544d3f97622f6c5f08d3f0605408657388271825407e03a847b1c61407649884b0a0373e846a9501992262d5280bcd4b136e3aec09e501590ba277a769ced306c93a96066885d1d49404e70b8cc919960d3a808cc5318aa3462807c5451b0e1d327eace071fa9403667989089ed70d9462c8c5110de340471a868705920dfc1ab824f088e330c4438f6aa0172f6c7fa813d10c22d7433d80fb154a04544db50098d52147c1fc80f304ee070c1a280310db627f447e887306461f346ab90078a5e178435d876f08ed401608d8517138e288c5d38d0ea0073c34800cfa11c793ffe6408cdb1a9e0c8c1fc815510e61f3429786bb08ee1dbc27985e1073e3b0c6a84ffd908a11e27fdc6470531353629d8c251852314c62a8d4d1a321d1c18880c91b5608527fcc34d1fef17ac763cec70d893fd61f4887b06053fce6df871701293cb61b28f2d1aad3fc6623842f023d3fbe64b87410ee6068c5d64fed998a38344c84feb9996331c67c8725121138fe6a68e3f06c93fa612d86969fcf3a241014fe5998a383454e4d47953a22c26a4cc9d193632641f48d1d1a9229141818d2710f6351c5894d1b80fa36244ad4d1399fe33f41648d131c6a346a7f1cdff02ae230c4aa4ebb822a3aea7f0cea7136d3f7e2ad84149fbb219c7544fdb978a1c9c4aa4fd99bfe32bc65687091faf39344d04fd5927639d27e9c07313161aaa691cc231c1a305c6cf852b1a453f4627d8dcb154d3f1e7068da31f8d3f3e433851a9f9b23dc38a814e9f9738ac67982fb16753f267158cf305f62cea7e3c9c91b3a19da7e2cdbd134239346924eb19d6212ea7e1cfb31c9e34927e0ce03029d3efe6ff878b19161d047098fb31c9e081a7dece1b199a331c7658b5b1e073c0c12a4fbb9bfe306432481c49f7328ec4584fb785921d1a7daccc50e013ece6638cc904e13ec616c8a7d0f9a055429783230d76356c23b4faf9bd2145467c89f09f5b0dfc5ca8ce09f5732ac4ac4fa9998a255c0ff4fa783962b727d2ce0d198a2e4450585e5119a2cea7d1ce0d198a2642770c405133d358e1cf8ee904ee070c1a280310db627f46b188731ab63b827d0ccfb1a5b133469683649f3f11e47cec845071d3a7674e899e9f37071c7b74f99838e05747b78e7916b53d667068cc51eb216b27cbce0d198a16ac17d85e516763e5674d800a9c6714d471987049f27357c5c84f91805e1c5c5a64f5b9c1a331428a8f5a9f1f39a413f4ec393f6197476184e29ee338247b84f8d90e605527c5c42b01a13b0e67f8ec29f1336e450887369d873b0c628886f06ca38d47c3c44705920d5a794c8fb18923ca27c2cdaf173d3e0e29d84c30d96258468d4f819c2a09ca7bfc90d15a53df668486aa9ef716d471d4f3f985a3cfa7bcc85d02693dde12d8a3b1d113dd61ac800918ad3dce4e685e09edf33147b74f71926224027b7ce0d13213db66638cc910213d4637e8f509ed733cc47d4f699e8e138c32e89fa9a9f336c75a8d4e9ecf386c5cf4f658bb208727b1c58911613d466638cc919963d147a885369ea738ac7a94f439b7a1bf43128f4300c13d866ab85e09ea71e0c7a94f5f9c5a21a27aec6bb11b20a4277dcefb13f53d6e2d68f599cf21c027abc9b7117217aa7aac0c9099a344c3a34f538d9e302a7a8ce5f0eb13d3e320840501bd3d366a985e09e9714ec4378f4992c2130a7a3c5b505920d5c22383649e5f147c79786a89e4b3c34354851f07f21dbc27985e1073e2734792884a9e8b156466081609d4f181c7534d5984123562773cee7003d345e68b86ec9dd33ba417f4eb59d6a1caa7a1ce7d061d3bde3b4840504fd3c8e78686a90a3e305416483570bc21f946a88f2300962c041b28b7f088e14ec44386cb11f613341ee8de90a2a37dc77b4d198b6a34627a0cb0116fe0d92791c9cd1e46212a79fccd908a227ec1b2812516fe))) (q (ReplayFast.packedGroup 6 0x38ee71589a319f638ec71a886f164e3cb46a88c4910ce11c41984d519fc232041018cd91aa2268c7d580cd04b61a5c771815f136e22e42f584f702f601ec362834d1a3a349c3298ff50aaa3ddc7968b2719f638ec71a886f1d5638ac3418e131c4a32646ad84770d7641fc1f08d33183611c43a089df11b23ac46058a5b11ca064414889c5206605746b58fbd04d622627d5cc991ab611dc35d852f16de3eac7968b271c5631244338c1b0c253cb65938cfb1c7638d443789fb1e5a345464c8d5b08ee1aec29786cf0ed603246f88faf183642340668b6f105e31247ee508d9fc227ec7968d1519f6316471d8e3510de1b3c0648df11f5e259c66c8d51136e3aac7158de91c4a32646ad84771902080c12d8f770d2e423445c87e90bd623bc27b853f02f601ec362834d1a863fbc60a8c4913e220bc4e28d3f07c13fbe7f08cfb1c7638d4437874118361dac5938cd91aa23aac7158c991ab611dc35d8ea91d62219c46c83e11f5534fe0c88a5b13bd3c4e4098c1b1c56268c6248fce9f5f31646658cc71cd63ebc78984dc9f5737fc4178cf90e82399a7fccd631932356c23b86bb1902080c09a88d910ba25bc5aa80cd161e096c4db839f0d2e22e47fc8d4a9a873f8481488fb19f632646a5839f1a4e194c7fa8d4307d2136c0af845b13f63eac7bd84ff1a7e40a46a183e909b6057c22d8c991a960e7c47d8fab1ef613fc60d8dff1fde349c3298ff51ab611dc35d8fe71992332c2388c0f20523eac47d8c991ab611dc35d852f208640a447d84711a860fa426d815f08b632646a5839f1f563dec27f8d270ca63fd460d8dff1fde356c23b86bb1fce33246658bcd1892222c843809109a23ec44b78a3b11b23ca44f484230522057447084bb058210ac20287f3080e11fc10583cd154632e471388fb19f6351c47d87831a75351e02480c91be237942f7870d12b20b1c68c4f2991f631247138471183633ec6f48f29023e22c436781c70192351c6f88de10092002c5c8855b080a36f400183cd133e17bc07f870d058e252c83c5043905e2dbc2688b270121303e699907f179a3124445851b1a76421c4f48967012213447d8896f147623648468291082605740bc8a6111c134fe4378e3505920d5c79685e1161e2d5442e89df12de0f84268907f01222f3444590869a673f8481488fb08e2350c1f484db02be116c64c8d4b073e3dec2f886830106349c3298ff51ae6306c6ff8fef1ab611dc35d852f0aaa34cc69f8c81040633741f08b6f11b203342688f7701223ac46078c112066302c633904304f60ffc6b45033982237fc6648ccb11ca0a440ae88e1097610ac3f983fd08fe1c2461183c71c4209bc8468ac312762262846cde91162071c6a34eb191f637a46648ccb0a3634ec4728967052222c40ae81c711c23ac46a34d1991a241e27bdd0611fc240a460d8c5907122a6c79f853b1ef634642f08471161e2d5442e89df12de0f84268907f012231247e74faba0c2358c7f088fb183637fc6a183e909b6057c22d8fef18b237a464c8d4b073e0e2454d8f3f0a763f9c6648cc71c263eac7f08d2707d2136c2aa8dff1a86057c22d8fef2112226467d8c991a960e7c204908d1a4e194c7fa8683206610247098dff1a860fa426d815f08b63fbc67d8de91932352c1cf8fe71992331c561878b0e12004c20a84050ab61da400582711eda157c713908510de38d47868e37147622c40e38d46a11b20bc1f089df10ba2d5458785e11c7638d4437878b1c2637fc6648cc70e12004c202876904e23db42af8e2721093eae7bd8d19205e17842388a3b161e2d5442e89df026a0f8483f8fab1c4e1e2c3848e4f10213eae47d8c491992332c28d8d3b13d2259c3678291019205742af88e12116002c33c8fab1a8d422e2ad86c6a113384c6ff8cc9198e0ea448687091c9e09c2843cc491542219c2545085819236846d5833b209a319c1e450839c061c240098415080a156c2d2867915a632944ac4f29982e3ca2840ce1b154214945cf4f2991f6259c794507f9bfe20bc67c8fef1ccd40ce5e69032a0fb383403b82bf0ced41166dc90449d2f33346638ddf1ede36e42098e970af541ee693865319023fd41a68202a05f33f42da90111e1a40ba83cccdd1ebd41de70489009aa7322c6924eeb9c12152a6a4cdff06721c22694cf3f1536244c5aa885d13be25bc066825b0d2e22e44db4f399722331482450579d7620d44db825b0c8e1a5c82b8f391a5222e4151815f0bd6352427b8eeb04053fde6798a089c8f391c4cf4d29936e34a445c8ff711bd353e6a783f90ede13cc2f0839f1d86354a7d8d0671f62096a83acb9120e7101443a507188720b62837c9e3182e3f1a836c58313be206442e506b9b6610ac48750699c2e04fa7f9c96d1c5633dc6178df71fe5401619690049f4f226c48d84811f4d419e018905b868a344e0e18f2f84ee3ba677480f307f23cbc1ab8d130a3e416c3545065a0121c6c4db4ea79d4e26da831c3f909e53aee4db8ebb1a7941863d4905f816a41763138d638b8a3f863a79029a052125c7f05009832e2ece5d990092006358a82dd003073d2ece7619008a053014441a845320513a2674488350c8e31fc1914d399a722eca744ce89176731f410150299fce0c8a79cce71064534de69b8f39205134de63d83229a5f34bc69cd0050a6a) (q (ReplayFast.packedGroup 6 0x475e56b892b2145475656b860b1b21474e56b8a2f18253a4656b857d1d21474656b85a0a39f2b5c15351cd95ae2cb28e5cad702f9472656b8774a38f17ec14e8dd2a38b17ec4758cc2a1ab17ec40390d4993f17ec2ef8c9ea38717ec0f98db2a38317ec0f051bf8bf60b7a8dec5fb150146ee2fd8b42a37310ac0128d56a36f10ac3438d00a36b10ac1d990d4a36710ac44b8c9ea36310ac2d951af885608c28d6c42b03cd46ae2158a96a35310ac3e451a78856133a68ec74b06c234728d2c74b0d1e428a8d1c74b07ee3fd28d0c74b05622fa28cfc74b076a25128cec74b1269466e3a583eaa3331d2c50c51978e9612328cac74b1139464e3a5858ea3231d2c30e518f8d16104462b518d8d1600546c8518b8d161ad45f451898d160a3c74851878d16285483251858d16273c6b451838d162e0a8c0c68b114d45fe345830aa2fb1a2c3c8517b8d1605ca8bcc68b156d45de44c82e106e145d644c84db0aa945ce44c8afb1a694096589877308b6068a802cb130ee64094802517191de28b4680516f91de0044670516d91de2aec6e9516b91de18ec661516991de0bf464f516791de1d946d9516591de24e28b1c8ef0a05458647781f6a2bf23bc3c0515d859e34728adc4c71a3945665d28d1ca2af249c748515583123a428a9c7ff1d2145460848c56a29f17c4851514d872636428a5c577182545262108ff4a28f05bc83251458aca41928a1c91120c945063339064a27f1a0c832513d836e2fa289dc5a317d144e62418944a26f232c6b45135810635a2899c61b1aad44c62938d56a25f27546ab512d83063402895c3971a0144a62bc8d00a24f126c6e9512593de330a891c46521a9448659e90d4a23f018c86a511d83f6327a88dc6ff193d446654c8c9ea22f1bdc6d95115967e212a889c233153544464b780cca21f04f41f4510d89b6057a885c1dd0991442607e867e9a1f16446875107948a343e2518d0ea07f38ac81f4e979c363a5a7e1ce131f853d0e7038f429eb738947ad51059c4a3d6a7d2ce2b1f4939666ff8e589cdb37fc7364fbd9c4a3ef2881ce2b19e63e927c8ce131f213dfe7018f7e9ccf37fc73350819b5642027e6ce031f994136717904c9fb737fc7ed4e8b9bfe3a2a7f8ce2b1fe13d467128b5a9f13380c7c44e179c2e3d427c2ce1b1f09387670e88eca203386c00250ff9c3e13a287ece2b167543ee7158792a1f338ac23150f79c4a01e287ace25078d43ce70b834ea1e3385c29b50ef9c2e2382876ce1713cd43ae7018aeaa1d3387c17a50e79bfe17a2872cdff1545438e6ff8708a1c337fc4cc50df982a286a86ecd9301ad436e70f859ca1b3387c35650d79c3e06c2704ce0902b143565f58942a1a737fc4aa50d19c3a009a867ce090c95433670188f6a19738bc2d750c99c3615ea863ce2f113d431670d8924a187386c0c350c19c360e6285fce250f6142f67128958a177380c25850b99c0602ca85bce250b5942d67128b5aa167387421650b19c3a04ba857ce1308dd42b67098b4ca157384c13850a99c061cda853ce130cd142967178b5ea14730c441650a19966038a84fce0903414276717870ca13738bc07f50999c3e1bd284bce2516e54256701814ea127380c1b150919c4a0912847ce250c553c36712843ca10b38bc1e44d3b9c5e1eda6a3ce1301613ca670984aea087384c5674c0f9c260aca7f7cd9512f5350e70b84e09fbb38ac08f508d9c56184a7d7ce250fa134567128034a06737fc15d4eb19c261ada699ce1310ad41fe71588c49d5730bc4c94f779bfe29727facbeb13093eae6ff85a89aa337fc35e4eed9bfe071268ecc5b11e93b8e70b86e89ef7385c174502f9c2e220a796cdbf01293cfe70988109db738ac03050899bfe081a6abcc5b16cd41f66d1907c9a83333c7108a42a09333148244ef59c1a3bd2832cc2304dd353670d8d4c9edf377c7b74f6d9c263db27d9ce131f653ed67068fb49ea70ef47a94c759c1231d273ace071ce935767068d5c9d97386c7654fd19c5e3f42815ce03205536ee6468dba9ad335e46b44e919b4a3a4268dce2f1a35403e701900e9a53386c4d38d8f0be9302e7158c0a9d1b30847464e63998a398a7cdcddf1f35415682a847a9ff3386c6128c2907fe35d42fa4f13998a377c8244e3b9c763c4c2f08ff905213ec671583b09c6f385c5788a37049a1ba26a5cc810406400c6a589b7069a1b1403d817b09ee17ac45c86971c6e32644db8c8104060e7c6a5834d0d8a01ec0bd84f70bd622e434b8fb10122096c6948d2720ca100444d891b0902072c56e8d410aaa400c6ab8e251bfe3324663878b0e8242243848899002610143b48f6d04e2277470f846b1db635bc6a6501198361d0464082031932356c23b86bb0a5e40447098f3f20ba3f8460d87411bfe332466584ff1c7617847fc8b0f16aa217415c89df07c220bc6248867164e3aa47968e29102638844e28291032214dc84384bb179e10ac3f98aa29e7f41841c48a9b1e7e14ec7158c81040640bc7bd8697136e3b8c45c815f0bd63bb468e5011873e26dc6128c2b2006352c6ab834d0bc21b147fc807b02f613dc2f58d29117214ec34b901104b613fc066896f16de277c4178a5b1892219c0d38aa1032227145938f2d9c4a33246658ea91c52204c148815d0a6e3cc41e34e359bfe332c66387411cb1) (ReplayFast.packedGroup 6 0x1a5c97fcec920f54bf67848f8725df4bbc72052fb97ba34c49758be517c648ec7418d2725da3b9478392f98d2e3b22973cec71dca4b9a97bd2eb17c62f745f687fd1cd23cd4009895321c632143a0923b22d234d497acc8d191e3c2a979cc5518a64bc67db8f5525df33ec71e52ed98fa4b8263bcf631eae3b1c5ee92df1d723a047dc8fff25a140168028c770ee61e340d14c7798ee2eb2975d03d11be3e9c76392e99ffe4b9e34b8f56a5cb48ec8ba52e397ca2f747ff8e430d2e40947ab923f1d8e237c5bd52e19d0e390a96fcbdd221e3a0a96ecddd24e94b6e57792a6a5b3069c6088a4aa5af274487852d58e5a137c68d52d39bba0b1c15e92751c923fb283dcbdd20f54b469238e829c632f9c5f29055103a09ec71852cf98aa314c2da8f14a59b4b345f28be317ba491c7838c97192a2eb47418e86a59b2f7469852cb99163492841ce252105373e62c8cf11b9d3c9e7098dbd1e4d3e667128ddf1f313a866178e131d4138c603a8e309ac3380c6b04f3d8d4237fc60e8fc71f3e25527ecce071fb13f167038fc4a06f38bc6f28df1047e3cf481b4f599c4a3d62883c0750ada288c589845b220d343e03a856d14461dcc02c8d0ea03b380c6ec901ca593368c70684410ced3f3e7158c491f9d3e5e7158f969cf72f1473d4e7799e239da77ccc5902f22ba477c50df8ab60e1486f52c79afa03dc5078798a58b35f456b86610f314b0e2fd8a8d21414b066be874b00ce1e62755cd7b0d161fac75552bf9afa1a2c2348798a57b3164477853f1df13fbe47787d91fdd4aee477856721bd4ae6477888921414ade6bd820f1d554ad662c81471df14ace62c835d1df14ac662c80c31df14abe62c87491df14ab63b690dea5571bbc850504d9b424132813c8671796409a737ce071bca322c6de8dff0f162774737830e9f5338347d44e7f98b21c9473f52a9991e38041b352a7991e38040a952a59c5a0b12951ce2d03a14a867088cc905a539ce60f8e0d1ce54a7e7118cd101b14a76707810ea537383c3004f1198563c427c0cc2b1f014a666128e210ba94a5e6128e2107e14a567118c270b154a4e7108ccf0d394a467008bd113614a3e6d18e0d00ed4a366d18e0d08f94a2e6d18e0d04f94a266d18e0d0ced4a1e7168a66a50b323c7008548a507332470886d2a503383466285e4a4ff38346628a9ca4fb383466281fea4f738a421252799c46334437052779c46334426b52759b7a381c4d04e999c0e3a62939ce071b7a0c3a938ce071b7a17ba937ce21199e0a82936cccf1c4220fa70acccb1c2a3354449526b9996385466a82f89c3338645ea8b1c9b6f2f3c2ad862f1b6d36ee6bb8405052e36ea934cbcf0bf604ec6db526780ea15b4511878d220d49966bb88ef106636ea931cbcf11de110c6db52619aee1a546dd525f9c0e40da6f6ce0f198e37b26f7ce0f198e37ba6f5ce0f198e37aa92ecc15108a06ec42a525b982a253c42a5259982a294c42a4f2d985e05e451c8f2ca4af30bc2ad86931e5949566178405052a3cb2929cc2f11de20c47965251985e1254796524f985e0654796524d821a17fc3dc8864a497003412581eca4931fb44ca875d08c134462a3879d1a22158a804c9b7043e402438d87f49ab326dc6ac821ea07b26dc804903c9e0f080c78387049c6738cc1014fa79f4e080a923c203069a0fa2922c2030a6a1732921c21f1376266a920c30311321b942aa4d358606226443d8d34a47f0c0c372815e9f0f3e1c1b24ea786ca0fb41bb4eb588a2012c464898ca0c711441cf8eb520c53e36228804b1d6a1f9275bceb708a13afe75f8450a0bf0e7c2c1905f161e01ba773c39f00963b9c2794f2f873e147c8314d1f9a3e0e7a830d06107120e7a6b1c1910522358c52d8134a0bb417415c81909e0b06447978f049a27344c39c82909ef30a447bc8d62a0b70c8c417905b08723e32833c3230122419c53e81549ff70c8c4588ffb1d4d3b961918ee502a948f6382813d0fad48ee01e8704a473133406486cb11d13d26064886f1e9223a27dbcfb701913ba677486710b0548de40c8582a0e320bc048905b20e148d6417809120522dbc2685233905e2dbc0664fe19fc20f844174f2181223c848144d1793f623ec68b865c9dfb3bf44fd523193f60194053522f8096147c3f24bb38df60e327b1cbb31ec5304e4228689182548b64228b41128935a642285211ad148ae4228390a45321142495227908a129a912c84516a1488e33e818f2145364633e841b1b21488633e87951289487e33e81271ad1487633e8282a43719f45a252198cfa1e9290bc67d0125485633e82d09aaf05e40958d569a0305e44918d0099c305e43018ce0998705e429e8cc2a42705e45d0521182f2295a907c1790db948360bc8796a417156c1108ce0a413156c0a28cc29b67156c4488db2a40f156c09152058ab61ae2901c55b130d48062ad8432a3ff156c02351fd8ab60eda8fdc55b09b147e62ad84dc9ba7101404d8dd2a3ef10140748db2a3eb10141e651f3880a0ad28f8c405130147be20288a8a3db101401651eb880a0b5a8f4c40501b5437607b8a8521b9479e07b89c31b21479607b818518252fa607b894d17d1478e07b84671289419607b838120c9478607b83371ad1477e07b8b14a3bb03dc48351db81ee077a8ecc0f704f1315e56b89af18ad)))) (q (q (ReplayFast.packedGroup 6 0x300e4698e73180634529e2ccc9198e1e2c4ee90aea787055c6a84f1f9e3e49ca9e0c9dd1e4d4efe2da861f07aa3c529dece411da637c411f92bd0bda426a9ddcf611df6187c1ea90011f0d3a9634b8d1f1d4a096a9dccec7248d4ede5f08bdf18fe3a34883825d1aa14ed663f8e71276740945d58baf1762343a9d8cd6d27414ebe9238f571d8d391e6f089eb20a2391c96d532599b24c929d6ceff1992331c7d993ab86de429a9d4cd5b08ee3f9c82e8d3f262b4c5468f53a79832055c7bb4eb58d524e9466c8eb4a74b3f9c80c9061202a4c529d1cccd198e37e486453a18bce44d275fccd91d7d4e7e6168eb6a73b27246ce928f273743ac9ccd215122d4e5e1639270a72b33dc0469256a7274c0c75c90091d263b1c34b8fff25994e4664b8c9522cd4e3e9758b7b17ca2f8c5ee8d352476325c64a8bad24823a1a9c6cd6f21994e2e7d086a8a577400c35450b180ea41548e152a79bca49c2868c8231832452c4788eeca4f32df484f52db8b564a029c3ca6924e14e263548efb1e8e268c6778d172617306c98552778f8e345a69ccbdd17c63c1c6984d619b26377c6ec92ad2012305c8d4c44125154ab67b18f56a363343487a4fad9982378c49d8d250026357c97a8de31276330469280131cd249cc6718e550ae247cc5cb91651f8a0b1c7ef87f313a2109c5348617195e3eb46658c7b23624ab46718d0719e242dc1be890d20954ab69568625235237fc9368db9008635828d4d0f519a246a42a991b2a35346b472f91a9270a34e28d8cc7b1bc639a49398ce323e2357c8d8927719fe33ec8d992ad047e18949c4902b07464e1a93bcccb1cbe33248788ccd18f6331c6f18e6924e6338c77091f323e23c5c6af91b1235a3bbc8d491a724ee4b6c67191f3235a32fc65d8c99236e340c67890a11ba60f7c8da927900d22d2482552dba5b63c2c9c192ad047e4a1c6668ccb047e189486852779cbe43c467191b1235a3bbc8d491a71bc640ac85490ab1ba249dc64c83a3236e3d7c6789051209549de6719277254e42c4943823f27064aea7d6cde31cd249cc6718faca70b32648db5389a3624e246dc83df270a42629c4cf0b15de4e1e65292a522614e163a991b4a14335f420282ef21414e0e67e9118a16341a494190b0a1a336e41ef909921a223cc8789276a1a341a494190d09a7342dc87a83b9253e4a848784d2fa09e34bc69c9166a703426c74e8fb0a6ff443c9bf92ed22ea2b0c741537fa48a45cc5618d30a6fb1dbc61690631d6e3b0c354537b8812268c99d8783188e346c7d083731c794de637e8edaa6ef4dcc68b93758dfa43f29b9c967047640029b8cf21202a1dbc68f847720ae3b7c780536f9e0e34c2814cd251c9a49ca6b3cd6720514d9e69b8f3b20163fec9b393431d123a1c5d6536d878a41da9b5cf8b20ed2ed67a08efca64736bc991525b921a09ac9afcd3f1e414da638f8f0ca5bf367484a5367a016368c82b8e891c8a4d9c58f838f0ade245c8ef85b51e8e3ff48c18d651d023ae488792df248a4d548308efb1e9a347c9b48bd917ae2f1491e8e7b26be2f1480a93191df63d046588dff058605040e78a651e423de4784931d24b6313c00e86151c72461c6e78d73138a417292dd25b045e461c6c78d6b1ae646248ba905d1cfe38e292dd25b1c421bc46e78e38a4b7461c6c78d732312417471c89c51b9d4d7e9af8e811d722f145ec8d6526aa402c6b891070c92434a9afd18726be2f145ec90151df6319492d8e21195e1eec1e5931d252e3c849b18bb522e9496e92d8c3521a6487c9b2535fa1a61924478935f10394da67408eb9221e3a0a9b3d3671d023ae49aa928f1b0a361c75c935525be443c7418bc51b46052409c8a7121a6206c5ab91d3230e31948c75367a51a4d547408eb8a6cb19248835363921a378c59892751d463cd42b88953216a32947bf4bb5a42a367487590d3212a2ed44ce921f10394d8671390a4a6bf35e4810535d995e2be43fe935ba4ea49c41b78db4a6b339a48925357a48e3a0a9aad10f094a3a0a9a9d0d314e24a329a8c519094a4d2a9a7cedf222248cc9a693351a7d4d3676f91112466003c69f534ba4763a0a9a3d247268d4d26719924517ae34c29a3cd35268245ca9a2d10d16f648ec5eb923ea6872eac5d79266a6832f5c7835061a032418480a933fa222415a99ec9f9256d4cee5a7878320fd4ce658f8c4f0ebe164c8a98d89251d3a463788e90a66f36c495b5335979635d489a4d4f8ede353c8018f4ca667444480a8477246e3b7c69f8f5d24663c04550824d052634ca998d0151ef23f841268f20a65f46e423f90bca65b02e4872532b996632bc0a18eea9f0716d47c15329a62e4c7499390031a3d4c9e66d9325985a3e32991d1011f0a13e470c5321a21e4c7e7408eb8a5db41649768bab175e499a98eccdb0d523ad66168eb4a6373e8477d80291da54c6666d8ebea62f40648309015202e4c5688893009d7f3bf475f5313963e16d48ef8e391f6e00a46d39156a62330b475b530f99b64c3c75fcc2d1d7d4c3e77e92cfa59e3d02986d23326172d3c7e75309a5d62dec5f28bdd261249049765309a48e2f7469a53079856309496c9232a60b309461390911002423a970cc2b184a31242ca530397ca2f8c96f930317ba34c464a8be5248a4b7c9705303a5da38ca980c25b1e76) (q (ReplayFast.packedGroup 6 0x31ec7b28c9f29ff071c93f541b8aa60beca0d54139ec23bec7a38b1f1f0e4dcca218d6128263b4aa7ec9dd215d53ee3e394f986fa3b4aa7bc3cb18323d8477d8f47163e208c7c3937329be4a346088a711eed3b7621b8fb11dba429aa7ac5151e8953ce85b85151a0153c6a4592aca9df372482453b787964edaa76cda1212953ae33c90bca9cf2f1c7b08f570d2e096c8888ec31ab611dc76f8efb1e8e0a1c4119409183252fca73923b1e0253ac60c8f611df63d1c58f88231b3a53a2a75d2ad038e49fc00593ad1c3e11ac2af8d3f1da635bc6d09094a9d34a2453890d2a9cf2f1c1619032a823307ca0854e58d9e1f1c80054e38ae253862a990bca9bf3d8477d8f4713463f7461b908ca81b503485454dd8d8643c2a6dcedd1f6153666798f9b1bbe44141fe8f972709535e5e38f611df63d1c4118c19299a434aa6ac6c302ba43baa69cc1f288553462dd8fdca99f28dc89c54cd98323d847ab869704b6444477d8f47163e3b0c6ad84771992332c6fe8a7111e223fc7ae86fd21e207345308f651da23c4c87e92ad182a368ca65d2891b0a452aa64caa1181d531e6938c811d8e4d5aa62d429216d530e6ee9048a983377482454bf983252f60ab90d2a9770dd4a5ccf65209152de31294b5921a42baa59cd2719024d5aa58d237295f1d6c68d54ad9eae1a5c12d9111202a347c67e8cff278d52ae45e8f5ca9533d5c34b825b2222405468f8cfd19fe526aa40cde52901529e0728c4722a5528e6b593d129463d1c4698f08a94b16f42179000a8233674a0854a39ad62c0c5e691432392522a99fd3151eba4cfaa50cbdd292b3d5c34b825b2222405468f8cfd2929527e3788fa0a93b369c865549b8b7a10bc9e354999bba525a97ed3a51d7e0f54469861f25f9525e3c59458a92b33fc9e45493a7be4eaaa48d24722e94c563b784771fce3de47ae9314a91f05dc8e4873d212e3ebc38f875f1ee952360ed8df11da550066648ccb01725002a45cc171b3a4a3a7fbcc8b1996331c7fb54899cfa43eaa43c0b91eb952166b592df14ea500c4365483904630645e290d31df63e1c58f8c19202a3f8453f8a711ef24a3470b947ea903277478f547fa6e6345a70bcbc517b62f646fe86491c2e09ec7108d71227d51f6a1d8a60a8972f845ef8823050e512c869547b999e334482b90f728524fbaa3cc2ad246d51de6799374a8eb35cc445913ea8e719247ed54719bea052c909909aa8df15747b3546d8ede11dc6648ccb202a3d7468f8cd121de1ecc87953dd9fce3d8c7dc825b22224f7480a546ba81650fc7ab5469a8122dec91f54679eba14e478054659ad64f42a31c2fb21f151867b29280a8bf08fca2ed28128b739249cb54598c4a3c7e78f8f6ca8af0b1c8045455a0ea433aa29cd6d28a32f2c9d0544f83fa403a5e8cc19050e208c63f8d512066403c5df864917862f44883544d847e4e5aa25d00f178607f413d5449a55a3b1a9fcc0e51f424fe471e5447a1f639f49cb54459ade4b7aa21cd9f20fa4a3c71e80291f41510676392fea84b32649d5cd1f1eae50fe80a943f0d2d509e3b784771dbe444480a8d1f28163ad45328ae10f76509c7ae54379ad62f7468f901517b239c463f9025178a387c77d8f47286e44fc9b88e2127565094a0c5437983250daa1fd11104b550f6710860d227e35cc82e53b9990244347ab93b8a8773b4487e54399992331c59890aaa86f2f144118bdb17b231fc21a90d30c92441c6b89134a86b3c0412d53e1963e30745e293e1251d50ce710860d227e50c66b98d3ea757332466393aaa85f3bec7a38b1f1f0e2f646938c7f1ce244348ba90251ad6367460e8bc5227e4a3c83e8c61200150b677d8f4710463b0c6ad84771992332c1e5835121a6345c7ae8dfd280150ae3ac8e5f21dd50a6732881e9e9f3d3c7655427a74a3afc6648ccb199e33449ef93ef1e121d6437e8e5f21e54eae9d580dea84b3bec8018e1f1992333466381cf0586299468b932528164dc49d689f50ff63b2c82e833b12c63b4c82f8de1086e429c7e8909b070627ac6f89170a84710dc853542196623d0aa0fc96704764f1aa0eccc310fd506e74d8143225d4eae78b93ab215550666658cc71e8a3f82a0bc823183a2f1c0ab90d2a7df332c66393eea80747245ee8d6b1b3a461c947907d18c2315aa0acefb274a3afc7a08ec727fe2c7ca0a8d5d1a2e378c5989402a82b364c6cf8ed32827277459890aea8234dcc947540f8c9209eaa06cdd12135502e8018ec31a3d5026640903d1f4d501e68f9014a80b483453054038c4a42baa00c6fd21e130262de842f13b24bc2857ccc9198e3c7c8574fab90263f726a8cd5118123eaa9ffd3a51d7e3d1c9678efb1eae3d8434b825b2222405468f93fd99fa33fc7c153fb978a40ca9fccc1727ef04e494653f58de24fa29f9c23f27014fc67e49232a7df3d1491953ed89ca4fae6d79152a7cf4e9475f93e71e814fa66b58bcd227d4f9e947907d1c7a3e1c71c823b1e114f966279152a7c735b413d53e19b0e44fa9efccff19fa3e1c9eb8e40a5ff349c7228c8127b54f769ee8c9925fe347a9eecd271c8a32047ab8ec727b73c1c5eb9356a7b33d547db93d798a238f29eacb7b248245d49e9cbd724754f465e68b03227d4f3e072913f279b30448a953cb982e278c94653c98c3e0f549e3ce3d1c71) (ReplayFast.packedGroup 6 0x4bfc9da9519222205047ae86fd02ba1b0c79890f0aa27531c9928f611df63d1c7618c7f18f6377c7898f590fd22e4471091691abe44fc6528d7721753cc679890bca8273d8477d8f47298e51d45e69325163e3b0c6ad84771f0e305ca09950f2a26510c7d08e41276a3b4c71e8141039e37c409c907d1a2e4a346c38cf1227e388495e881f0cb642dc9bb880b1ac55486a6393b90d2e096c8888f611d86356c23b8efb1e8e51d469f940917ae443491d81c724fe2e446af95010a824c945bd8ccd198e3b2c71089c527d244ac8bb8ddf298e2f34040857100ae15049928f611df63d1c66e8cfb1f420bec2a986f1226242fc89f926d1aee4114a8f5475979a51d2a8fd01d217654761d192a4aa374ed460c9518a827531c7b08ec31ab611dc76f8efb1e8e208c60b951927721a5c12d92332a273d8477d8f47163e3e1c60b94431da6531c992940916f62f34a878fa11c7a04e483e928d1b26361c6ce913f22ee38841be947f277b390467893bcaa1f2f3460b8c23163e1bc4627913f1b16361c8a58149251154669fd93b4a98f4c94a638f611a4e32049ab8ec71eae1a5c12d8ec31ab611dc76f95192a1e322c7b095131a2e349c64093571d8e3b0c63f8c7b1996331ca0992ad2a020b94735912b0b5649fc00587e91fbe45a43a090e4aa3348cc64595172a2a345ca0992acaa0b39e485e54139a4e32049ab8ec71ec23bec7a38b1f1f0e50245bd93732822307c94792411b26365c804893b2a0f0b1c7e2550f9ec2544c68b8d2719024d5c7638f570d2e096c8888ec31ab611dc76f8efb1f0e3d1c7ad8f012a1e306c7b08d2719024d5c7638f570d2e096c77d8f47163e3e1ca048b7b2822541ca099240aa1f4ab4a8084ed2a1e157c2358ed31a7e5424a8286cf2001543e3c58fb2aa27545ca8954f799e63a6c11f8fb0aa2f322c7b08ec32a2e1d0471a90e50fe6088ca7191b6aa2f3d847618c7f18f6332c6639119193e47e474d8e6b1f9244aaa71ced11f91544e7b08d2719024d5c7638f570d2e096c8888ec31ab611dc76f8efb1e8e0404a898f611a4e32049ab8ec71eae1a5c12d8efb1e8e2c7c7c3940916f6305ca218ed329c63d8477d8c171e8e2c7c7c394431da6349c64093571d8e3a0ca048b7b2a2e3d8477d8c171e8e2c7c7c394431da63b1c761940918fe31ec6f3893b2a16446491d8fdf1d36543ca7b5517a48241bc6ce923b20fa4a249648e3d1c1654448045513a55a54040e6837528023d74a8a8cc121fa3ec44668e2724fe002c7ef8d492a261e8470f8f01049a1a446a35513aa020dd4a8a8cc121fa3d8476182fb225615c46938c8126ae3b1c7ab869704b6444477d8f47050e356c23b940916f642dca8995010ae242f485b81cd28020dd47b08efb1e8e04047618d5b18fe31ec6f0904900161fa47ef91690e82154c32790e522e233044e28fb11c4e10dc99955139da6544c7b08ec318fe31ec6ef8f130fd245a449d950aaa2749046d089c51a7e0cec6b79094aa2b54543a081c72a264392a8acf611d8631fc63d9119223a3f7c72d90e50a4649faa89ce4b24fd538ea71837d2481544617d855302864cbaa87cd492a1b330487e550b9bfe1d04841550998923d8477d8f471346306c99d550798923d847618d5b08ee3b7c77d8f47163e3e1c9b98c1f28863b4c2af8f012837219ca6f55059b56312427292e58f8e454aa73cf611df63d1c58f8f872812349ca0894e725c9538e70f91111ec23b0c6ad84771dbe3bec7a38311163e3e1c60b948b1b3a510c83e8ed31c7a202c2af8fa11a7e3c046308d6f1f0b2a847c254fb9542410aa7bcf611df63d1c58f8f87182e278ca2192891da6364c6cb9009047e4e5c7518e6906ea004c87d93b786724392a66cd0b21793d6e7b08d1718363b0c6ad84771dbe3bec7a389a32619539e9b993caa9af24341d48fc297a3500405c81cd1caa4392a63d32528122deca638bd1264a531ca048b7b1a4e535c741923f29ce4ed2a6bd4c728122dec693923f24824ed45e38f611df63d1c41194d71a2e30840e7903297a348fc9da8c1928122dec91f8d271d063d847618d5b08ee3b7c7ab869704b648cc8888efb1e8e2c7c7c38c7f18f6332c6638bd118323d847618d5b08ee3b7c7ab869704b648cc63f8c7b1eb63d847618d5b08ee3b7c7ab869704b648cca668cf31ec23b0c6658cc71bbe3c4c7cb800b0fd247e4a7a9170a99b4ab47b08ec31ab611dc76f8f570d2e096c9198cf318323bec7a38b1f10463e1c6658cc728863b4c1be94cd1ec23b0c6ad84771dbe48cc43f8e651da2207c9f894f2a99b28245e794cd21a53d6e68b8f5b1ec23d5c34b825b1d86356c23b8edf2466306477d8f47104650246658cc707964edc91d94f7255a377c824800b07fa3d948fc85711e8a145472091b7188e154ca6f94fb21793d6e780890d28264ab46ef90491eb61fa41fe8f65236e538c8b44bd1a4822f447b08ec31ab611dc76f8f570d2e096c9198ccb198e54147b08f570d2e096c7618d5b08ee3b7c77d8f47163e3e1ca048d9d288641bc83e928925923b4c91d8e3d1c164024a0d93f0aa0b4ab4a8082e506ea3d149f8950297a3345ca0892ad2a020b942b88f451c42183428a8d3f1c8244ac6d78c470b56454c93f87c70fd23b4c8b48553217a387c2af8f0107962f42a81c515225554067b08ec318fe))) (q (q (ReplayFast.packedGroup 6 0x1a5c7ab8ec725fe071c93f800b1fbe54041ba85710fc650c47f093251df63d1ca8a8cc1179e43f47d882fb1a921e8489595331a7e35cc89f8e2121ea4ac42948df1127643fa70dcd172a2a33045e78e1b010215c470f94c71ec23d5c76392ff264a3bec7a384091f0e3b0c6ad904f1d7233746b9913f1c420bc487a8fa11c8214a46528e3d256248dc6ca8dcb1b8a37c476992a30d9e1d6c704952d1a75386e69f880b04d63b4c8ba8d6b29d954b66cd8e92a85b50c470f8c811ec23b0c6ad84771dbe544c919825b0d2e3d5c76392471fc2531c9928efb1e8e2c7c1438f871a4e305ca218ed310160df469f91751ae64b7aa18d413298e3d847618d5b08ee3b7ca89923304b61a5c7ab8ec725fe1d047f093251df63d1c7f394312826531c7b08ec31ab611dc76f95132466096c34b8f571d8e4bfc3a08c81248e3f849928efb1e8e3f9c6938ccd198e50b499294131ec23b0c6ad84771dbe544c919825b298e3bec7a38fe71ae654b470d93252826531c7b08ec31ab611dc76f95132466096c34b8f571d8e4bfc3a08efb1e8e2c7c7c38c1728863b4ca938bcf21ca2e5c1118e5522ca3b442b890b724da33c411f8fb0aa5b3ee4a8095150ae22f3ca9690b6a85b34fca1691751ad654a47b08efb1e8e2c7c7c3904f1d72305ca218d9d1da641f494492c91c7a382ca888e92aa533ee4a8095150a822f3ca968ecaa863345c60d943119023b1c9238dff1ec23bec7a38b1f1f0e349ca2194111da645d46f3893b210550c67dc95012a2a15c45e790bd216e154c710912b227e2714a18552d9c4244faa89d413298e4c947b08efb1e8e268c7618d5b08ee3e1c6938c8128ea544c68b952d2a5254bca809515198238ec7b08efb101654cc7698e410f8e542271dcd3f2222096c34b8f571d8e491c97f8741038e49fc0058fdf21c624ec8ba93f50f1639048088f20aa533d8477d8f471f0e531ca898d172a5a3124a3a8bcd282637fc9928ec31ab611dc6938c812a5254042a080570ae242f485b8e2127d244fc6c78d771c7638847b08efb1e8e333466389c5218a39046fa91530f8e3b4a71dcd3f24da444412d86971eae3b1c92392ff22ea1d040ae8ddf210638ec1d48f20aa5b306c58f950f26e654d67d0928d027238f2a89cf611df63d1ca63947528262f6c5ec932502023b0c6ad84772a26387ca9a8f611df63d1ca639475264a2c7c7618d5b08ee3e1c6938c81182e543ca218fa11da638f4405837d20fa34fc6ce911125f245d2a9ad52f2a0254541ba9521198243f47d888cd05f60ce4713927f2256002c7ef90e30f4254cc69f8d631e4209348218d470bce54d2a89d32528263d8477d8f47298e51d45e68ec31ab611dc6938c812a264c94a638bcd1ec23bec7a38b1f1f0e305ca8794431f4239047698e3d19e237c483e8d87227e38849bb5513aa525404a8a857106ea330485e90b721fa544c71082fb27d244ac8ba89c52a5954d651b827aaa67010ca98cdf9256154be70f94c7264a3d847618d5b08ee3bec7a382871fce349c64092ad1f723b1c12d9247222234fc405826b1da645d46d08d6b21294be612d92f9248d54b69238d3f1d8e54ae8888fe99fd23d5aa94cf611df63d1ca63947528264c947618d5b08ee3f9c6938c81199a331c9568fb91d8e096c92392ff22221d0469f942d2a4745d49f48e211e0742dc7818ecaa85b3d847618ccd198e36e476cced90a8215c486290bd1bf2154c8954ed99caa24ec8715377a16e3be45125413a98e4c947b08ec31ab611dc76f8efb1e8e208c7f38c811992332ca0992331fc2096c34b93b91eae4ed4a8d8ec71832491c97f937719023d847618d5b08ee3b7ca09923304b61a5c7ab8ec7248e531c9dc93b518322f1477d8f4710463f849928fe71db253e47dc95012a423d7447f90d29db3531c7b08ec31ab611dc76f94132466096c34b8f571d8e4bfc9dc93b518322f1477d8f471046546c7f08fe71db232047b08ec31ab611dc76f94132466096c34b8f571d8e491ca6393b9276a30645e28efb1e8e208ca8d8fe1264a2c7c7c39443285e3b4ca938d3f208a27d477f908b287250b491a4ed99f7254040e381cd24fe50b400593ad24694dde68b80bb1eba057436190ef039a397c23f90bd29f254047dc54f9a98e4c947b08efb1e8e2c7c7c3944329f250baa93cf471ae644fc71082f1216e39045128cf11be23be2a09d4c717ae4c947b08ec31ab611dc76f8efb1e8e208ca0494752826549ca0994c7264a3d849bb8ed926ee387c7b08efb1e8e531ca3a93251d86356c23b828728122dec9dc869704b6444469f880b04d63b4c8bb8d6b1b42425276cd3b518323b64a9195012a413b6677d8f4728ea3b0c6ad84771dbe208c7f38f631f724ee412d93b52a3244441618ed91a7d549e68b9525221a4ee491d86971ec6071c12d927f22223d6c0058d3f1e0211ac9d65525a76a073ca8d55239df63d1ca3a88231d86356c23b93b52a3205041618f5d1ac611ac790552186ea07347b08ec30dfa39dc8098a0522554ddea09937718324ed49dc95211ec54ddea098f611df63d1ca639475179a4c944118ec31ab611dca048d2726ee5404a908571276a546485e81412a2642dc71093e927aa154c0ae912b138a358a9bbd4c7264a3d8477d8f4710463b0c6ad84771fce332466592ad1ec63ee476393b904b6) (ReplayFast.packedGroup 6 0x96c88890151d063bec7a38aab1d86356ca048b7b1e66345405487c51c461c7c920923724763c4c1d181c70e8250b68da83fcaa5b411469f542b937e48da74fcf331c79534ea928f611df63e1c7a38c17277654d4a9781391b1238f47d0875f27c9544e7b095251d86356c23b8efb1e8e50245bd951327a22c0ca3a8d771b0e35aca9794d3277245dc34b8f631bbe096c8888d3f1d3e50aaa69d5251ec23bec7a3882329a6546aa89cf612a4a3bec7a3882328122dec91f93b5178e306453290329d3f3a7c824542baa4a3d847618d5b08ee3b7c77d8f4715563e1c6668cc7208a3b4ca088fa11c8238f46fc90c51c3e284479984bf1e01534e53293b4aa5f54947b08efb1e8e2c7c60b93bb251d53ce7b08efb1e8e268c7c386c9294a306c6248b4f1fb93c0e47f8f76aa6b54947b08efb1e8e2c7c9dd928ca98f48ec88654118ebe313c5b49412a9f30cac6a154139b4e454aa70cc490de24b966d392e4aa4b54947b094e11a2e504c9928efb1e8e2c7c7c38fe71a4e3204a7c8c8b2a2a5044a7c9413191654547b094e11a2e306c77d8f47163e3e1ca638ec7255a4dcc7819534a98f53e4a639325282653cc64595151ec2538468b8c1b2a4a387c7618efb1e8e0a1c6938c81248e4bfc3a08e351cce43947208c150fe63f7c78191b72a5e01cc2a98daf05e2447c8a98e010f8e3b4c1be900f22e95046888825b0d2e3ee47ab941129a63b1c769924706fa45d2a7cd5251c3e3d84a708d17298e4c9477d8f47050e208c64094f91ec24c94a63941329c2345ca79942b1d8e3bec7a38b1f1f0e332c66395131ec24c94a63941329c2345ca79942b1d8e405460d95251c3e2f6c5ec8ec31ab611dc77d8f47050e50245bd8ccb198e311c78192ad2a020b947a28e210c1a50cc69f8bc5179236bc9da827b22a61f1c769894b06fa48dc8bb87e7201d544e720851519f23d14172887f2a023be49568df129a63b4aa7cd11104b61a5c9dc8f57276a546c76383cb248e3c842af890d2a0b53b47694f039ec2538468b8c472a4a531c9928efb1e8e2c7c7618d5b08ee3e1ca6993731da64a3c4058d891a7e0bc48a9542b9df63d1c4118ec31ab611dc6408cc91996331c92392ff221a4ed4a8d8bc5017650cc7ae8f4502ba1b0ca1554f3aa4a3d84a708d172826531c9928ec31ab611dc77d8f871e8e349c6408ccb198e51d4a79949f2a5e54247698de110160df48248d3f001644448fc825b1cd61a5c7208f5727ea539e7639490aa133d8477d8f8729ca5422a92d325282654946458f6129c2345c77d8f871d8631fc63d94e7264a504ca928f6129c2345ca638efb1f0e3d1c7f38d2719023c0c888825b0d2e3d5c763924725fe527c7dc8e351c8231449fa8e3d22ea154ca8254e7a98a1454a8a8e4118a238f4a1892ff22323b1c7ef92ad1a4a24eca7354318e82154c87290bd2a2f39542b8549f979a306c58f9373251e4a346c38139227e527c71e55259ec2538468b9413298e4c9477d8f4710463b0c6ad84771f0e3f9ca9295172a4a3d84a708d172826531c5eb93251d86356c23b8efb1f0e3d1ca048c81298a3884a19860d0a2a30445e28d3f1c824ed46288daf221a38f48a992472476154c9b98ec7217a50c49565517a222096c34b93b91eae4ed4a8d8ec7178a02ec97f94c51c42183428a913f1c82363c6b98c4722a6358c9b9815d1f7250c485e53fba76a30840e793fa9e073d84a6394131e064c92a18d5010ae153166658cc7298a3d12a92cf6129c2345ca0994c7264a3bec7a388232a4a4ee434b825b1e064442a70d4e128264c947b08ec31fce32046658cc72862545ca7c943129c2387ca09932519e6531c7b08efb1e8e102458f8f871d86356c8278eb918fe31ec80a951305ca21fc73291bd193e5404768881f1f9243f47d88e3d1a0223344e88e270a2a43d477c8529194a36546e58dc51be248dc83b8ed329b21d6c7b1952d210953e6888825b0d2e4ee47ab93b51d8e306492394f91f72540417283751e8a3f2ca815431a9c2504c992951729e550a6645900d285243d2a79cf611df63d1ca63947528264c944118ec31ab611dc6938c8129e6387ca6393251ec23b0c6ad84771dbe3bec7a38287104650245bd8c81101609ac2358ed329da491c7638f570d2e096c78094db22ee35ac6d09094a9e734fc888825b0d2e4ee47ab951b29b63b1c117925b248e4fa48ba54dba76a0b0ca8d54ed9a4e45d46b594eca9b3305ca2154e1a8264c9467994c71ec23bec7a38fe71a4e3204a708f032222096c34b8f571d8e491c97f951729b2444412d869727724ed46408f611eae3b1c9238efb1e8e2c7c4118f87285e3074a8c944305863b4ca6d8f20a9b33ee4a8094d90ae245d485b8e2127d15386a099325298e3d8477d8f871996331ca708f611d8621fc7328ed1103e3f24a7954e19e8a544c28a91111c82096c62886971c7a3d5c7e48ec71d364bfc33c94e0aa2733cc7618d5b08ee3bec7a38ccb198e3d145048bcf28655416a828f12a9b710dca6d94389e073bec7a39475179a3b0c6ad8477199a331ca198f031a7d504ea6393251ec23b0c6ad84771dbe3bec7a382871fce349c64094132a2648cc7f0825b202a1a5c7ab8ec7248e4bfca188e1f285a3ee4a8081c724fe2e448398e1b28263d847618d5b08ee3b7ca89923304b63f9ca168fb9298e)) (q (ReplayFast.packedGroup 6 0x33cc37e90fd04ce397c87886c325fd4eeea928f611df63d1c58f8f871fce349c64086971f723d5c9dd8ec72a724fe49ab55399ec23bec7a38fe71a4e320434b8fb91eae4ee476393b527c24d5a70dd5132a4a3d8477d8f471f0e386c68b94a5183654e49e692f9279a54047b08e1b1a2e306ca928efb1f0e52947a38aab1bc2382470f8faf1c4254dc7d08c4729bd382660d8f611df63e1ca528e091f42311ca6f52f99da64dec7b08ec31ab611dca888c8b2a29544676f8d27190248cc97c9510aa6f306c7b08efb1e8e268c7c38ec31c7a44ac2388df11fba305495853cdaa2654e47b08e1b1a2e4f34a928efb1f0e52947618d5b08ee3b7c6938c811e724ab412d8ec7222248cc923935725fe322c3a0953729de320476392472222306c7b08ec31ab611dc76f8e1f1f7e3d8477d8f87294a3b0c6ad847729be1864a968c15188e34fc79b8e411bea508a7dfcfbf1e0153be76980a90e5a3b3c8ba8f0113ea0ea4a775537991654947b08efb1e8e2aac7618d5b08ee3ebc1bc80e51a7e390467c9536a9df3f7c87054238e4a4acaa15cf5d1e415446054951122ea0f04a09ce5b1e2554e6a898f611c36345c9e68c1b2a4a3bec7c394a51d86356c23b8edf1e8e54e434b825b24663d8ca8085412826544ca9c8f611c36345c9e68f632a0207347618d5b08ee3b7c34b825b24664444a928efb1f0e52947a38aab18fe31ec6f090490fd245a4a15912b1c1237c467c8e1f256238847d754139da64dec767d1111e8e333470f872d13a634fc7678e210e4a39046239412a857306c77d8f4713463b0c6ad84771f423fc471488131eba2bdc36190469c13001c7b08efb1e8e268c7c38ec31c7a44ac2388df11816389c84d53cd983654947b08efb1e8e268c7c395350272076471e8ff11f41386ea8995251ec23b0c6ad84771dbe3bec7a38aab1f0e349c6408e1b287648cc7f0825b0d2e3d5c76392471e7254049ab92ff09da07342a08741038e49fc3f48b9107fa357c9e68c811ec23b0c6ad84771dbe48cc12d86971eae3b1c9238fe1202a549477d8f4715563e1c704942b1fc23b7c6648cc71c3e54b4a119234a8573ccc8488e3d1c460bec823942b23714f367699511279a0394a988cf11c8154467f08edf01521cb44e99175246a34fc6ef83a91f1154b66938ac70c3254b48ba500196d229cc8004f3999023d8434b8f571d8e491ca928efb1e8e2c7c7c3904f1d723f9c6938fb9182e4eeca9a948b2a5e11046c98d8726ae4bfc749917527f21d04163893b227e2f3c7eb543b99e63fdc733887f067250ea70dd5132a4a3d847618d5b08ee3b7c77d8f471556208c7c3940916f6386ca8084ed0a82213ca9c869704b64444919901519e63ce45eb951b221a48eca88940917ae443491d81c724fe1fa488895251ec23b0c6ad84771dbe3bec7a38aab1f0e33246638e0929de387ca9d940916f62b1c30c9040aa77508c78055119da654c49e68e1f129202a43e28d1522ee48dc71183a31aa93ce67b08ec31ab611dc76f95132a721a5c12d92331c365404172940916f648fc9da8c1919e63bec7a388231996331c8198bcf141154c6710837901ca34fca988e409c13388407295291c8153be6f08cf31e663e5c71e542b93d650ac7ae5041aa5a45daa9ccf611df63d1c4118d2719024ee47ab951b1d8e4d5a9e6cf331f5e38f45b48fa09c3754947b08efb1e8e2c7c4118f871c36546c9dc8f63182e4eeca9a93f92a5e04e46c48d871c7a44fc9e68fa09c373d8477d8f47104650245bd8d2719024d5c91f8ec7276a4ab460c953514e23542a69ce211a29544ea928f611df63d1c7c394f31a2e544ca698e1b27a251d46c78d771b0e35aca9c84bf0c6a41047b08ec31ab611dc6648cc729de38246f08f5d1ac63ce47908f17086e5442820ced328223e847208e3d19e229cc8208cf11ec23bec7a384091d86356c23b8ccd198e54040e6854106ea50047d88d631c4e37e48658e1f218941067b08ec31ab611dc76f8fe71f72410412d86251e0154e670d95251ec23bec7a393d11ad6361c6c78b0329a653cc68b951308122aac7c395391c3654947b08efb1e8e4f446b58d7728ea2c0ca6994f31a2e544c7128ec318fe31eca778de120923ce400587e907fa3cdc7ef916522d23c643a0953b2a4a38947b08efb1e8e2aac7c38ccd198e37d486490c524de387c67d8e9eaa773504a9491b721ca33047cb55399da650447d08e411c7a33c45398f331a2a1cb445e8c71214a389ca9c9501208154e61ba8fb0aa6f37e47f587251c7747e495755118cc6429a820cf611d86356c23b8edf1fce349c6408fb9255a096c76391111e02491c7ae917507524102a94ccf12a4f37c495e54ef9ec23b0c6ad84771fce349c6408fb9255a096c7639111248e34fc8ba90451bce05ac2a08ecd127642a270dd4d31ec25494a798d172a263b0c6ad84771dbe349c64093571d8e3d5c956869704b6386c25f94991e01386e7b08d2719024d5c7638f570d2e096c88894d3255a5494a798d172a263b0c6ad84771df63e1c7a38e1b1ec25494a798d172a26534c6938c8126ae3b1c9568de12092002c74d9515198208fc7d84e1b9da650447d08e411c7a33c470d8e210aba34fc6fc8ef92562052c7b294ef274538266f090490016422ca004e1baa4a29cc7b08d2719024d5c7638f570d2e) (ReplayFast.packedGroup 6 0x309c615902f262a0b1c5e886fd280232d4a0286aaaaaf54949ee8c172a8632647528823276a2f1c819555597ba4eaaa2cd45919163264a9294d726f6555468f90152222096c34b8f56a8b349046ce92c920123d5c34b825b2222405468f955526f61e2c6eb9458aaa3254c815555598aa314c6128c291932549471a8e391c7a154ca14860d27522a846948e1f0a4a42f497894f70cf14c1e3b784771dbe4c1c88854ef9992331ca7753bd9c7e524aa21d52527ba305c64c8b1f1a4e3204763924726ae2f34a3a93a928863264a928ec720f6347c80a911104b61a5ca3a93a91902491c693950f0e824ef45e68ec720f6305c58f904f1d723674a45907d25923dd474982af1bae0b1c42895552a4a1e2caa89484aaab554c87153bd9db245d2a21ceb51df6345c7c394431da64ef437893f5227e45d46bb816b208a24ec6f39554a77b3bec58f8f8728863b4c6408ec7248e349c7d08e3d20fa364c6c38d9d227e45d4710816b27795556aa790a8aaa7393493a555189564dea76ccc99199a331c6dc826b1db1553e76685409d4b50245bd923f27722f74752554d9a4e32049239357221a546aaa1d3a51d7e3d04a92876f08ee3b7c97d92ff1d8e524caa18f08aa974ed460e9518aa9324ec7e25547aa4a4f7460e93c2aa8b378ca5b55439e3254949ee8c1725fe3b1c3b784771dbe4bec6939409163e208caa0923b221a3a0ca8d950f295a41f46cb8d9d27aa24ec7d68d491faa0b1c804543d999e347ca1e5541aa4a4f7460b8b1f104650245bd8d2717ae41bc91f924127864ed449d8fad1a923f54a9fc9d10c2e43f481890e29a933a8c73483750026352487e4f158b6a08ec4b38f14a80f1dbc23b8edf1fce48cc7f09301280d54f658f928f251a36246cf813922a64bc274fc46b1f7941062da8c1f251e41f411d8f14aa77233ca11caa11a513f0e3c58fc2aa5b08ec4b38f749f7f332466394ef921a42aaa9bc917242a424a704cc1f163e268c94681d91fb94be69cb8e4d21c9532e6d18823163e3ddc53888f1299554c644a90fca6f71dbc23b8edf1fce3c049809370aa23313c9895307a02a347c6138be517ce30ac9838e370bce09eaa5bcb31296d3ce67c383d50c3e4bbaa8acda7294d4f3615e8fecaa733d8477d8f4713463e1ca9c8c471f423d4c71e553998363d8477d8f4713464cea7fbcf611d8631fc63d8ff719e60b947338741193d4fee6938c81248e4d5c88693faa7471c949d14e1b917a425aa89d23f27695496a928f611d86356c23b95131c3654e49e68c8b28764fe468b87431eba444412d95151e714f367b08efb1f0e54949e68ed32002544ca9c8ec31ab611dc76f8f472466096c79c951126f63d847618d5b08ee3b7ca89923304b61a5c7ab8ec72a4a54e477d93cd1da63ce4a888fe11f0e400470d8f471556349c64095012a2a4d5c0e68cc12a62500478685cf1eb94dee68b8c1b26f54f36a8995391c3654947b08ec31ab611dc9e68c8b2876345c3a185b127f23d748888f2104b63ce46f0904900163f7c3c58d24a79b544ca9c8e1b2a4a3d847618d5b08ee3b7c77d8f471a4e32049198fe104b61a5c79c8f571bc23b1c824924700163d947ef8e9b21164f347f08edf28023d7429c9235086e4eda9e6cd170e8616c47ae9235017243948718cc1179e0ea49ab91752a624eea9fccc8b1ec23b0c6648ccb0172399c8728cf90fe639548958ecf9cbe54be4c590f0a77735ac89f53b79f6243ec66093b6aa73386ca8995251ec23bec7a38aab1d86356c23b8f8728122dec6648ccb198e54e49dd8ed32002540417281cd0a8254bc7a28e211d9e544ca9c8f612a4a386c77d93bb1da654041728ccb198e0734a978f451c420dd47c390011e8e2aac7618d5b08ee349c6408cf32a6a3f2c87e8bcf22561bf439293f91eba34fc2e789d31e194fe6888825b0d2e3d5c9dc8ec7276a4d5c570913f1ae6358a767cd170f761d0c9da910d247e4ee45eb86972476096c8888ecf1eba3c343618e2321dd54be7618d5b08ee3b7c6648ccb24663f8412d86971eae4ee476393b525fe1eec5708d171eba537637e94dcaa6b332c6638cf31412385e172887f1eca3b4493f88cd21f94eeea8995391c3654947b08efb1e8e2aac7618d5b08ee3e1c6648c7f18f6332c6638de12092002c3f48f6523f23a6c84593bb1e8a38848b494151a2e52943dd8743276a4ee434b825b222240547ae86c321e243bc4c58e2306da44ac78692370e4a29b469f53bb9d86356c23b8edf190248cc7f0825b0d2e3d5c7639247221a4ed44ae87bb15c248d468b8f5d086e4eeaa0accf321fa3ec437e843728ce096c34b93b9276a2574570942aa8cf3b7ca339110a7771bf487d55399c36544ca928f611d86356c23b8edf1df63d1c58f8f871fce32046648ccb2a72386ca928f611d86356c23b8edf1df63d1c58f8f8728122dec64093bb04b650547b08ec31ab611dc76f95132776096c9198efb1f0e33cc70b8ec7255a305ca9a952f088204e46c990091c7a0b1c17d823f24e239f487e4e179ec23b0c6ad84771dbe544c91991111c36549477d8f471046349c640924726ae44349da8bc518322b847ae8e1721a5505668b94a50f7616c49da8f01221a48fc9dc92471ec6522c8bb8763282954e676994d91f724ab412d8ec7222248cc923910d276a1eec5708d171eba))))) (q (q (q (ReplayFast.packedGroup 6 0x4d5c97f93fb19324c5456d949f28ea549464c93a91a4e3324665815d08d643bc7de82c11c423c5c9f4943922e9527e75a8efb293e3e1aa87cd87251d510e3c590e2a82f54949ee876f08ee3b7ca0492fb247643549e553abaa864e9475f8f412a4a4eac763946b277a3ad4784941717ba5094a218f192a4a3b1c5ee942527ba305c58f94091a4e543ca56907d1b2636747d693d4a8874e9475f8f412a4a505c5eb93dd182e208ca04923b221a536c9bd952517ba3b1c58f93dd2812349ca8794ad20fa364c6ce94b727a94eaea9293dd163e208caa18d27190241ec923935725fe4434a3a8c9927564ea468f9443276a536c0a0937b262a3bdc75a8efb285e3e1c6b394d928723b4caad83829a931e2c9bd54179d8e54949ee8c1706222c7ca048b7b1a4e3a0c91f9417276a352464c94591a4e3a0ca048b7b247e505c9da8d4919323b1ca9293dd182e2c7c6d18ccd19961d045d9940916f6349c6c98d9d1f5a49025d9d289259203140ec8a7102923d5c8048bb30d2e54fc12d8d452222405468f8c27185230ac6eb82c71cda32d465e9249249649348848ead25c2442ca4b815d0dfa344459486b306821882a4bd315049a525c9bd52e1946a05340c54e6daa4a2f447e293150f1609349bd4d45953e2924052553f8bba048400d4d49aa4a4f7460b8b1f2812349c91d89e320de4a249ea8d931e323eb649d8fad1a9254fc93a54179d8e54949ee8c17163e208c6d18bc7058605049bd941719324c549f386151a8a4a247ab869704b6444480a8d1f17ca2f9c86986490c7e39b2a0bd4091a4e3a0ca9293dd282e48ea736c27b1af2452a6a2d40916f6349c6c98d9d296e49029f3c15d1992332c36190ef10c6298472f91651da211fc73b90bd21ea11ac936555b9ca2411277bcc992a4a51d49d48d2708d605747de8e2127d245d485e8ef72871550e9d28ebf1e8254949ee8d271902550caad93ff1d8e4d5c5e693a51d7e3d0478a8c1f189255549f3838f244e2d3c7ee53e7979a3c542da8c1f20824a346c3813922863d2c3788cfb1c7155663788bcd1b12361ca91ce912285555678a8c1f1b4647248e79041251a3f746c289f323a53b662a9874121ca1fcc03991b51c02549464c93dd28122dec6938f570d2e096c88890151a3e3b642a9874121ca1fcc03991b5183e24c48048d97251e04c4a18837d25e53b6692094311c3e403aa85cd9d2511556eaa1952527ba349c640955b274a3afc7a0950b1932549476c95552a4a4e9475f8f412a163b6464c8ea513460c4458f93dd183e3124715940916f6349ca9193b52ab24f9ca928c9909fe3d5c34b825b2222405468f8c271856314c62a8d45114624ec6458c992a4a33246658cc71cda349471c87f3002638f472f8f170aa63efc9bd8e37262a2b6c8774d459a8a409c5e5937b25c224340078e6b27514f9e9208d9d29164a24964907d047604c47059009295a4bc46148c251c6a4f9c2a9814325f2387c405855f2752508c9bd52f9a17a4cbc13f8e291dc23aa47138fd0aab35494a858c9927ba307c4d18ea52a464ed427f8b1f189250245bd8d271c121d0411d813112ce4bc4aac92411b3a4a2496481d9201243547548ddb184a30ac71382a9179e4be2aadceb51df651ac7c38ec7293e4d5a735c60d1cd555663a0837d1bce24ec8415523aa4a208c9ee8c1f178e40ca9d5cc9927553b669d28ebf1e82542c411952527ba349c6408ec726ae4fec64c95251d8e51d49d48c81248e31249d28ebf1e82349c6668cc71c12543c3a0813112ce4bc44058ed92a4539ae64c8ccd1996331c7658fbd13ea3cdc2a991f91cd644b2a85c9a3163e54949ee8c1f1892368c3b784771dbe502469392fb25fe3b1c86a93cb251a4a3c7ee923b1b0a27cc7418bcd2295435611d89672959550e9d28ebf1e8254949ee8d271902550c7a393ff1df63c247638eb526ae4bfc9d28ebf1e8232049ff8ec7248e4434779954b280b305c64c8bcd19024ffc76392470b6a549469394050e824e9475f92cf2a4a326468f90152222096c34b8bcd209e43542b78ed92aae4ea286ac741182e16d475c90d51b26367c7db837d1276542a86ad28f251241f49648e0b1e963a4c67d855305f624c471c911f21aa00a474d857122623edc87d817f217950168ba8d6b280a15bc8c38e210de2222c71c93a91bf233c495e881f216e387ca4254059b3a35ac60b93a51d7e4b3ca928c991a3e4054888825b0d2e2f342da904f1d72522c944907d2592382c7a58e9319f6154c17d8e390de200a48c38fb710da050c9978e1f1f81555e4458d73230d3bce64c93a51d7e3d049ff92cf0b6a349c6408ec7248e2f3440d8c1716ae500c8ba91c90f56549468f90152222096c34b93a51d7e3d046d18ef3251241f40a48f750de2313c8c38d8b23a53bce5e69525209e3ae46668cc71b26361c6cf8d97230e3edc7498e2111160df411f93a91d963bcc9cb53aba0f64eaaa71cc8b1996331c3a08e5921ca1fcc11194e32709550eaa18c99274a3afc7a095252aae510ca358eb5277a3c24aaa952527ba305c64c8311163e50245bd8d2728b2349ca9293dd182e326445184ff163e50245bd8741280a1d0464c95251276438c3f980131cbe3c5ca00931529de4dec983825b0d2e3d5aa02d2411b3a4a249648e0b03b229c48048f570d2e096c88890151a3e) (q (ReplayFast.packedGroup 6 0x5248a58c652959515e9d28ebf1e823b1c9ff8b1f2a4a550ca0393dd182e349c64594572a4a4ef4a0b8bdd274a3afc7a09543280e4f7486a943b1e11515ea45928f22ea364c6cb893b28ae3f12a0bd3a51d7e3d04a929543280e50245bd8d27190233246659357247e3b1ca3593ff277a2c7ca0b8eb5292a326476c93a51d7e3d046938c8126ae3b1c9ff8b1f2a865494a3593bd282e3ad4a4a940727ba305ca048b7b0e82322caa0948b251e49046c98d971e62402276cd3b51db21eec5708f09262a33cc36186fd21e2298476890fc9db33b1c9ff89a3163e208c76c952527ba3b1c9ff88232a86501c6798b1f182e5094aa3928914e2354276cd52527ba305c9d28ebf1e124bf494681d914e23b62798c2c729fb24ec7eb5541a8764bf276ccfdd18223ddaa0bcd2719024d5c76393ff163e0a1ca048b7b247e5494aa19407274a3afc6658cc7282e3b64a0b95411a4e32049ab8ec727fe2c7ca9293dd2a86305ca048b7b274a3afca7e9417193255046938c8126ae3b1ca9293dd274a3afc6648ccb284a3cc47f395251a4e32049ab8ec7284a4c04888901517ce4eac64c93ff08120c4458f8287104650245bd9543280e4f7460b876f19e6551c9448a7129d6387ca3c8e1f1fce4c048889015184a30a43b7826b06fa24341dc93a925e64dec91b8d291b5608f40709084a8f3490486992df201e2f0c6b7827b27521f9ca3c4f319e120f2c05d813126f64c54979815d0d8643bc2af8f30a9fb522c94792411b26367ca1292f306fa53ac78483cb26f62cc4a7e4ed9a76a1d04a718c8b1db153ae7f3930118aa314ca9294070ede11dc76f94c50a2a38e471e93f10aa63a6ca7554179a4e32049ab8ec727fe2c7c411940916f648fc74195252a86501c9d28ebf18fe31ec6658cc72476505c7848cf328764ed4a5f8bcf14120b947328c9f103e38266678cd121e9501e3b784771dbe48cc82b9406aa83349c64093571d8e4ffc58f828728122dec91f8e832a8654949d28ebf1996331caa08c99280e38246938c8126ae549476393ff163e208c9ee8c1728725494aa18d2719024d5c741940916f648fcaa08c99280e3b1c9ff88a3050e4f749d28ebf1992332ca128c271856394ca928d2719024d5c76394252a863264a0393ff163e208c9ee8c1719e6551c9448a711aa1394e784813125e6501498a815d0d8643bc845867921ea42f43068e1f06fa4ea4a229240a8734a345388d509c134ed43a094e319163b6672c8f0921ca3b649c287f2a80b23fc409902ea28f24c48da55479d8e364c6cf8d9725e6402411f93971cfa3ec2aa0cec727fe2c7c411954328124e9475f923b282e3c24aa0943b2a8e4ed2aa1d52527ba4e9475f8d2719023d04aa191472a8654949ee94051892234c3648e08a28f16d496793ff277e3b1c9ab92ff160632648a384bf26f62f346408ec7248e4e9475f8f412a4a349c6668cc7206215bc8ef91871b1e35dc6b98d6b29ee4ea48ba8e391bf22844a1c8e532189451e5818c81274a3afc7a093ff1d8e491c9df92cf0b6a40c464c8b03179a54946938ccd198e15bc8e491df230e1cf46c78d771ae635ac68a8faf275245d4711835b1c3e417c1d194f71aaa38e43988df91ca24312a17d065016d3bce2988faea89b3ae46c98d9f1b2e3edca268e929dbb552c9da8c1d2a1d40c65e68c17251e4a346c48d87027241948a08f7529ef313c8ab550f90362d5c8e4950f230d510e2958fb1047e4bc2a02cb1f2a864e9475f8f412a4a4f748278eb91a4e320460b940517ba4f44a3a8d231aee361c6b5928f20fa4b24a50861f25e23b1c92392ff22ea32646f38d1f27524054822816b2222150412d8ecd0d2e42ec4988e92a80b549458f9543274a3afc7a0940916f6349c6409357247e3b1c9de8f09292a3264a028a65097e18d49da937b262a2b6ca0081cd1caa510aa02d5251a4e32049ab8ec7274a3afc7a09543163e525464c940916f648fc9ee8c171556208c6648cc71dee4ed4a028cf3284a309c61293051a2a387c4a492f329ee27d48188edd26f5501664c8d2719024d5c76388a3163e5494a028a7103b250946138c2b205e51f498a5031a8122dec6938ac70c32490482293a89aa7354c8188fb0a8fb2f4437e9401198251f2a02cd272a4a4f7460b940916f64a246c98d9d1f5a49026e1d0771b863c2a77bcbc720654eae5f29424a92b349c64093571d8e3a0ca9293dd0ede11dc76f940925f648eca4a93caaa874e9475f8f412a4a32046648ccb2a864eac7a393ff1df63b1c75a924725fe443464c8ef7274a3afc7a093ab1e8e3bec75a93ff1d8e4bfc6938c8126ae54949ee94052a4a4f749d58f471df63ad46938c81274a3afc7a093ff1d8e4d5c97f8ef3182e32645e69247221a550c9da94db02824dec98a93e702ba08bc5c5942f17b62f646b5914721a6487ca07542fa2ea243485e86791dfe50e277bcf0913d2073c4339315276a4dec56d815d21de073472a878b21c53ef68e49142a93f320476392471a4e364c6ce94b722e94eaea9295432756219c9bd81cf13d24f7460f8c49163e4e9475f8f41293e3b1ca358eb51f7a2f7486a928f251a556409c94ac9f7b3b1c58f952528122dec6938cc919963a0c91f93b5282e326498a8adb02ba43bc0e68e552885527ea9295432756219c9bd89e927ba208c6938c81248e) (ReplayFast.packedGroup 6 0x52fc91d4f31a7fe3b1c97f541790463d1aa86c6fd2a194f4ea04910d27a651a297ece9f1a7d552e4119525280e502469394c728d24ed45e393a724763a0aa50cc2518560aa2a2bcd851b06452aa63d40917ae531ca8d5543aa4a550ca0393a51d7e3324665945729423b1c97f8c992a961d0464592fd163e3d1ca0b8e6721ca33e467987f3172e45c47848e5f0e8654bc98a5417a5fa0e3c9138b1f1e8e16d4a929543280e552c64594a11d8e4bfc3a08c9928ae4e9475f8f4127ba305c6648ccb1cce439467c8cf30fe638e47848e5f1fe238a440990f126294bf6a929543280e552c64594a11d8e4bfc3a092fd282e2f7464c8d1f202a444412d86971902491c9ee8c17209e3ae4693948b251e45d46c98d971e623a4aaa5d52529423b1c97f8c991902491c8869457274a3afcaa194071992332c9da954b0f762b8498a86c32a823204a508ec7248e44349da92fd25fe3264a2b9417274a3afc7a095252a86501c9ee8c171a4e332c6638b1f27c2522c9468d231c4203941bc917502724bc47a293a91dba037aaa0cf471e1233cc37e90f114c23b4487e4edd9e6e4112aa5d417190252847639247221a4ed45e292fd28ae2f74a9293dd182e552c76e87ab103603948e493f7a7ee3dd297ed4a11d8e4bfc64c8c81248e4434a2b9417274a3afc7a095252a86501c9ee876f08ee332466592fd07aa187c29593bf2a824bc441193b52a9650545708267262a397ca6e54a1a8ae505c5ee93a51d7e3d04a9293dd182e4ffca508b1f251e4a346c48d8702724f3ca565457a82e2f74a9293dd2a86305c8278eb91a4e3204a2b8c99284a3a9468f8ec7202a491c888825b0d2e50eca6c943b2a4a515c64c8ea5274a3afc7a09543280e4f7460b8cc91996331ca4f929f293e50eca0b952528ae32649d28ebf1e82550ca038cc91996331c5e2948d0b6a3d1c8ab941728ae54945ee94251932347c80a911104b61a5ca1d948d0b6a2f146408ec7248e4e9475f8f412a86501c9ee8c171a4e413c6658cc719e6435494781770ade32ec7a294c510fe399470f8ed1103e52147e490fd21ea45d47a58e291c46193c1be81391a3a417c3ad8fb6a2af3c2405d931502ba1b0c87788631cca3d14710860d0a2a4ea471c8d731b5e311c8329156a53f4ed43a08c8b29c6399c72c90e5182a1fcc5cb8e5f236e39942a98f4521de3884306931527524fac78488e526f64a7c989953d251e16d46cf8fb6a9b33ad477d8f471f0e208c58f94d929164a3c9468ed322ea364c6cb8e0b02723a4c71e893102860b1c86782db1e6a3f549da94832a954a7e2af9430a91b2f14a9293dd182e208c58f928d14e2434aa4fd43b28ae3264a0b8bdd2a4a550ca0393dd182e4e9475f8cc91996331ca4f87411916538c7338e5921ca30543f98b971cbe46dc7328c5b0aa63d148778e210c1a4c549d493eb1e12204c7ee8729158a46b47ba549fa8765494a2b8c991d4a505c5ee93dd182e368c9da954b178a1eac40d8b572a1e47249479495251946b66d79188a7d73d1c9f58e40a92b361409c8149204231947ba543baa4a515c64c8ea5282e2f749d28ebf1e82550ca0393dd28764ed4a4a8bc5235a50eca4a94172a4a515c64c8ea5276a2f145ee8d1f2a864f747a3949f1f0e3d1ca0b8bdd2a4a550ca0393dd1996331ca1e8f450eb221fc732881f21ea154c9c28e3d19f2523477c549fa9063ad28d6cefb1d6a46b4a0b8bc517ba549464c8d1f202a444412d8697190250947639247274a3afc7a09543280e4f748278eb91a4e332c6638cf3293e16d486a929f0ade32ec7a294c510fe387c7688fc9290a3d2c8ba81db1ed54a7e2da8c1720fa4b249448f4b1d26382c67d85531f920bec71c8267237200a40a18fb6a35b3c2478a83cb026208ec4b3943d26f64bc42af94c49ed70df47db5485978a54949ee8c17290932eea928e210c1a461ca3fcd73275143566cf944d1f6e3a8c11f83751f61527ea929543280e33cc5e28bdd1932347c80a911104b61a5ca1293dd182e413c75c8ccb198e2c7ca1e8f4505ca1d6443f8e65237a3b4440f8fc921fa43d49c288cd13a21bf46528ef9262a372c6e2835120ee4dec749949f259150ee6409525282e2f74a2b94251d8e491c64c93a51d7e3d04aa1940727ba349c3a08c8b28764354aa19525280e50eca2b93dd1f0e51fc7a382872a4a550ca038c8b0e823204a0b8bdd284a3b1c9238c9927ba4e9475f8d271c6a399c8728e41196e32ec65f87f3047600a47b58ed30aa601cc8d69430a8ff51fc75a50d59df63c2475a8f15026208ec4b38e35050e4bc40e490e50aa601cca1887f3235b46d470f837d1c02403c8ba5495aa4a515c64c8ea5282e2f749d28ebf1e824f7460b8da32a964ed441187ab10362d5c5e285b51e8e3c548e48f09292a505c5ee95251932347c80a911104b61a5c9d28ebf1e82550ca0393dd209e332c6638d87289a461c3fe8e211cca3d12a4ad07d25123dd40a48c5f18c240846c59186a8af505c5eb8bdd274a3afc7a0952527ba305c6d1940925fe48ec763910d28d64ffc75a8b1f28ae4ed45e294952a4a550ca0393dd282e4e9475f8f4125fe3b1c9ff940917ae48ec88694571996331c5ee93b5178a50f47a28e65103e21fc7688759235a4ef486a94c521ea3c242948cf31f924dd494f5495a51e4a349f08d850272))) (q (q (ReplayFast.packedGroup 6 0x3e6c7f691751b2635aca1b9094a82f5494a0b8eb528d63b1c97f5417a74a3afc7a094171e6254949e993b52a964e9475f8e172896385ca9293d3276a552c9d28ebf039e505478493bd1d8d50564118d271c8a3204a0a8f06a8974bfc76393bd1e120f2c9bd95250ede11dc76f92fb2a860a1ca048d271996331ca25947b2896349ca0488231d0652fc91d5417a7fe3b1c97f544ba5fe54943b784771dbe4bec693940918322f14741944b2475385e7988e172a953cc6a9293d3276a349c7228c81280e2f1c7988eb51df651ac7638f07282e52faaa5d3a51d7e3d04aa195251a4e32046658cc72a96326475293b529da43540e3929f10462d5c7a393ff1df63b1c75a9357178a32ec7a294db05c94a7eaa5952519323a949da954d1d8e4eaca368c19253d4356a76954b274a3afc7a090d529da5494aa58c992a86349c64088232a0a3ad4a358ec726ae4feca3a8d172752071c679927f1bba1fa47cb949f22e143567a38efb21aa3ad2a76d5252a96326475293b529ba4e9475f8f412a86349c6409407038e2f1c77b8f4727fe3bec76393572a9a206c5ab80712aae48549d48eb519024ffc76392470b6a550c6668cc729da523471089c5230e38e46c78c4f1d215236765854129b73d9493f4ef7aa4a326475293b5280e30644118ef6aa97552c9d28ebf1e82536c9ff8ec725fd552e9d28ebf1e82552c9ff8ec725fd5376aa195251a4e32046658cc729ba326475293b5291a521473f81c724fe002c3f491f91d36422c7288f451c4250f475a8efb28d63d1c763924726ae2f1489f8d731ad64ea48ba8725208a45c47208ed31f9649daa46d52529ba326475293b5274a3afc7a095431a4e32046658cc7291a3d1c9ff8efb1d8e3ad49ab8bc525fa4354a8d81c716ae49fc65d800b23f23d1297ed4dd193254949d28ebf291a4b3c68f90152222096c34b8ea5276a349c6408f4127fe3b1c9ab8bc51846491c7a38efb1d6a16d4aa1904f1d723334663940725fa30640e387ab16ae01c493f9193242a1fa45c88e511abe555c9d494ed1d9638844e291871c72362c6bb8d7f1b0e35ac62790c522ea40846e590bb203a094c0a48e0122ad50f664c9525274a3afc28a91711f9654bc98a80bb1e123d1c71f94931d8e54946938c8120f64d5c5e2943caa5f332466586c32a5d39fea428c992a8654946938c81178e08bc0e782c302824dec98a8e7f19324e9475f8f412a863324665815d2a62057464c9525274a3afc74f8ec7277a3c24a41953caa633d1c7848cf32906412493f8dcb194e255c8778f831cbe4ad273fceb51df651ac68b8f471d8e33cc923935728ea4fa49d491751e2639fc00587e91d3654c48b852b58a2a4ad27b5cbdd2849520e679800b0fd23d9474d857121fa43d444a851522e154f6aa181c724fd3a7ea928d27190241ec9ab943d28ea3a7c9d454859932550ca928cc91996501c0e381cf028249fc98a800b0d86422c87890ef0dfa057468b8eb4a1ab549464c8ea5276a349c64093ff1d8e4d5c5e292470b6a333466390d516ae01c465d9557242a4ea4a768ecb1ca2207c85b50d5a7fe3b1caa65157a13e3a4aa76ce1f101609aca768fb6a91b5494a6e8c991d4a4ed44118c192a9a3b1c9d5946d253f40cc5e1827b0c923542a4fc7251bf24af2a82d52519323a949da8bc710464e9475f95052a4a0404aa18cf3293e33ccaa18c992a4a071c6ee927f1f2e002c1fe8f65270a3a6c8828fb11c3e54cc71394fb2751527ea1d937aaa0b54149de8f09184240caa82d52519323a949da8bc7050e208caa193a51d7e349c6408ccd198e3b1c83d924726ae4feca1e94751e12071c9d4927f0fd239447658e1f101609aca8254d999463dfaa1dc1c70c4a49fc9e7cf951f6151b65f39424aa8354cc9c2551990464ed460c9518a5fb5494a6e8c991d4a4ed4a038c19178e40caa6ed3a51d7e3d04a6e92fd2a8254949e993b52a861dbc23b8edf28124e9475f8d271996331c1438e1725f64bfc763946b277a3ad4784822d039e0f2c9bd944b24763a0c5e2947aa9bb4ffc76392fea8f750f47a294c505ca387c4868f6527aa41246b58d932129512e0ab8ec72a4a1dbc23b8edf289651ec68f90152222096c34b8f56a8972f5ca048b7b1a4e387c486944b248150569e993b5178e52fa70bd52527a64ed4aa1876f08ee3b7ca048d271c8a320470b88232a4a4f4c9da92ff1d8e51ac75a941517c654949e993b5028253746678cd120ae43d48888679211651b2a6ecec72a4a2f8c68f90152222096c34b8f56a82b54d460c8157179e434a70bd23b1e0e3b1ca358eb525f63a0c5e2943d1c2e08bc16193e926f645d46ef8edd921a3d6270bccf32a86332c6638e171e8954d6a9a9542a5fb55049d28ebf1e82536c9ff8ec725fd4f863e38e40a9733774a5c54dba74a3afc7a094db2a4a4f4c9da94091a4e208c97f8ec7277a3c2461095191d064f0c91d54dba5fe3b1c9ff882327a64ed4aa194091a4e531c741923b274e2f3c5e39534aa8354949e993b51a4e39146409407178e3cc475a8efb28d63d1c7638823297e3c1a798d3a51d7e3d0479888232a4a501c3b784772812349c7228c812a822f5ca3a923b1e0e4434a6d937b27c2333c668905725fa44429f0cec717ba549468f90152222096c34b8f56aa8351a49da9525280e2f1ca048d271d06) (ReplayFast.packedGroup 6 0x54146798e351f06255c2a9927f2852520c0058f650c1a32ec99f8e9b0ae24ea41df8fb1217a2a847138e1f049a410aa82d5411e8e550c9d28ebf1e1216d4693947f19023b1c9ab8bcd248e3264a6e8f412a4a071c3a0927f00163f7c74d90e519823ec487e82fb1f063164a8291751ad608fc7db8da1095642544369557230e4ea471094c0aa0b550ca6e8ddf1f5955066938c811d8e491ca6d91752a6b349ca3f8c811d8e4d5c9f48e2127ea3264a929475275253743a094c1a8fe53746668cc729823bec68b8e411bf254d2a60ceb52982002c3f483fd1eca3f7c728857121ca3b2c87a8cc10aa65502a6dd47f2a8653743a08f9b00163f7c49d90e29e63377c7cd8f931f1150ee563954ca53f38048da5519a8fe550c0e38d2719023b1c9ab8d6b17b22f6c64c952520f6347c80a911104b61a5c5e68e131c56413c75c8cdd199a331c66c828728ea44fc9d48e211bba398c00587e917223cd49028e5120e63b2c70f900f27c6380474982c7272e433c0bf904aa80b24ec939545b9cc6516c804553599e253047b292b0a8ff53749d28ebf1e825494a3f92ff1d8e4ffc9de89a32a6a3c24a02951926f554d6a929407191654d2a8cd525280e322caa18ddd0f1634947ef9518a80b550c59394051bba54660058fb52a85501660d9525280e322c6658cc71fbe47e484590e51412506405c8c15267e3a964728ea8a8ff53749d28ebf2a865494a3f92ff1d8e51ac9de8ea51d6a1b2425f8f0929324deaa56c3a9121a3ecc2768e550172438aa3fd3a51d7e3d04a3f93ff1d8e4bfaaa6d0431a8e179c496827aa05b2b648d15427a0ee4a9286ad4cd20a151fe9d28ebf1e8254943b784771dbe51fc97d92ff1d8e4ef486a8f09295352a462489a318362d3c7ee50d5a9ba31fc63d8cc721aa322c679942700161fa48fc902d22d1509eaa18ddd20913bdea4c937aa1ab349ca04947f29ba4354a9294dd2a863bdca9294dd28fe1dbc23b8edf25f64bfca13800b2116500499f87e92a9a52b277bd49926f5435691d8e8316064fa49ea95431bbe3eb2a13d3d32a8552b6a928ec71556228c9d28ebf1e820cac848875f295a1a44a13554d9ca21dbc23b8ccd198e387c30c954d199e415c76590d4aa9b31fc63d9168a1ab34fc88853cd9baa4f32a60d4c12a854f8e8078d9907f64f8c84a547faa4a4bfc763946b1d4a3ad2a0cccc9199638a4409933f017243c2752d54318fe31ec9e987e91eca15c47049168a92737d484d53d39bba4122a13c0cf107205c46a154c792763f5430b90e0a9bb5494a349543274a3afc6938c8129ba531c9da87bb15c24cfca1381c70d864f4c7848e3f29263b1c92393571d4a3d1aa13d4dd298e5494a3493b51c4a1dbc23b8edf25f64bfca138ec704b61a5c7ab4ea5978a3264a9287bb274a3afc532940715c24cfcaa181c70d864f4c7848e3f1a3e4054752800b07fa47e484594192a5e38849c2947f227d3a961438bc52a86071c6938f9b1fda45d46c98d6b212a034c89f53d3aa86332466586fd21e207347b2927ea8d33204886946927a6491c5ee94251d8d531ea6e93a51d7e3d04a928d271902332466594c719323a949da90d52a9a208c3d5881b16ae01c48ec85b51e8e4b3c9ff9199239e485405b8d1f1d8e4054923935717b63e0477b8d2719024e9475f8f4127fe3b1c9ab8bc5193254949678d1f202a501ca02800b23f23a6ca0c8fcb1c423e0ca3f9186a80b550c0e3927e9def3c24a1e8ef7001647e48459405267e1b0c87794191c46534a77bd543038e349c7cd8fed22ea364c6f08d6b1dee4252aa6d525298e326475293b51832553481995251d8e4eaca368bc304f619246a85405a336306440994051fe222f47ba4ef781523edaa3fc72528fd51ee0549094a82b3e6c82491751b2635ac5639094a1ab5494a638c991d4a4ed4a6e93a51d7e3d04aa18d2719022f1c86a88230f562d5c8ec85b5259e4ffc05b8ec7248e4d5c5819557230e4ea46c78d771ad645d4a0a947b0a823d947cd50d5a74a3afc7a090d52a4a531c64c8ea5276a2f1c9d28ebf1dee54649de93ab28da4a7ca92954319e650ec67995432a4a326475293b5178e35440e38ddd1fda002c3f483fd1d3639447cb93851e62179c89a93351aee4e8c9d44f3184f643f44ff8f30a87750ec9bd529f9e1230848195519aa4a531c64c8ea51a4e3204763951926ad43569ff8ec72a9953b68c48f74a8f741149d18fb71c722da4a7b54159c4a4e9475f8f412a8633346638f9b0fd239448b290451f6e505470f8ecb218a341493754159e663ebc5b48f74a89735c42f38e179ad24512798c6fd267d3bde77b94c7a74a3afc7a094091a4e4f4c9da8c1925fe531c7638bc527fe3a0c41193c3247550f62de842f1ee94f3e6ee8625279e412299fc76f08ee4cfa73fc6251f61531e9e993b52812349c97f8ec727fe208ca6393a7269550de2de84711fb9505e3968a73212d552e3af8c4f05515376aa195251a4e3204a6e954b282e326475293b5286e5494a0b8c991d4a4ed4aa595431cfe071c93f9525280e332c663800b0fd247e474d908b287a3d12a1bceb51df651ac7a38ec7050e491c9ab8bc51cfe071ca1b9525280e349c640946b1d8e4d5c77d8f471932332c663800b07fa47e474d8f451c4244fc6c78d7327521c949c28e411f96454c6238d16a86f)) (q (ReplayFast.packedGroup 6 0x345c361948497673eec411881b0b6a3d1c8e591cf1df64c747a08bb31b16302a5d9cf0924be4b547db5459a60e4dc47cd800b1e6a3a2469b8db3195e359aaadd4c12a263ae2a8dcbc51086434c8198dfd14fe1eeca8d4d6796624b7290fcdb904d642a2a07c3ff2309394e6798fb0a90b1bf43554f81a8723de41a88a371f761eac0389199233648647c08d47290a387c85e543982ba1b0c85e8f7f8482448a9b2d3650f562d5c8cc919b230a3e041ff948520ba09ac85e536598324d946799375253e3de29b2ce1318323c2482583cb06fa3bb485e88ff02ba3de294fc8ff253d3b6686990331bfa29fc1e5951b8d563de437e8f08a87b418498c8bc5183249742da8f471df64c747a0895d20661eac5ab91d9287a461c05b8f0918c2280492f8f75282e3edaa3ccf3b17b230649838fe71ff64d9c252947918324d9c7fd8f3b1d023ae48058e892a364d0c7229245260e418498c8de3094a2f145ec8c19201649747a38f411e2a3c2476c82db2a8e3564a98838f203a3ff49b2551b9a6e2eb2a3cd3711e76381c60c930720c2378c59894791a56101c7518f351f1615c44a995471ab254c458f8e9f121a546c7bf54799d023ae48058e891a6e49147229343175953ae32490d2aa8f0f147b84ed98b6a3cd474d925f1f923edca9ec1db1e9549765e28bd91832208c92e9365a6ca434a74fd3191e8e3bec98e93bf1e8154c66cb92c8a03b35c45e28c19071e15bc7fe8d692306461c81983ff18c2257494b525d9ae235e45e28c231832208c89f913521a640cc63083ff0fde23c44ae83cb252e452c92e84189ee332cc6578f70a2af455c6ba901ca2af44d41ff901da0ba183413590b69b1732bc6588e2910261aac3618f78aa37329485e52fd9cc243f293bcd771b7244d41ff905ca90b347c711815d0c9e3de482f88ff06a20a4c771548d9c6a3ceca418e811d72443ca4f8f3b1d023ae48058e891a6e52347f38741191632bca7e548da48a39149a18baca93f45cc8ba92ed24894fee7a383111ece36ac769531b9df63e1c769931b03b638f2a81c7411916439472a85712862540c85b54c19a62443c9228e8325d953f66f194fc997720049455535a2d61fa29a1d3431d0d38d679d8d64a9073a2469b948317b240945d654839e76402c8028e83221e544c75c5005a6864012983ce8526053f9e3b784771dbe3f84919901520ae347c9818eb91e763a02a89cf3b1d014bae9758b7b17ba490294fc3511dd9502659894ee9a97352ca3f94091a4e4a7ca3f940916f62f5c3079512a53f48ec8868e8329671c9c9da54fb919e53ea6a5d47f2812349c7228c811a9651a49da94b31a9651a494f93b4a96752cca3f88c31d6a502c80a911104b61a5c7ab8ec725fd52ce91d8f071d8e51ac75a88431d054cd60079334a53f51fca048d2718fe31ec94f947f2812349c63f8c7b0a324f749ea8f130fd23d942b88e0922d14a7e91d91751d0612949ee8f130fd23d942b88e0922d1352e6a5929ea8272cc43b190ae9a9751fca048d271c8a32046a58f611d8650246938c7f18f64f54a09911c9a97352ca3f8bd70a325124a594d4ba4763c1c76392ad094a3a0a94fd40916f64ed4886923b17ae48faa0ac8a3146e44e41668d42aa83268c58f93731fba0d7c0ec94572515516e47f8eeca7c718945988f1eaa0b1bf47ae55198b763bb2a71caa10c32410aa6dcc4d256d550e1358eca9def2a8462784e5095154961bc913ea9bb15c487a547fa8fe53743a095251dee4decaa1878b21c5392e3a08ddd0f16398c72590e2aa8751fcaa182231cb637747314ef7aa8651fca928ef729b64e9475f8f4127fe37744d18b2729c6219c62494dd1cc6002c8458c1b28323aa277bd4db1a4e3bdc6408ec7248e45d4a7195191e8e3bec59385b528fe53743a09543038e219ca82947f2a86088c72d8ddd1cc554168728cc124fe536c60d8d2728fe32049ab8ef7248e45d46b594e3179a312464c94dd274a3afc7a09525199a331c00587e91eca422c72894191d522b14aab91872752388458186f11d963ad4a998e389def51fcaa194dd0e823e6c0058fdf1276438aa6dd52528fe538ca6d8f6b274a3afc9de8f0929ba550ca048b7b1a4e3bdca3f94dd0e82550c7cd800b1fbe24ec8714ef7a4823bdca8294e3097e4e9475f8f4129b64ffc08082872a4a51fca3693ab2a862b1ca1d93e31c4e3774a2d54e3a8fe550ca6e9525280e071c3a08c8b21ca088c72d8fe4a9b73b1ca8294dd2a8654949d28ebf29b63d1c78494e31a4e51fc640935716062f34923954122ea35ac8c3886d0a6253743a09543038e12fc56394152122403c1fe8e23253d538ea4c937aaa8351fca6e87412a863e6c0058fdf1276438aa6dd5051a4e320476393571606491c9f494db22e95416a3f94dd274a3afca9295052a8251ac9de8eb51e12538ca92947f29ba352ca3f954329ba4e9475f8f4127fe54949e9800b2116500499f88a309fe32647f3824d260e4c04a124d4b9a965092aa0d5052a8653749d28ebf2a4a55049bd948328fe3264a928d2719023b1c9ab950528ea4ea4aa0937b248e550ca6e8e352a6a45d2a41cf4729323c2271ac3a91e615416a3f954329ba5494a0381c70e82322c87282231cb649faaa0cd2728fe320476393571932550ca6e93a51d7e3d04a928bcd2a823d1c77d8f091d6a) (ReplayFast.packedGroup 6 0x2f8c6bc8bab174e42548758ea72a16522ca988e1f1c0248dc9488e0b1d2628cc6eb9077258a3e2c8a6820b1b2a12f4979957f86a64142abecedf21464beaabdc8cf1ff1428e6458741038e428c872557998363aa283ad3cd20ea41da971cc7d25c555de6d08ea6aaeb37fc7ff86a11f723774aaf800b2091557e6578f351cd6557a941d00f212a38046cc8e931d2a41da753d095156243aa65dc44119764b227a4cf491d4d4afe21a9134981b1dbc23b8edf281e347c64d8c9d175a4d0cab78ee50d2d4e6e7728696a6874d0c5d88e86a81f4b347638f571dca1a5aab7ce452ade2f745eb8f571a3e3b1c64c8f06a47333dc04688029e9316d462a8c531e9233ec91c551799163d44a8b90e4aadf3d5c86dcec725a13e0669c8c97192a4d0c5d64e9f90524a4280ec6d110da3ff46c55197982e1eac40d919723924b24948524d982e53a64118b1f29d1520e60b8a750da247247fe94e8a85b50b47d15573a60e347c7428d3caad3387c563931d1f463d942b890b6a3af2e447f653c19c3e2b1c094937120ba0c7c3c593c0aabb30645e181570c1e434aa5ecc19178652f2a46d48d2aba475c6578f3b1aca54fc5ee8d6b17b62f6461190571d123f9cab48ffb1b3a2b0c60b95732aba55a47fd8c17291a2b0c8eb8caf1e763594a9f905717ba347c6b58fe71792520c7fd8ac3182e36745d3924d179235e45ee906118464d9c869903314e223fc478950b163e0e3c80e8e9f2456304c7128f80a907520c3a0956d25be387c86d9531071e15bc6b491871c1e38844ce905d2ade503c9b850db97ba356486d8dd72aa64dc2ab9d1072ae6305c5618649178a3f6c40d940316ad55cea418741191655cc60b83fb08824e6aab9cd591bae554cab98a7510da55b48e48c0d20fa4a3c62b92bf18ba4632ab9c3c51b3a32b46578cb125be43ac70f8ab11c02417c9b682db09a646f48fe9201109e1aacab98cdf1a1a262c6849283216555ce8b895719bd233e4904540f958e503aab7cc8b0f16554c8448dc91b962e5c72890c2aadb55b443650db974e2b0c6ce8d6b17ae4b7c8758ab1119e2b1c94890db1051554e645878b2aa64222ab6cac3280629d2ab5cac317922e9c60b8bd715624a44a018a32aad35234aae91d71e7654fc7f381c72ad21d0464590a321c955a66ee8f3b2a7e071c6578e032ace39acaaf800b1fd9559e0e38e6917223fb2ab2cd9907f643aaab1c823050e44d4ab0d033086a4252aafccaf1e6a47ec619cdb525b939ae6ee8e6aa147088c72d927ea3af3cec7408eb9248a39145ed8e89268634dc5d64ed982924082a07cd6b182e2b0c6ce8bc91af2308c220953127360e3c2b789171ad2460c8c3940f1db2485494b835f04a642546318a7913b6475c42285812145475e391918ca1b72f246bc8bd91846460c8c3929718c64afc8c64d918852417a926c81b249a4724a9851cb9af2267490d918322f2472c94b8c6318c231946c890210e4622fc1af90db13b629e48eb50dba53a436c61990a4a49b35ac5eb87ab00e2465c90a924caabb3cec5d952799b320fec93c5133a0e644ca735ce6b25b94db66598caf26d9508e79a92f9a4ea39ae1b792709a2339f493854979bba4d72885cddd0f163f12970ccb3195e0af46ea93cd172247ac8398ead9dd641dc06592a8a213545c85a524da12a43ac5589290a4973c24924c131251539b686189ad219135166cc85e321d53cf60ab89e31e794e6e6ce939b25115236a468d451e7654fa6a2cf3b176554fe5eb949f1d024bb475c923d1c8949766458d24a4b3322c6928fdf1bbe002c7f653219c7200a47db4d0fa04a2eac5d78d0e9e5b33dc38b8f2ca8f33ceca3c92ed264245d2a3cd47922e5485e61a8c6506f21eec94e921724b14d4e2528b1f10462f145ed8c1924ba4d4a6c5cbc51832434c81988f112ba3b666b88d791846460c8c3940f204252166329296a93f2f5c79d949ea6cb25749e151579aea503a7c9cf931e1550f68868f3b26414ae66be92b89f0300643404e7f99e639fa98fd31f29812ece74294c09a5745ac32d54599c8a51e698f9244a93f3a14719555b87fe44d2a46ce351e765234aad8e811d72443ca4f8f3b28f2516470394791f363d942b88b9120e6002c8fe8f351cb6071c6ef8f3b178a2f6482b93071a3e41848058e891a6e3f9c6de8db3195e34acaa392711ab2389c5d98ddf1f36002c79a8caf24e2389c7b285711d36396c5c881c7198a2f145ec90571a3e3a247c08ddf1f36002c79a8caf24e2418498c8cdf19b63d942b892051d362e443f48bc520ae347c6b8943d22ae3d1c9b2543d9ae2377c65792711966337c66d8dbd1c2633145e2906120ae3a24a1e8843263a3bec7a39277226a374c1ff905d1bea37e4825917119e63e5a7c0d1071f02418498c8cb31b7a52145e2882324ba3eec421835107964c747bc94771a2d52162da8f471df64c747a08843287a35dc6b98dd320ba37d46fc8fb716d238e25d9cbb320c24c646598cdf195e32c466d8f9b1eca15c4005920523fa3a6c5c887e9038e377c6628bc51832347c6b894851c26377c6629277226a374c1ff905d1bea37e4825917119e63e5aa42c5b51e8e3bec7a094851ae22f144218ed916ae46148c383ff01ca417471c8db91bf2374aa42d36526392ece8838f8126322ecc6578cb112ba0d441e5931d1ef2)))) (q (q (ReplayFast.packedGroup 6 0x440c8e852f7a5c6378c7ea893b25ed440ea3b83750cb646ec6879102a3a34c3c4d18e3f26323d047ff8cdf195e32c466d8e031e122c9c84691d102624bcc1be92fb02ba1b0c85e8679103e28948fe8d0f1fa634028e8cc5518a62f8c5ee8fb9166a41242ab800b23a23cd490280ab24e238bc825556b9ffe32bc5d4910b2ad63ee2abdc6491832444480a9019261e208c71f9319195e32c476f8fbb21a60f0c994910b1e024a7c1e595671eb94a0e32d8fb09dc728dc77155679e1251dc1ba865b1d3646ec33c95670a2a440aab3d0f502ba4bea881d2fb22e255de3618fd29d3f1454a93510b96624be44868ea31e6a15c44a992fb2056329485e556b8b264c72a4bccf3297752ec9ba4ba99ace39a45c88f9b25f5510e5938c0b181225cc8248ff9172234fc6dc8df51ba532fe7ca9280a26744cc64e8c9b291a444480a876f08ee3b7c77286972ade4d0c5d6535d854a0cbc9b750758a3212949b755699186210c8c555178dfa41a28f9c00b211643ba94fcc19253d44cea469111202a1dbc23b8edf281e347aabed48d1fce55f4a469111181a4052a0ed41d0cad55d67498e951d5b469c7c58eac9a7b322c6578fc4aafb444480a901926323d047ff869725da55ccabe8c9919fa33fc69e8f831d723d5c58f8ec711be4f54aba8fff0d2e55f47ab8d3d22224054ab992ed20324c64a058f4119323b1c46f93d519fa33fc7c18b1f050e3ae46688ccf196632bc89991f319324bb47ff86971eae3b1c46f93d519fa405480c940b19fe34f475c8bed19a2333ca8b93712ad24d6c98e8d2b209155a69768fff0d2e3d5c76388df27aa4c647a08f83050e32cc65792e12ad23a4c83a900f0bc64d7283ad00f212a38046cc8e931d2a41d28f9cfb91b3a305c837923b1d0635ac56192df21d64b24a85948b1c3e38047498e0b279241dc98e8f8b08fe43da899d34525da4f5458f8c79175a3ffc63e93b32266557c0059048a2673ee46ce906f0d4248ec899924caaeb375c6ee8e931f72110460b95749a573d942b88e08a6b70474050934aa6bb48ec6b58e82a2672f1474154d1983230546798f090f7653446a85575a0de542c851d23b15863a0aabed57d2222405480c931928163d047ff86972ae61dbc23b8d1f26064c3c9c78e311d720a1c3bb8b1f21463ffc80a938f1c6240649878b1f104632b46578cb11dbe37fc60c86492aea35448698bcf226637fc6568cb1198a3774aaf935d001645ac67c91290b563e8a899cfb92a16522ca988e0b2726375c9ae913322d637a497d91711efa101c3aa935aa1474b8c8518fb91b3a305c6958dd71bca3a4c97983fb16fa110493c928b1a4235fc47190cc9a57322c8889015271e337c6578cdb08ee3b7c97d87412aa634ac0d2932921ca1fcc5cb801304463f7c8d38e6923e63b449388d0f22e201cc2a993f11efa447c82592851296540a695cedf2222405480c930f195e1d04aa98f01182e36746458aab163e0a1c71f8c5518a64c647a08cad19624b24a85948b2726382c69587411916540c8728e1f0fe6403c7c58e0126d934ae98e8ac711a634ac982900f1e1232fc6f494671c02510c9e48af71751343e6568cb11bd233e48b54ba99da2448a695cc5518a6234c7848cf31a56510a851cedf21464bea9c6c8cf27193df66598caf19623b147c5936d1dd632847be51339c7e405480c931919f233cc8b88f090f7604c405d932925e63d74995814313162814899557daafa32647ff86971eae3b1c46f934525da4f546b68cfd2222405480c93191e8233fc7c18b1f050e34f475c8bed19aa334c6688ccf17522e9c63c8bad18fa55cc68792ed1d8e237c9ea8d6d163e208c7ff8dff18322f0caae91352476383c741872721a629c4a858f451f723994a4b4d0f9a1e55ac64592ed1ffe1a5c7ab8ec711be4f546b6901520324c64a058f411f060a1c657876f08ee377488592e126e23a4c6cc9569212a43347e68b8f247648dc7418bc9014244d498e8e0f07fe34fc7a282ad1e9d55ae7dc8d9d182e41bc91d8e8315864b2484a90eb1d4e55ac74f5517991632bc88555699c3e2b1cab4931d0a46545aabed111202a55cc3b78d1f1ffe1a5c888901520324c3c58f93031d7238fc97692eb26323d046598cad195e32c423b957d25da4bac6b69111202a40649878b1f050e208c9818eb91ffe1a5c71f93191e8232cc65784771dbe37fc60c8bc3226a383c703957521a655dc60c9111202a3ffc34b8cb3195e11dc76f903321a629c447f950b1eba3ee46ee91031cd6559c2038e1f1f164a0aab3cddd1ffe1a5c6598caf06de39ac2038ea3234e3e2c27690a70c8648dc7538d991d263a54ab392a920ed440e6ff9111202a406498c8f011b6a0f2c8f491031e1155de53888ff2a163d747dc8ddd2abe4b7416d800b1d4613b4abb8bc31ada3ffc34b95631b323a547d155779e0255dc70f9282aaef42ac793864313ba48dcabb92f2aafb4b8c645957d1f72367460b9291034a55ec6e38dd71bca3a4c9798441251604c47848cf3198645ac111865b1a4a22847d8557ba22240549948d9d191635b480c930f06220a1c9818eb91ffe1a5c65784771dbe3f143c58f012af634fcac08e1f055a433491b8e01171e3a4c97d8741258a4db2ac0d50325f5492e220924aa58b43947ef82daa523305c6ce8da31ada2c7c14393031d72) (q (ReplayFast.packedGroup 6 0x3ae2a5dcbcb29824d546b894ba9cf7306482b8d1f1796418498c92ed195e3d1c7408eb929824d5473d8e811d7253046b890611ed22f2c6578b57230e46147108b030bce4c749b193709cf7516c73d95891ef2073c9b88de31e12189497c86fd2911496e60e8bcb1ae21294a5d4f599832377c5e58fe3292e4c7492d8f589e7b145487a4e799cf243d26e7cdf922e1465e5e58caf16ae559c8c2905d0bce359c9b8543da38e38e471e8957112a32fa8e3ccc5196632b46fc8725238d2e9e8ba8e85221d56ae79d953f176552eea5d9134a843378ca104eb39d661aaa8e3d1c72561359e6ef8d6716623cd44a98f889c2f303483093191ffe1a5c63c8bad25da31f47f38e172222405468f8c9919fa33fc7a08f831eae208c76388df268a56ac9d94e179c2e35b47018fe717962e9c6069061263231e45d68c7d1962415c79d8d1f287a2fac71a93b318323a0475c94c11e861c9c2da8f471e82465c0e38ddd2abe002c7f651979ff636748cb8c1328b639ec8698e391ef2073c5388f091f7a38846e7543d981a31e45d68c7d287a303479d8fe717964bb47228f3d1c063774aaf800b20913cf67fd8f3d1d0a48f2ad5cf432b55385e7f38c0d20c24c647ff869718f22eb49768c7d1c2e444480a8d1f193233f467f8f411eae3e0c763882311be4d149d991331d06557491d4e17981a31e45d68c7d287a385c6068e032b51385e7fd86a11c2d56aeaae934aab533774aaf800b1f6950f6a1e93b29c2f303463c8bad18fa3f9c71a93b31832385a873cc8b0c1a44248734f498bce2f2c6b693b1230a3d241df84ab208532ee6cb8cba9827305c6d18bcb1af2313c3788fbd228a05246095599ab3245caa2ad3cd1baa5152991c4e526453af68158ebd2169569e67c8ddf0a2a3c4c3f48b91257a357c6e88f0aab4b010c9364f93838e3dbc6ef8f92ab4737dc92955a194ca164c81951979b3a01c490a8ea7232e43aaacfccf320953ef67de9288ab3b37fc4869082ab37366c6ac55999d0a49129f9cd6d2269385e70b94c12a263ae2606cc0d202a444469b8e89175a4fcc9a15597989e318425455958526350aac4cbcb2b11564e60b9530a1874f646cf928f20fa430aac8cb6d14f645baac7cec71e0d56367498eb89f57312460d8faaab17198c6fa90c0ab130b0c8194f03983205047815587a6862eb2ac2cbdd230e45042b7952d251d3bce8c38ef2ab07393474c551799aa3344a8b52c59bde494aac0d343175945468a8875f29ed50766b68bcb283934065a7907ea3a331243648fdca72733b495151039bba39ac73491d69c2f35c45e68e1720662d5c8c288c7230d385e6b88bcd045e2e2c70b4fd3921a42d2ab3cbcb001e35d48c2545b98320504a2d556b8a3252f2a21cc1913c6442e28c9288a7e73ceca2c541d8bce35a25d4ce692259534679d9458a977208c5e694ba9e87208c6b88bcd0e4e306489a94bba27e26248195497978e0b0c74552f79ed22c7c71e93731de9430e01493c6a74f14649d34ec1a1923b0486151339ada2f2c3939135118e44faabecddd1f6952363ed8efa9fcf3f9ca46957d226631e463e8fff175a1a5c97b8c991eae3b1c46f9345292e444497b8de3183232647ff8697202a3d5c76388df268a33f480c931928163d0467f8f83163e208c9ef8bed19aa334466792ed18fa32b465895730ede11dca5d8de31832405480c93191e823e0c41192ed195e2cc497c87fd1d4639942b88f43121a42d27a1d31d1e8630647c189a310461eeca4d924d29a240cc5e786569e873c246798f430cae3d745e788ff15c23bb2a5dd371297633f498c8f4119fe3e0c4d188231ffe0f2c593957b263a54645d4941f1f7152ee7848cf329764c745d48fb926a63a0c91d89e30a3252fc9448bcf1b3e50749ec8dcd06fa4fcaa4bd3b3191632bc6f19548a9772574926903327862f149a54ba99bc634ae6959048aa3330648468c0b1822546265fccbf21f949364618843269555ee7c189a30f76526c5a78c0aa5ef444480a940b195e380cab9876f1a3e4bdc6f1957b1ffe11dc9268e0d17863064888901520324c3c4d18311104638fc5f18bdd26323d046598cad195e380c76f8ba91e0252ec94f8f5d292e3c241e58eed0b76442c6629442a2174ca459a865522ae34fc306826b1f324beaa5dcc19202a406498c90d3206623fc7ae83cb1e1233cca5d524d9f722f0c6bc9111202a406498788231c7e4c647a08caf19623b7c92685932652442c780929f1eba55ac1e59566aad7368c60c89a3104638fc77690d11bfa16ec60a956b164e302c09892f306fa4bec0ae90bd0cf2207c8fe8fd31d3e45c2ab5cf090dfa51dc1ba865b1da228948dd86ab2ad6145497d8fd322e155ae87a8cab25f5493660c901520324c3c58f88231c7e4c64869924d206629c447f88f11b3e515c9468f5d25e6305400c8f0924be39f49ba557b9c62444480a8e3f20324c646578cb108ee3b7cabd8bcf2ad61cec8818c19202a40649878b1f1ffe32bc76f92f91752101c7dc8f8b2a624e4caa392faa2073c041a883cb1eba440c784556b88ee444480a9019184e30ac987957b179e30443248c191146208c6578cb11dbe3544ab58f011dc63d748e88477184e30ac80a9019261e228c3248ee31eba208c6a88c19134638fc98c8fff0b263ee4a4b8f09164e2d3c75451d1a652) (ReplayFast.packedGroup 6 0x56ac71a8f3b22224054a058d1f19fa33fc7a08e7b26323d0467f8cfd1d8e237c9768fff2a3652ec7dc4e7ba6e2546c7dc8ddd1cf64d6c695931c9cf7514c73d92e31d724bb43bb82871ffe1a5c9708e932aca35fc6b592791d06237491d4d6793463c2460d930cab4308fc6fa9380a97732bc7358e69172237743c58fa30a463f62a8dcd9d163e305c837923b1d062b0c9fa907d278d428e4e490a2a6b332b46578cb126b138d660692e31d023ae2a75caff06964562948c9c9289d511e6eb9446a6b3189467993591d31465e4339196a6131d040e390e50446396c7f2548999f201747c189570aa639e47f252e3a5da4b8c722553f9e7654faac4cead04cd54d66568cb1209233cca9a51a99b2e46a2971d23d17ae530270bcc0d1fce1dbc23b8e1725c65624a448fff0d2e3d5c763930925c62f1c5f69317261e208c98c8f41202e4c04888901525da32cc6578c1925223774aaf800b2091385e6068c79175a31f47f38e1729d6326468f901522223cec71a900b27663b7440e951b2976546c70b8c0d29d6326468f901522223cec8058edd103a31e45d68c7d1c6a4eccad094eb181a31e45d68c7d1932347c80a91111c6a4ecc60c94eb181a326468f901522223ceca8d8fe718f22eb463e8e352766359c606906110463da45f58c991a3e40548888f3b1dba1eac80591a116ae3f9c5e3955710864c744458d7326323d048c0881b239e46547a385b5195e381ca6c93710586465c55090811e124c8c7db8e3906fa40da6b3cc991a3e41746dc90612632208c7b48f4117d63b743d5900b2342206c8e78f470b6a3ff46ef8cc5196632b46578cb11ace3a446dc906126323da47a08f470b6a377c6628cb3195a32bc6588d6726e20b0c8cb8f0919e641248e3800b0fd23d947c18e391e6a48248b6857112ae313c378925f08ba36548aa8fb7197e2da48d8931c9d234dc416181c71f36465c00587e917223c2479a91fd1b6e45b46af927124be45ac6ca8df906663edc60a8e390d563a446508b69217609ac98e55a19bbe30347f38bc7195e3eec161937125f239a45c88f12a9773fec60e8bc71932347c97686492976434c9aa8e811d7152265e38bed262e4c3c41190172602444480192ed195e3b7c60c945b1eba522463b95a1263a05747c79017260244445e38bed262e4c3c411945b1eba400c60c95a1263a057427f93191c7e30ac6128c7904d644cc1358db91bc62f1ca2d8f5d02ba337c30690b50cf215c440f920121163b348b18e512176487c1d18ca116623c6c9508ecb0c2243ba899c6c320463c2437e90bd0cf2480c845943c9f1f34fc99a8e311f760b0c780890d166239d47c790bca87b49ac8345023978e408aa44d017260244445e38bed262e4c3c411945b1eba400c6578edf2912377c5e38bed262e4c3c27f93191e82405c98091111c7e31546298c2b184a32bc76f93351a7e36e46b38f010bce0b0c813859525b23c2460a943ca91338c47dd8a6505864c74a6c8f00ab1311dc76f92faa52331dc35090d32522192471854bb983a3b745e3900b17d6418498c88230f56206c5ab85b51e8e47248d08f41094a555ca988de320ba35646dc8d031f6e05aca5d925f1e1231240e79554a97724c479a89532175340e6cf907d251e00a47ba4f6f9bbe1afc7b88f8b07fa3dbaa6ccddf25f22cc47348f351722254ca6c8f6ea32f31245938b4f1d51546e70b8c0d29d6326468f901522223cec8058edd103a3f9c63c8bad18fa38d49d98bc717d64bb45d3951b181a385ca758c991a3e40548888f3b18f22eb463e8e352766465c9768ba720163b7440e8c190c923f6ca6095131d71546e7fd8c1d0d42546c80587ab10362d5ca0191a0aa3719248694dcf9b3a35acab690ea9dbb2f645d953519d7253028cbd2ed174e402c03892151d023ae4a608bd90e4e35ac40e95651ab2375435f927d2abe002aa75cf591d8e237c70b8c0d18f22eb49768fff18fa3f9cad5934510464ecc5e38e7b29d6465c79d911126a2405468f940b199e2f1c76e8fbaa6a33ee460e93510c92434a8cbd573202a4444a9f4edd9bbe418453282c3263a3b749b854eb981a385c7ac8ec711be31e45d68c7d268a4ecc97693d5183256ac4118fe7178e30347ff869725da3d5c76388df2ad648ec7418bd917b653aa73dd2ed1cf648ec7418bd917b6207273dcbdf17c22072816c71f20593d666068fff0d2e3d5aab5c60f297d53ae39394eb103956ae606906126323d049fe8d1f202a444479d953faa7e2eca70bcc0d20c24c647ff869718f22eb49768c7d1fce385cad59111202a55cc68f8c9919fa33fc7a08f831eae208c76388df268a4f549d9956b222240547ff86971a3e3d5c76388df0ede11dc830931928163d0467e8cff1f064cd469f8823199e32645e592ed195e3b7c7ac923b1d0635c49d08d671e0155ae7dc925b1d0655ac91d55ab981a4bb470b8f3b2b562e9c63c8bad18fa38d49d990571fce306473d8f191fcd39ee73d8d1f179632cc6568caf196233146ef8f9b00161fa48fe8db72412465c411933528b641747bc8db92aee373c8b651979f363d942b8800b23fa396c3f48ddf038e331460c8d1f1796418498c8cb3195a32bc6588f471ed23a0475c94c11ae2465ca2d951b1ef24c74361957702ba45c48918d031a0e42fc1ef916c9cf73fec73d94bb1d02))) (q (q (ReplayFast.packedGroup 6 0x2c7b28f3523fa4804901908b0ae249c4355926b1c4e38a4abc8f32a2773fec9bf95131d71315e62c8c0d20c250bc64c8d1f202a444479d8edd20163f9c9b89453103a228c0808b1f050e2fac70b8cb3195e315c3a08c79195e32c40e38e6300163d9479a91fd2402480c845857124e21aac9358e271c522ee47994c579ff6367460b907d2a62542c7058c571ab244ec6c88d6b27d241dc9e892df1c423e2c98e8e1f08fe42daabcc4bf158e24b46a34f33a63a3ccc7bc9331146e2bc49e08d43291b387c71190bca85f303464c8d1f202a444479d8edd20163f9c9b89453103a268c45181011c2e1d046578cb11df63a0475c94c1285e303464c8d1f202a444479d8e811d72530477d8edd20163f9c9b89453103a268c0808e170e82337c6578cb119b652345618ffb038e398c0058f3523fa481493886ab1c4e38a48cb925f1a2e31244339578a91b33ec6068c991a3e40548888f3b1d023ae4a608d6b291a3b748058fe728a6207458f8287196632bca3a956520ba35646fc83c51b2241dc7c583fd0416398c7fd8d9d182e4b7c753907d1c3e12ac82f8e3d2afe3edaa17d42f15863fec0e38e6300161fa479a91fd22e249c4abb86ab1c4e3de49988e2905f628dc5788d331ef6345c0789578a85f4fd472051218aa644828cbce2720961bf47bc93c109563b4a6c8cc991c0219146c8900ea897385c71a874122124dc460692ed1932347c80a91111e762e9c830931919be32bc6588cdb1ed23a047a08eb92982512c60692ed1c6a326468f901522223cec5d38e811d7253046b58fe7179a418498c8f691e823d1c2da953522124dc476e900b1c0e385c67d8f4b232e33ec6b58bcd26323d043a08cdf18f232bc65881c71cc6002c7b28f3523fa4804901908b240e15c493886ab24d6389c714942f01424c747998f79266249ec92f8fb71b4212ac9a8881d278228dc578895108e6466c8ed8d43219a388c700942ca85f32bc731800b1e6a49c47138741038e32c48fe86ab1eca15c4903908b240233ec6b593191e82337ca17931d1e663de493d925f1f6e368425590950da24894a0e93c11039465e7fd8d9d182e4dfcab6907d25be0e3c70f84ab244e3edc8cb90371e11512e7c1807328962b0c0508ffb263a398c2a9800b17220ff47b2942d1e6a47f490291eb1efa15c494292710d560bec825894b2179512e6068f3b25da3a0475c94c11fce16d471c86f11f0601cc5d38d6b179a3d1c76e900b2896461c40e856f10da55946ac8f7d080e0ff4abe8ffb1b3a548c820925f1e114d462f39185077e410a799ccdf02ba43bca1690bd018e4a82a17cd6b179a12fc5638b03285e3ccaa9ad10926e2303471a8c991a3e40548888f3b1dba4bb45d3900b1c2e418498c8fe72a6a3fec9a895a11bae37947a0952328a620745d9937f2a263ae25d9c287248612ac7aa93f5176556869a88e351932347c80a9111181a3f9c70b8f3b25da2e9c88495351ff64dc483095a125da2e9c64c8caf291a3da49c694bb1d020a1c7138eb924e253049bf87fd080e35ac9fa91711f164b7c62d8b59265612ac97855a1ab4251149bf95131d71511664c82871c2e5114acf83751f9244aaa22cc991a3e40548888c0d1fce385c79d95351ff64184a228c991a3e40548888c0d20c24c647f394a32982544c75c5445a63a567c2b8912b0aa643d485e860d1c3e511482e55a1a6323d049768ba71b3a16d47a38e391d023ae4a60937f179a35ac37891870ade21b482092df1e12387c25588cf19e63edcad0905caa472e9c2da8e3926423edc7408c4f1b4e3ae4a60937f179a35ac3789522a783093451b8d46ab3f39543a08ca7991643929a8ce35181a385c6458d0f172e1d048725243a01e4b7c1fd8d6b24864d42a5dcedd25da2e9c8058f691d020a1ca298eb9103a53046b594ba977312fc563900f1772351a964cc49183e219c8208f15071e489c846538da5da2e9c6ce8edd20163da474082870202514c75c881d29824dfc6b593e921d608bc4638bb91a6554d664595351bba33146568cdf195e32c466d86bf1fda002c3f48b9107fa3cd490292091a1e41cc9388cf3270a4cac82555359dba402c9b8953528a620741438ddd198a326468f8cad19be32bc6588cdb1d023ae4a608d6b1ab236641fd938d219a417470f842920be4b24653957d00162e4479a920524123b84938959f291337d44f59050994f322c64c9171172e1fa47f68ca721c954d66ee8cc519164dc464c8d1f1c0e418498c8cad19be32bc6588cdb0b6a3d1c7b48e811e823ae4a9a94c11e122f346b58867259238e4abe86f100163cd4902920924e25224825931d278202842178ef2a593377468787e92091442660692ed1c6a326468f901522223cec5d38e17195e3f9c6958ffb22122c7c964937f2a263ae2964cc171b3a32cc65792c92a16382c7408d591d72375ca6092f9179a373c2038e0126d5442660b92ed174e36743a0878b1dba402c64c9061263216d47a38e811e823ae4a608bcd1ad64dfcab690951d4e387c82f910919f638e43788c132b0a207478494bb0c4a0beca235109979a4c647b48f41182e3d2c09c8fbd1c422c0c98e864f2212438a695cddd1cd6392473154bb9d02356475c937f2ac939ee6458d249c6b3d6476388df181a4bb49ea8e171eb23b1c46f8c0d20c24c649768fff1fce) (ReplayFast.packedGroup 6 0x1a5c71995651d713f6e9338fdb1c663b9475c8697181a38ccab28eb8aac334dc7449586a03b366477286971c663ae45e18d6d1af230647408f571e763b1c7808f071a62308c393901d212a2b1c4679561230a44dc6b48b5708324514869929711e231948e955619ada3664393901d212a2b1c75390eb18462f0c60c956110362d5c03891cb230d55865e18d6d2ac148b68e69059200a306476f8bd70c1e055c9168bd7239a3b7c772919f20b240146b6860f2aba01c490a8d451dbe3b9434b8bd729823ae47498e951bba0b1c8eb91e91cd236d496e519f9f724c7a916d26703fa4c7ca608ee51f723cec75c86971e02559446e8b7d245a132c3689193233a467c8d18ffd146e161463a9365252948b66a2900f1afe49e43c38ffd245a17049e155659bba3a4c74a82c723ae47a47348c32a39b41648028edf239a55948e68edf1c663ae46068edf1dca1a5c82c9005178635b46bc8e1318323f9c8818d992b56308ca4f8727222240548d58ddd09da3c5c751956aa35746ac3938c231b322f0c6b68d791c2630649fe8823050e44fc8699033212a034c478899d2296319461a9016a7fb383c80a8727184636645e18d6d1af230647b985b51ed21aa49fe8c231b3235b4709881b16ae01c48bc9187242a43ac753909523960414616929ca7fb434c47f88f11eba30b475b8cf7005e3bf47a093fd1e5e4c5c53a886d23a6461c6328e211c7237dc98c51aba26a461489b8d690b6a3da45ab886d0aea451435490d32066425406988ff11e21a047ae91d3188a311c75b8f250e2e00bc98b55aba73634c2ab2d2671c663b9475c86971fb6440c6064fdb8c9230649cd8d310e4e35ac7ed9565242a01c280bd29724534a749148418a633495495953179d4e425491b8c739c3e190c853556ba3ae109c73551039c66440c75c5149a4a617b28e6d059200a306476f8bd70c1e055c8e68bd71dbe3b948a49059200a35b4307955d00e248546a28edf1dca1a5c5eb94c122063ae28a4cfb9263d473693381fd263e53047728fb91d721a5c8818d9911ba2df48e684cb2326467c6208d20a39b403c6a28d7f213e1e1c8e69149108a04b28a4cffd245a014c8a4956b2786121c60286590a9a08e46399294a2073a4c74a82c7220555ce92a80de9eb336fc67b9208a5cf2f6c97392d0981b3a047728fb8a7374e6c6064e1799e63e5a606cf071eae3b1a84fc8dd213d3f9e3b784771fce30349768e171eb255cc98b92eb0e82378c49d8fd8a61f36e48b65317aae62fb498b930f13462aac4519319202e4c0488890151c7e30ac61392ed1dbe56ac63b8d9d23564bb4ab995ab18ee405c9808edf260a322c6ce8fff0d2e2fb498b930f163e4c647a093031d7238fc60b878b1a7a371c6eb8de526b23a4c92592f2a60b3c0480b9301222230a46128bed262e4c3c188953b1a7e4054555930526521834a298e31114630ac6138e371eba2b6ca6e8ca6a357305c3a091ab17da4c5c98c8e3f195e1e2ca868bed262e4c3c58f93191e823ffc34b92491fb1543678486252b06438a8d5cf0128a64c149868e3126523c2471b8f5d02ba1bf48d587f304ce543487251ab98f246ac72f943ca493305c9818eb91bae379474992f308824922982c4bf158e4c12a6ec15d1caa5372ad5cbed262e4c3c4d188a32632405c98091111c7e30ac6138caf19623b7c6ee95ab19164c22ad5cd2b1e021d040e38e6328a6002c71891fd1c6e1aac7ae86fd1e12306c98655739dbe4bea9d0cbcd1ae24e8271ac55321793dc66ec8b591ee13d666068f591c6a385c3a08de312763f627acce351eb23b1c46f8c0d20c24c6470b8fff0ede11dc76f95731e76444480a940b1a3e4f7cad58b1f2a7a3ee4ab68c0d1c6a385c6578fd5127639a4009925caadb381c6f1956d195e3f5475185710ffa39448af893b182e4c647a08cff19fa334c66792ed1fa6378c6578cdb0ec627747938deb1b72562a7e9d0c326963f4c98e556da6e23eb46b34fd399a2333c7e9553d981a38d470b8caf1faa39a45c88f12aae755cc80a91112a7d4d2e19782a526954fb662793eca64316d49908fb719f654f2a9acfb71b5638e499084e529ed442694088cd21f538d6606906126323f9c71a8c991a3e40548888f3b22124dc4a9a8ddd1bae37947fd8c171e8255b458f920126fe544c75c556da5da2e9c2da8fb71d0212ac75c94c126fe2f346b5956d25bd54d6a9a910926e2303471a8c991a3e40548888f3b1dba4bb45d3900b1c2e41847f3944b0202514c40e942f18ae54c4a448c0d195e3f9c0d295791ff6389c89d8e62a9134c74a448ffb26fe544c75c553198ae38d460692ed1932347c80a91111e762e9c8849535289650bc76e900b1fce4dc4a29881d02022c7c1438e170e8241846598caf2a62303479d8c99195e3f9c5638bb91c4e49c43fe84071cd245c45c880731efa55f49218ffaaa634c74a448ffb182e54c4a858e0b1ab2364483b84d320e644848b85201982e54c46ac513b9c9249c2a44c7411932337c6578cb119b6071c731800b0fd22e441fe8f3523fa48148b891eb1dc249c4abb86ab1efa154c7138f7905f650b49e0904b250a387c467948920b9315e60690611c6a4bb464c8d1f202a444479d8ba7221254d4a25942f1dba402c7f3937128a6207445181011c2e315c89d874118f232bc65881c71cc6)) (q (ReplayFast.packedGroup 6 0x2eb49a1865b0fd241ac76f84771d763d048cf8cff19fa326499b84bf1dbe387c8cf8aab19fe33f47a794111c7238f445e9251207a4ba425f8e1f233e2aac4518c9902e222f4847941716064d6caca5251a4a2423a99bd3d919a64cdc0b593d52a364ab46f09108976b4ba431a8e1f233e2aac67f8cfd19323d3ca088e391c7a22f484b908f26b615749ea8a111e0949462ae8f04aa2f02e4a8b55959d06490491d81b5019e565477453379fce3b7c23b8cd3073a3b0c3548f051bde4cdc75b8cef1be64942ab9d5732395334e5f685c326f93aee75d8c9d1936334c82d86971eae3b1c74a8bb11d0e2eb2669ccd31fce3b0c3548c2d1d6e33bc75d8f4d19aa333c64e8c9b1916195c8e182e4a66f3afc9748205189a3b0c7a0919f06223d3467f8cfd193a326c64c8db10aba186499b8f6711f235bc9ec8bad22ce4d0c3fe93d51bce5012962d15f25893aee75d8ec31fce1aa46168eb719a633bc6688ccf21ee19e474d83dd1f613aee7f38ec30d5230b475b8cd319de3d3464e8c9b1d76170c8b3865b1f613aee75f8fe71d861aa49178c2d1d6e3aec7a0919f19fe33f49ec94111c7238f41b98bb4ab57378c9394bb5976a467c2048ec31e9a327464d9167175a1ff49a18e951d8e3d5c34b8ee51e0a274c6d5901b1a36364c713844f2186419a75dcebf19a633bc7618fe71e823d343548cff19fa33446678c9d1936459c40f865b21ee3ec491785c327b23d3e8cf8cff19fa29cca0893c6aad7514c780546f9b56274ca374cd39d7e2ed47618fe727be1aa47848cd3191630b475b956b1e0a3d3c75f8cf71d863f9c7a0919f13463d3467f8cfd19aa333c64e8c9b22ce2eb48fb881f2686037c75d8e9512124fb476387171c723d5c71e8697077a419c593886718153d3e7618fe719a630b43548eb719ee322c7a68cd5199e327464d865723860b92ab5cc9d19363b9434b8f571d8e3a545d88e87175946ae60f908ca1871e2c9394ebb9d7e3b0c7a086a919fe33f46688ccf29363aea8ebcebf19fa33fc7a0949b1836467c4d18ee520b63c1436493ed286e4f1a669cebf1d863f9c9ef8f0918363d048cf89a30d5233fc67e8b4f19a648bca4d91d120b61a5c7ab8c9d1d8e3a545d88c9b1d0e2eb2669cec31e9a33446678c9d193642d46d98678a83f33fc67e941eab171b3c238907e9d7743dc91754db8d9e38f2676d05119da426a99ecebf1916467c66a8ccf1b524cf447c8f0929b633cc32b4bb5985a3afc5da8ec31fce3d049ef919f163e3d343548ebb19fe33f464c8eb71bf6562c9178cd323ae3c2467790c31d7e3f9c76186a91d6e4f7c7a08bb52b1648bc66991d723563c22861d0c327b2170cab58f4f2b561a5c7dc8f57279247a476393471bce4e02ad5cee520ce14e468950c39d7e3d048cf840919fe33f471790c320ce416c227872d282238e471e837314e6346a861cec31e9a3aec64c86971f72430c7ab8ec726b93d3e9bc80b904ce397ca8b51d7a0ae475c36485b120e1334e6698ccf011a33dc7a791caaad73afc7618fe727be3d045da86a92b1648bc8eb8f0919fe33f464e8c9b2ad64f248d592ad1d8e3a545d88e87175955ae75f8ec31fce4f7c7a08bb50d52562c91791d71e123adcab58ddd2b5555ae7618fe70d523adc6fd8f4d19a6333c64e8c9b2ad64ba47f38ec30d52562c917919f163e327464d8c991b722eb49a18e9527aa3b1c9ad94f0aad743046d989f4a3573f9c76186a91d6e3774ad5ccef07ba33147618f4d193a326c8b38e8f0ffa440e940842724e14d9694088cd21f14a562e18c759bce426a8f4c1a52915475e67f8cfd2936475aac5ccd1199e562c7618f4d193a326c6d9558b8cf242d28ebcc1b169e467c4d1905718163f745938c4920e1430e8cf8b1f19fe33f460b90c2a39733546678c8b12112ed67f38ec30d523dcc8cf8f4d19fe33f46698ccf193a326c8b38db3222e1ff432d89f51d96383c5598eb719c22ed48e591d727b2562c6e49386a3af3afc9ef919f267a3c2427790fa9d2b39147618f4d19324f6a8cfcebf19fe33f47c18f40a67b31146d4933ca3973afc9ef8cff19fa389c36b887127b23c246d48c45256d474e3a187a318153eae4f48faaa28b3784824513799e243f2ab2cfff0d2e4bb46cb8d9d1d2645d475c910ea03b306c3e3933a9fb737cc4059395260f1fec84d5301a3de3cdc78d8ecaa00b416480250619c8a303475c9244a7734ee49da53159e5e3bec3544eb39bba3acc940501f97c22f7c46e8d451afe35b493c901ea63f322c919949fa93e3cec98f4efda64a3ad4a358ec725fe502e80190ab26e2502ca348ddd038e3fb40058fdf1d36422c77e940b202a3b0c161835107963f8498a94771a2d3bf69da874121ca322ca03933110ce500468b50aba8164054888825b0d2e3204a358ec7248e3da42048ec3200651a4a3f904f1d723bec6938cc9198e37749ab92ff038e392c7f693b500161c9c79a8eff22ea39ac5988f31058e3c7c85593a91d26389c4ee8e1f16923b4c82f8dab1b3622048424ebfa0323afc7f38efd1ee53e9e64c92e9268940f65bd92e991be3b1c974903d1f4d406680c9015222241849809306a8d351a47f34bb1975e2eac5d89266a45b3bec7a6cc811e9a3f9a8e6cedf20b240148e6922d1fb648b48e68edf1c663ae46068edf20b2401480e8edf1dca) (ReplayFast.packedGroup 6 0x524675f8f691ec23d049ee93ff1d8e3822761cec32921415e75d8d5b08ee3b7ca799232a7bf3aec6ad84771dbe54249194ec3a8fe349c64080a125a13826a3f8d2719022b0c96850db9a4e3204a3f81a501424ab486d4fe599161d040e390e50446396c7f24c99a7ba428e974947f2146349a75dd2e91d7632646a5947f1a4e38249ad93d51276326475d8d4b1d863d849ef940719161dbc23b8edf20ae333c72b93ee9c133aec7618f6127be1dbc23b8edf20ae333c75a93ef1cca207c70453df9d7e4f7c9a592e919323aec6938d6727aa352c7958ec31ec22fb471588670d92467c9b88eb51916535a9a5cf09193a4d2a6b3d2e919323aec7618f6128fe349c9ad8eb51ace33449ee4d67a5d23aeca3f8d271932428a8cfcebf19323aec6a58f2b1d863d843b784771dbe4f7c8cf905717da3c246b386c913d24dc475a94ad267d33466688ccf21ea15c47b293d29e573afc7618ebb1e824f7c7b0919f13463cac9a58f091892507c75f8ec31d764f7c795934b1e12326497f8ec71e823d848cf8bed2951507e75a941f2972396c5128e08a9733774824541fa7ba507c60f8fdd186e42329a5d01925d2326475d8d4b1d8651fc7b08d2719b24d2c75d8ec31ec2334466794b91d7e4ba464c8ebb1a9640347a08d27233e33fc67e951b27aa378c7d654b9a9724f729a5ced726b64d2c9ea93dd1faa3cd40058f12a01b4ba475d947f1d8632646a58d2719a2333c645900d05ca3a8c7ea93d526b650a475a4f2b993a3afc64c8ebb1a963b0c7b0876f08ee3b7c9ef8cc9198e467c4d1905717da3c246248f2b1d2a3b0c75d8f611bba4f749748ebf19323aec6a58ec31a4e51fc9a58eb519163d049ef8f61233e268c5f68cd1199e50a47048f090cf2307ca0f8c491fbe42346928b270f164dc274acebf1d763b0c74a8eb5193240a464c8ebb1a96322c27e8d251fbe19e470450299a96322c9ef8f0918923d047b0919f13462fb4814878b26e22c9c70486790ae23f7c7b290e516c63fb49ee941f235540a664c8ebb2052352a795cd670c2e306c9b8878b21c61fcc0098e5f1e2e50647958f3e993b40649748c991d7651fc7618f611a4e33642138c9d13a2185c64c8ebb1a963f7c74d90e521c6330427e8eda993b002c33c8e091dae4d6c9a593d527ba378c7f654b9a97243d274acebf1d863aec9ef8f0919324bfc7638f411ec2467c5f694a89d773aec34b8f571d8e3a5464e8bb119363a1c5d64fa79f4e05041a890709f4f344c78082c32465335638b92529d773aec66a8fa6a72b37ec9ca53079e6a4c1aa7cc0cf29f1335675f92e91d863f9c7a086a919fe33f464e8c9b193233549178c1928de526c3dd957b176a467c4d18c11186e3f725dacbb5249a2ec47438bac976b467c4119032a8df3afc9ef8f091d7e467c58f8fe71d861aa466a922f28de3b1c5da92ad0b26306467e8f4119fe4f248eb8a0b251a4c4409c8e3d1c724ce4729905a976b475c5c894c299ab3b0c7a68c9d193647dc66a533797860f2c8194cd584fe38228e5ccf31f61475e7618f4d193a326c8fb54b9a97215c2a37cc9d19363a545d88e8717594b9662392e4a67b0af49405149a292426aab9cdf319de4e02abdcebf1e8233fc67e957a9f4f3e9c64e8c9b2a2f4ecc5d6552590865492987cdfb261d4c4635483dd26213aee75d8ec7193a3a545d88c9b1d0e2eb275dcebf1d763b0c7f38f4127be1aa467f8cfd1eae1a5ca8b8f092ae6416c624933d164e419ca3793d90abe198c8eb533daa2e3d5c34b9573267a3afc7f38ec30d524f7ca8b8f0919fa33fc7a0949b245e3d346688ccf193a326c87a8db30cf1475e8eb922ea8df3afc9ef87831e114cf675f93df1e12416c6248c1b233e268c5a7907eaae73afc7618fe727be545c7848ebb1c3e3d048cf89a30d5233fc67e8c2d1d6e33dcab9933d27b251bc75f8ec31eae1a5c8e590671fce1aa46168eb719ee322c9ef95171e123d3466a8ccf193a326c433865723860b92a37d46f1d7e3d0464d941f255a33147479144a8df2d3c605533da33e102467f8cfd1e9e38e471e8cd38d9e0dcc68d4f4f9346311c80e51cb9fce3b0c3548c2d1d6e33dc7a68c9d19361c5c8e591c305c955ce75f8fe71d861aa46168eb719ee4f7ca8b8f091eae1a5c7a08cff19fa389c3c18b2727b2419c6f987172ae536c66d88c45132e4ade0a892b6a3a72c9c8e955179d7e3d5c34b8ebb1d863f9c7a08f4d0d5233fc67e8c9d193647dc06f951719e6472c7a7922f19a6202c99e93d899a73f9c76186a92a2e322c64d8f4d193a47dc06f8cf3239641ac1ce91670cb62e5c75d8cd3185e37b40dc8d2499a73adc6738fb09e9f3afc64d8ec31e9a32748fb80df2a2e33cc8e58e0f19163354667865722ce196c7ab86971dca3aec70f8f41233e10241888cff19fa3d3c6798f570d2e3b9476f847719a63ec27a7d3d91e9e4cf47828dab28de361c80d533d9c1e3aec7618fe727be1aa4046818d1d6e4cf483355179d7e4ba464d8c9d175a4d0c7618f4d22ce218c7ab86971dca3b7c75d8e1f1fce3d048cf8aab0d5233fc67e8c9920b6545c68993371d86326c64e8f4d22ce207c6688ccf21e94cde91793370c6a2ed49ec86630ec61e6c78293d51dd215749ad89bf21214cde75f92e91d863d5c34b90671dca327464d8f4d22ce218ca8b8d1320b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f6c8eb923f26224ed45e8932520ae0b0c0e78f0127ce345a82bcf2b1d8e2f6c91f9311276a30647a093ff10462efc5de8eec97a33cac7638d2728da3d847ab869704b6356c23b8edf24662f6c8eb923f26224ed477d8f4127fe13fc5e08bbd28fe3a1c1e18bd120ae552c9568d171c82071c37e8cf1197d4c467958ec71a4e51b47b08f570d2e096c8888efb1f0e3d049ff89a31ab611dc76f931127923c043c5924d1da652bc7ae8cc31c7a3e846d38ff71e563b1c693946d1ec23bec7c38cc31c7a3e846ad84771dbe3d5c34b825b27923c049268ed30f8e00a468b949925593fde7fb8e1f1e563b1c6938f570d2e096c88890151e824ffc2048bdb1ab611dc486846b0b3e490469f92371b42413469d8e2711023c7c6eb90089fef4c945e894111e3e3fdc7138d1710263faa661cd5b08ee3cac7638d2728da3d847ab869704b64444a578f5d1df64c4476f93c91e024934769878b1c3e475c80a8f4127fe10245ed8cc31e563b1c693946d1ec23bec7c38f4127fe10244d1900117a23c7c71386251a36345c6378fea99874c94486846b0b3e490469f92371b42392c6d5875b1ec6076c69d4feb8e86302a5e8cd2717b637746f190db248152be7958ec71a4e51b47b08efb2622356c23b8edf1eae1a5c12d93c91e024934769878b1c3e475c88890151f0e3d049ff84091992332c6638adb21c61fcc0098e5f1e2e43bc79f815d15ee0db471393251c7a48dc80094aea7934c448eb8dbd1992332c70993c915b62f4464590e50fe62e5c00982231cbe39948f890ef21e2057457b836d26e237a467c8feb198643a416594fc97a34f247958ec71a4e51b47ab869704b63d6c5e894010dfa33045308ed121f94f269e48f2b1d8e3d5c34b825b22223d049ff88a317822efc6ad84771eba09347bd53c99e563b1c693946d1ec23d5c34b825b2222356c23b8edf1fee48cc9fc93c8a623475c7958ec71a4e51b47b08f570d2e096c88890151e824ffc0808bdb1ab611dc76f8cc919964c449208de312763ecc6458fc31a4a3c043f980131cbe357c73490a9205656ac6dc83a3194a32847138d3f246e43bc0ea8f5d05264f7c7fb8bb49f672f6c69391d72622490449d8de31e563b1ca368f570d2e096c6ad84771dbe1d0487180131e2e3ecc7808fad1eb54f7e550824d1d614c467958ec71a4e51b47b08f570d2e096c77d8d5b08ee3b7c9888d1727be3cac7638d2728da3d849888d1723ae52046458fc323ae349c7958ec728da002c7b28fdf28de43949928adb23a55206a6190db2a064c929efcf5b27be3c04769878b29014c4698891d71e563b1c693946d1ec23bec7c38f571e824ffc58f8f6321b6367499294311c7a314477a8e4103b633c47698de5047e37c49c053119a4e3cac763946d1ec23bec7a094c30016422c74d8fdf1ab611dc76f8f570d2e096ca4c8f011bba475c7fb91111f0e4ffc20488a317822efc3a0940121ca3d74660824d1f6243f47cb8e27047e38a471e8ed3205e12ac6358c711a35475e6938be117b648ec74153c99eba2ed668b881317693dee50b86911ef5474e6ad84771e563b1c693946d1ec23d5c34b825b22223d7476f8f011df63e1c7a093ff134652948e9524d9bca1e2c4ee8f1e976b3cac7638f4127fe228c5e08bbf11ca1a447bd546d97c22f6ca36941ea87f4bcc7ab8d1f287d55ee9ee86a1248146aea3f8c7f235639c2a4dd45b1eb951be2b890bd216e154c28a912aa357028452391aa9d0f51fc63f8e710b260a948d54c9baa0252e28d5d23f276552cea3f8d271902491c9ab910d296645d2814d47f1a4e32049239357221a12949da541b9ec23bec7c3937328353a567dd93a125d144161be90bd194a40aaa6ad4d51eb952e62b88ddf121a4414a5c542997b22f6c13d551ba8d24ed46a5947f1a4e3204923907b26ae33fc5f887271d6a45d47cd8e5b144a002c84591f91eca501c6658cc71e8a145489585532a5e42f499f8e1f07720d4494f905f00e20a4c90c8d4699ff51fc6938c81248e4d5c8868cfe99fb51fc6939241207a33fe42193b4a01b36a475b54b99c6a44aaa54cf6b248138266938c81248e38248ba541fa4763a0a6a9ccf31aa54f4e63f8c7b0446438c3a0911c993b32748714cd1982a399a64ec74125fd538e25f94e29caf51fc6938c811cad3bc67788d54a2ef0df46f38db9208a15047288ecd103e42ec85e8ca525fd51c66f3947120893c267c393891c82314471e94cd05f643eaa66ca0b1d363b8433c94cd1fa14e266f88cf127013b5e6a39043125a179c974cf2b17da09ea97ec3ad17ae24faa18c2fb2862154c66092fd21794c5675d9314a6b74ba49ad4ba99d762ea29a2d2e92689406676b9018aa073aeca814f2f9d763cbc9c4937ca7533aec9d453d5a5d24f52773cebb0ede3b9c95d922ea0c73aec8314ebf9e123afa967d2cf1d7d40f681e9176993f3aec64f51199d7644628d9cebb236548ee974923aa2373aec88d51299d7644a2896cebb225944ae75d912aa36f3aec8db53719d7645c288ecebb223948fe81e923ea0bf3aec82f51699d7645a28cfcebb1e5d490681e92409e833d0475f4d1f9d76347a6adcebb1ab52fb66938c8117b24b42795cd2719022f6c9684d67982a28227fbcebb1ab611dc76f8ff724654d2ea1a86969caf0a94968541b9892506a667c8e51eb9) (q (ReplayFast.packedGroup 6 0x42ae81793e71df63f0ca6b855f1da65424a358ec71c1242ac9ee54df9a9640a4a598f9b27b93d6e3fd86790f1237942af90af21361e2c6f88df51a9644a42a9926d217d3caea34908b1fbe306c7d5933f1e564cb40e793b4a05f4f9c78c8efb1c5640bc6628ddd2986002c3f48b9123ea3b847ad937b29be389c5768d191da5537e7ad937b10ce3bec81794c30016422c66293e718923c6460d8f871ed2268c7158dbd19b23aa48038e29102638f4a6f8cfb140a437c82383d124113d6e77d902f2986396c5128b911dc247d40058fdf0fd2377466293e718923c6460d8f69134638aca848f5b1da6096c34b8f571d8e3464713934b1c563c649f3902f198a377477d94c300161fa45c891f51dc254247698d191c4e422c7ef8c4918363e1c7b489a31ab611dc5e08d5b08ee27a4433932d28552f065e08ea9200e3c8471488131c7a43cc7ae534ba6963aa479e881329bd346679a8dbd19b249c49cb86cd22d6437c67d8df1213a346484d4f3da65a352ca59815d1e7940be78c8c1b1df63e1c6938c8128b23da44d18b1f1c56356c23b902f26e63eac5e88c49183654246cf937b2516219c576949297a33b4c6f28bd1286a506c7638f21205238248418f5c97a33794a35933f1d8e40a470490839bfe02e449d837d21064bfaa49c1d91d514f9e5e78c4918363bec7c38f691346332463f8c7b198e4f9c78c8db721163f7c5e78c4918363bec7c38d27190251647b489a309fe400ca3f94931e3236dc7ef8c1b1df63e1c6938c8128b238aca848ed317a238f423892070ae2415ca80874121c61e2c49d8f5b286a096c8f952079df63e1c7ef8bd11c7a31447208df11dfe33046938c8128b238ac6db9207278a37c46938c8128b238ac1be855f00763d6c958825b2a0250d48f953c5a16e4f14a208f5b000e484c12d950127a650d47dc893b21a951066f28c491ed2268c6ad84771dbe00ec9e2909b1c4e3aa44f488671e023c8412d8f5d0d2e05747ab9440a40f36dc6f29207211647f47ef8cb51a4e3204a2c8cc919ba332c85e837d0abe252c7ad825b0d2e3d5c7638e09193a4bfc7dc8a27038e530c877942d172249ec8f586ab058e4a12a49d46b1a3e50647639015193a4d5c888878b12762fcc12d8f211c12219c8438fb91e563aa49d48ddd29860f647138b911da63b844059492a7cf4464005867929864f9c3a0954b0f16438c3f980131cbe3c5c79f8e2713ba3b4ca84941924fa4f72aa5cc491e32306c77d8f871a4e3204a2c8f691c56356c23b902f2a8227a4433937b1e425424a1a8f5d1da63b1c0ae8f3d1c1149f69b9907e9e7b0df485e53e7979e312478c8c1b1df63e1c6938c8128b23da471593e71e32498c3fe8bcf1892306c77d8f871ed251fc63f8e711e7a550481481cf1d8e4ecca35923f2a122b0c769927d20794f9e9a59541205f4f747dc8f5b04b54d2e6ad84771dbe073c433934b27713cf677d93dd255a54247638ed3296649f64ee8bbd966256aaa6fcc1b1ab611dc7ae8bc11e4147ce7dc90d59d8e38227adcd5b08ee3b7c7ad4bd19bca33ec5e88d27190251647158d5b08ee3b7c7b292db20ae49a43a090e30f1624eca1a8ec71c123ee47ad825a97a3015c2b8800717a249b44058df521a92f466f28d2718fe31ec87a90b70aa60df497f91b327aa3b1c1fe90a325b64ab27adcf5b1e0150d66ad84771dbe3d5c9568697283650d282bcc7f18f6327a988cbc728b64cfa7dacde51ab611dc76f855f1e02096c7da8fb8a1e7332466590f297833da45938c4913462d3c75450f3940a43caa36d37119f23a7a795cc491992332c7d58fdd267e38a423890f3140a38f2a79d4f32649475e8eb8d5b08ee3cac7638d2728da3d847ab869704b644445e08f5d2622415c743932502ba2f446648ccb0d8643bc5308ed123e6356c23b8edf1e563b1c693946d1ec23d5c34b825b05823c5ca6f8bdb1a4e48fc98893b528fe415c35092411e563b1ca368e87177a4c92a6fcf0110c6399498890571d0e4c945ed923f276a30745e88efb1f0e332c663937328360f2ca6f8f45188e145472051f3a8ee345a5decb311f7d415e6ad84771e563b1c693946d1ec23d5c34b825b22222f047ae8bdb23ae48fc98893b51992332c9568ddd20ae345c5de87bb264a1b0c0e3815d23e649f25decbdb247e4c449da8d271e563b1ca368f61255a415c68b8c211e824ffc4118bbf177a3bb282bcd5b08ee3cac7638f570d2e096c8888bc11eba2f44a61800b1d3651da5e0cbd117b648fc98893b51e563b1c693946d1ec23d5c34b825b1ab611dc76f947f17820d4405d8f011a2e33cc9f19241279e1a847b14bc197a22f6c8eb923f26224ed46938f2b1d8e51b47b08f4127fe228c5e08bbf28fe415c68b8cf31e7a291c3509325255a3774a808f97038e15c48958cbf0a2a38a487a8e23205d3cf65e88d271e563b1ca368f6120ae345c6798bdb23ae48fc98893b51df63e1c7a093ff1146208c5e08bbf177a49046f18eed183a4ab47cb81c71f3638f465f87e91cb638a49b88a25205e388c45e8f3d2649415e7958ec717b648fc98893b51e824ffc4118bbf177a308477653e39bc64f8a5e8cbdb247e4c449da8f2b1d8e3d5c34b825b22223d049ff8823177a356c23b8edf24662f44a2d8f5c97a33cac7638d2728da3d847ab869704b6356c23b8edf2466) (ReplayFast.packedGroup 6 0x51fc7da8d4b20223ed46a5900327ce3bec7c38f691346356c23b94a51f6a352c9f38c1b1df63e1c7b48b1f1ab611dc76f94c526e640a48d48ec71eae402434b8dd7058e096c8888e3b1df63e1c7b489a31b3e4bdc7d08c47203938ee7698e3b1ab611dc76f8e27164e49c47808ea30abe51ba71dce3b078a306c7b489a31ab611dc7d085530286311c83f8e291026355c7ae8a612a5d38ee71e8c511c8233e428a8df11c764fbaa62ce2b27ce400c7da94c51a96332c663950105ca15c40df94491936540c2a9912b0a2a3d12a24cddd1a96071c7f6800b23f63cd40df857105ca1fa466e8cd9275a36d4a2492d325ba49cc6608617209633442a98e9f225551266ee8d4b038e3fb45c891eb001647ec79a87e9198a36f466e8cd91b6a4b4c96e92730c2e1b34825920919f24dc42a99448a98b352c6938c8128b251fc7dc92ad1ec6096c76393b926ae52cc5f78bf122224f9c6ad84771dbe531477d8f871ed2268c4118d5b08ee2c9c1e58fbb2a324ba4a7291351da60ffc8bb8d3ea98b3c044868b31298a3efc28a83831dfe4dc433c8e34a94b4c9467f8e87235652947638cfd1eae4ab46f18f9b0d2e002c3f4825b23f23cd48458e5122ca4444ace94d5208a36e476993a32a724dc43a1952f1eb9535699291111ab611dc76f8cc91996331c7a2929319f638f42388c0b0e8616c47ae8f010d8643c44e892f8a0233f84919825b0d2e3d5c9dc8ec726ae33fc81494b317e24c947dc8f9b198a002c3f48b911cb6422c6db91f51dc228948088d5b08ee332466580bb29a940468088fdf2966378c6ad84771dbe48cc12d869727723f8468c89dd246a4a7c79e50119da65394a9c4f3d9e7a3d72acecd5b08ee3b7c7138b272b56370e5988f00aa0737740e38fed00163cd466e8cd9217a0df4825927324e2090430b942c99a337747f68b9123d651229d6cddd1a96071c7f68b9123d6002c79a8ccb198e4be49d682c70c2e3d142cf803b250a50b2a24d42d217a252c9424fb5a7ce349c6ad84771dbe31fc63d8fb520064f9c77d8f871a4e3204a2c8f691346356c23b8edf289248cc12d86971eae3b1c66893252a06400c9f38d5b08ee3b7ca24923304b6334499286970e82306c77d8f871a4e3204a2c8f69163e413c75c8de31276370c49d8de30e823da44d18e2b1ab611dc76f8cdd19b2398c00587e91722396cace8f35240a45946af8a25246a501490f9011209649b49b8837d0aa642fa6e1cfb926e6370c49d8fdf21c5370e4a982db23523a4c1e282c71262370aa81ce091f723774731800b0fd2396c8459165144a392c91a90112a064dc4a7285531da643d485e880b24d9540e80193e71ab611dc76f923304b633449928fe10e82306c7b489a31df633246658b2720223904623908d20fe25e471495029f6b4bfc88d911d22d23b1c7348e5b172e3d5c34b825b2466322ca6393d52146530c9565503a1e23d72668c6971eae3b1c6938c8128b23b0c72b8de312763ee47318e5b27a551263a09003191651243a090031df63e1c66894a529ca4c94769837d2a0533466f18c8b127643840098e69280a389c9f38c1b1ed2268c5a78cd120fd5126a248fb520064f9c9fc874118363da44d18efb1ab611dc6658cc71cb2329c7338e41172e30547328f451c4218348a993eb1b4e34fc6b18ed3102639bc83f8b271e41512699290db1bba398c0058fdf21c93b0e6938c811d85436e6938c8128fe436c8ba9241248e0a94a244fb5a0064f9c9fc874118363bec7c38d27190251647b489a31ab611dc6658cc7294a4dcca7293251da63964a818ca71bca399c3f98223182a4e1472d92db1f72096c7da9111164e3d74752c8131d49400e9f38c1b1df63e1c7b48b1f2006413c75c946b1a3e501c76390152222096c34b8f3127ba4dcc8148e0919164bfc3a094fd058e46a47494f31a8d63b1c9f394071e6251ac76393e7280e400c68f94691ed2208c77d947f1a4e3204a058ddd28d63b1c9f3940719164bfc3a08e6300163f7c872540b9a96411c9da94b328161fa49ab8e5118462fbc5f88fbb25d235e493b913521a20ffc62393a927463902798d37b25fe3774a358ec7038e3fb40058fdf1e6252cc3c58e7a9e63413c75c90031a3e4054888825b0d2e37740e38fed00163cd497c82c71d263bec7c38f6908122cc479895ab2752389c4ee8ed31b3636aca7284df21494f9e77d8f871a4e32049f394f328d63b1ca848ed329c23beca848ed3205e4f9ca798f871992332c4f486c910ce3bf499f937b27ba02e43c58d9f21c64bdc76787f2a9c353849ab55419b3e4a2aa84d02f27ce53cca358ec72a124dec4338de5205e4f9ca79946b1d8e312460d8efb1f0e3da4a3f8d2719024bfc9ab8bf12a824f74731800b1e6a42ac9bd89dd218554266f289dd0f1642bc93987631e6a382400594c327b942ae6248c1b13462c9c5a78ea8a05f4f9ca79946b1d8e51a46248f191df63e1c7b484ff1c5651fc6938c81208e4ed481494b300161fa45c88bc7039e4f746f18db726ae39448fa8ee1198a2fcc25494e11da6346482289dd27522a849bd54e19892306c7b489a329c23e8471e84710d9e3f729f3cefb1f0e3da44d193e7205e42ac77f95091992331c4ee855f214d5426769950929ca3caa855d0ab205e3c6477d800b208e542476989dd1eb5411ea358ec729bd))) (q (ReplayFast.packedGroup 6 0x34fc8408f45253e14547ae952f26e13f0e6798d5b08ee4dd494f8f5c9933400c7694d49a0324c947b48d17208e208c0058e9b1cfe4dec6799375253e4cfa801c23f06fa3c22a12ccf328fe2fcc5f78d5b08ee332c6638679103e47e474d8fc91f624dc411f8515257a3b4c7a28df9210234faa50cec72941535ea6b8f192849535ea6b942520063d846a48eb528d23d04a3f8d271992332c64c94d72006352475a8f6128d23d04a3f8d2710263f0c6a593b5210e3b1c9ff8f6b1046268c653937b282650948018d491d6a3d84a6b946910263f0c9da8f41210e3b1c9ff88231346329c9bd8d4b295a002c8fc8eff28124eb2a09d3dd0d42504c92081311bc624345988c0b1c4e42ba64cd33f1932352c9da908702ba1b0c76390ef27fe3dac0e6908b1046268c7518f650cf252b49ee86a1248256aca8c8131217a0df4a1f4ca79026306c593929f18223aa2843d0031ec2352ca128d491d6a52cca6f902900163d949ee8f352b5652e4a8d937a9f87306ca6b94252006352475a8f611e8251fc6938c811996331c7338c1519f23f0c763907b25fe4d5c3a09087194e2fcc9bd87f3172e088c59393851cca396ca568ea918b63d149ee89a30e522b143068f151eea46b49d454ad9bba071c7f64fc3a006352475a942519163d847a093ff13463aa47ee8b2707b24deca1f855f1f85399e6458c7f18f6332c6638a091cce0b943a08c9ea9af50948018d491d6a3d84a348f41199231fc6638e7129ae52b4a1290031a923ad47b0946928fe349c6648ccb1932352c9da815d0d860f2c877937b039a218c1608f651cca3c5ca6f94091d8e4eb47b5957aa9af4cfc05d88e527664dec645878b29ae3f0c6928e1f08d6157c009822327523c5c72d8f3f1c4e530c9ee8e091f6a3b1a64ccd271992332c05c8c8b265a1fcc00982231cbe39a472d90f121de27440ae8fd5193152b6a1290031a923ad47b094691a4e332463f8ccb1ce2073c43389e927664dec99f80b9295a1e2c96587f30446397c72d90ef02ba32669ea94c3193150968018d491d6a3d84a348cc918fe31ec6658e71280e50940e7886713d24ecc9bd933f01721e2c87187f31cbe43bc0ae91b2a84b2d3c8018f6117da51fc6938c81284a3b1c9ab8bf11e3d421e3c59086ab573d847138b27298a56aaa12d0031ec2501c6248c1b1a923ad4a348f4127fe13fc4d18ea91fba389c59383d926f650fc6f2855f215e1e2c6a593b5178e50925f6cd2717b22f7c5f68e8324764eac7634f1fa0063d84a038c49183651a47a091d728fe349c6408c7f1ce23c7c8018f61280e312460d8f411bfe352c89e8ea91f9e4deca5a8b3129663b1c9ff84ff284952d63c18e271bfe400c6a48eb51ec23d04a3f94b51c061a84a5993dd1d8e3774a1f855f215d3c7e9d98f1f1d52268c3948ac501461a8c9ff919922fa4864763924726ae2fcc25482a91e22477449d878b22ea4dec2f38ed70d224ba4494844515e2478a8eed1d71836400c7b09407189231fca348e7127663c7c754872923322b148be947f1902349c7a089a327fe3b1c9ab8bf305523c4425492ff248e028c90c8d491d6a421c9bd85e71dae1a44974844515e24774910892922e9421ea778e4b294338249ee4f1fa0063d846648cc71c4e2c9c9bd878b1e3e3cfc7638e4ea84b5284a12513d9bfe352c5f591d728fe268c3948ac50d46489c967919922fa476489e945b17e63c441544f1fa0063d84a038c4918363d049ff89a31d523f3c713878326f63c7c6f2943ea3bb400c7b0907b1a3e4054888825b0d2e51fc6408d2726ae2fcc63f94691ce24ecc60d94071a923ad48278eb91c06378ca77937b164e3f3c3948ac50d4646948be91dd23be38b484392fd275254b490f91a907823a4c90783c523570b1c49890cea9df53bc727ce4f193952d66a590031a923ad47b08f411c4e1e0ca098ec72966378ca5a54139a4e3daca1f92411bca504a6a4d0031ec2352474393dd235633f480890031ec2352474393dd235633f46a58f9b0fd239447a08cff1d8e4ffc4d18101104637749d5947f28d24ed41e191d718fe436c6088b4f181630244b990452752504c9bd8fbb20860ffc88350dba0063d846a48f4119fe3b1c9ff89a328fe51a49da83c318422d3c754541393ba504a808cb2720225316598937a9a93400c7b08d49298a436ca628f4127fe400c7b0925926f616c47b0937b283224ec64589a31836332c6638d25172e39945a78ea91f9e359a86dd35b21b6377464587411cc6002c7ef90e49a933b1c97f8ec31cae378c49d93dd1cc6396c9e954a5868e423a92cd003298a506449d8de319163d049ff84091ec23c7c7e18fc513ba387c5088c09287e4ea46d590cb1b3e4f742139258a83324ec6f18f611c4e2c9c78f937aa98b3d049ff89a31836400c7b0947f1a4e501c62486c9298a400c7b094070d9231247a093ff1346306ca0c893b20225292a0ccddd1e824ffc8018f6126b6398c0058f35211650647138b271a9249caa0ccf61280e1b2462489a31836506475454c5a7ba0a940d288d3248242346f1893b1c4e2c9c78f937aa94b2d3c75450119c4e56ac79a800b29853ed6a1f93ff1b3e36ac09884092195441666e8cd92b56441482553e7a35633f29add47f1a4e4d6c9ea5003a0064f9c77d8f871a4e3204a2c8f69104638ac6ad84771dbe) (q (ReplayFast.packedGroup 6 0xab485e5429a80e349c97592411a3e4e84a148af12919563e80a911104b61a5c7dc8e091eae3b1a9ead3d528a62fdcac790a325594f569ea8d2697ef501c12691d728fe2f7c5fc8bf717fa505413d54e79a4e32049ff949129cd31eea038d491ab611dc76f8d272932530c00587e91cb63d9474d908b144a500463d869704b644447808f5d049a55bc63d869704b6444480a8d5b08ee3b7ca4c8f01280e530c005908b28023d741268e5b144a3a6c7ef8ddd23ae349c17d8f9721f63304713823f21ca37f4a468d1f184e2f9461592cf25d63b8c7a491151ee63f9c9d2923122253b8e4518ee304f555be8958c5919e244dca99956f1f6238a469f8e2726122a845e793511d8e3d049ff8101269e53ec6999241146e50a2a46d407049a3d847b481011146285c3488d43291a351a63dd4c30fd231fc63d919722d155be63f8c7b22d1465ea4c919726f6530c005908b28024cfc72d8a251d363f7c7b28ddd1a4e32043a081c72ade43946608bcf1f2e32fc7d8912b1c52389c62c953320ba4d447ab8ec6a6a3501c126947f1a4e3204923907b26ae45d45f78bf3119e53ec9a88951077e4ba48ca919b23022bc451b8f752a76350c55e8e18aa672714a9990b6a32f51fca61800b240a3a6c7ef94991bba501c6938c8119ba33647b08f691df63d5c14381011d8e491c8ba92ff0e82071c9ab90e517de33047cb8cbf1f62274411f8ed3232e36840e394c31cb628945c891f5209e3ae46ad93931ab6387c11b90bd0c9e48da8cbd0151e42514c8cb92e8a80f35246ad84771dbe48cc12d86971eae3b1c97f8d49280e3d846ad84771dbe48cc12d86971eae3b1c6938c8128b23da441194d71a2e3f84a3f935717e254046a487411902501c6ad84771dbe48cc12d86971eae3b1c9238d2728b248447618e0922ea4c947dc8e4b295a48d40058fdf28aa3524a568e5b038e3774a6b94071ec2345ca3f8d5b08ee3b7c919825b0d2e3d5c7638c811a4e4d5c5f78f69050e3bec7f09015209e3ae47cb8fa5197e39a48fa89d124e208fc76984ab1b424e4aa80d3b919fe52cc81493251f725514a8092352a42399e94f8f5ca8ab33048725393a19a3804891864f272648dca2a8b8f1d2548466a494071ec2535c68b8de31f5935266a4921119e63c647334bd5862204048eb9335154234a47948bd5125a09ea7f4cd5b08ee3b7c7808fe89fcb356c23b8d3f2a555286a5c932529413e162728f84a423535c75f8e3f1a2e3d8468f90152222096c6938c8128b232647638d4919b2484464c8ec71a923f9497f52119f72382472b893b203249749e994ef00263f7c78e921125fe357c33c9104a9733364a5c4e71a8fe31fc9f18e709a93352c6658cc71a923b1c64c8cf32b4e51ac6f18ff91a9635247638c9919e6569ca359301296e0e8c32783b91aaa3bbc23f946ea96f378ca5b8f4128fe5094252923f277a3bec7b0937b1de250faa12d5a728d6378c6a48ec7193252dc7a093ff0622352c6ad84771dbe31fc73893b3277251a491f86971ec2096c77d91111e025094a37900329613fe69568f9b1f2e002c3f4937123f2145478c8f44a603378c11f837d1f624e2432d94cd26e13bc67b08f4127fe10246cf8ef11ec22fb47a093ff1ab6331c7ab869704b6444480a92372602008c6148c270e1e0c448eb8c7f1ff2441c02680e11c394c069d4860d04d64c0413f8c5518a642f485b85530a2a4f1a778d05f00463bc4663860d04d64c0413f90b69de34ea46d5844f01c242129decde3193252dc9de90ff29620e8c32783b91de251ba87fcde3200551be32783b9217951aead38d491d8e32646a5947f18fe39c4a358cf31bba52b47cb87e91722396c7b293cf26e247c4512946f0a2a54cc87a95290a5243faa35d2ad27c74f8c2528ac3207a4eca9f1d47f1a4e48fc92086a1276952c66ad84771dbe3d847ab869704b63c0477d8ed3089e367c88890151e824ffc2049237004652c49f18fa0a9633d049ff84091ab611dc76f8f611df63d5c7c38ed30d2e38f412d81db22223c0480a844f29614f8e014949cab4f35247638cd92b4e35247638c9919e63d049ff84091a96356c23b8edf1bc64f8ca358f61264a3bec7ab8e871f0e1a5c7b1825b1f36071ca808f0117220dd483991ab1f6151ae6a48ec719324f8c6798f4127fe04044118d4b23ae51fc6658cc728d22fb4a35937b276a3ad42c983c3255a3e6c00591f91d363ec49ba8e27047e4cfca1f872d2a9a28245e7929eab4f4f9ca5cd019264a51aa64cd4d71a2e3afc7b093bca357389c11f8ed30e5a400468d8e2d25aa46ac8044d49a9ae51fc6938c8119b2491c67f9357221a2fc49da8d491902491c88693b528fe352c693935717e62fc45f794b31bc640a4a2c94d71ab611dc76f8c992966378c6a58f9b00161fa45c88e5b1eca3cd49028d5f144a52e4ad394b31a963e6c00591f90fd2378ca6b8ccb198e546c7b08d1719e63e5c9b885151e323d12a8dd4b31a963e6c72d81c7144a50e46408f652972002c74d9247221a4ed4a6b937b267e546ca3f8c811a4e4d5c5f88823253d546e7a38f691d7e33cc7d88e271e32546aad3d10519e63e5c9b885152b4e329487a4c99a7ba3ee47b0825b1ed23bec68b911110460c44a5b8f011932356c23b8ccb198e3f0c32d82671cca394472f9087199a331c3069542a10f) (ReplayFast.packedGroup 6 0x4d5c88693251d6a4f749da90471dfa002c79a8e9526f6356e3128bbc9d2b51fc5f888231d2a501a9ffcf4120f633647b493ff20323b1c67f55459bc63d0483d94071a9255146ad8f6128d24dec9da82c3178e2fb411f837d202651c44118b57275216d49ff917d1dee3b1c71c94df1be231fa5f6cd4920f6356c7b09469276a501c5e3954526f60b0c6a58bed1e822fac8eb947f1d2e316c17d855300e6404c41187ab16ae16d496793ff23323dd48be8fb723423b1c627844f17e6537c15484a907fa3c442f391b9142e4ba4716869123493a5e80995451ab63d849bd907b1a962fb47a08beb280e475ca3f88230f56206c5ab85b5259e3d2c7c191c923023edc8d090d117de2fcc9ee9081038e4ea44e28df91d2d31fe5c88ee12135469622291a4a027501c83d8d5b1ec251a49da8d4b2622057437e9013211631fa8a3d14700e62e441fe8e5b23ea31ec8dc50ff8d9a49c26adcefb1f0e3da458f88232a8a349c640907b1a965164a038d5b08ee3b7c87f8ed328fa3bec87f8f871bc641ec6a58cdd226e39046288e3d05f6154c03994991b7209ac85e932f0ae209fc76691f52a3d526683d8d492a8a3da477d90ff1da644dc7208d4b293252b47c38c511c7a0bec845952f1d3643ec7138ebd1a9601cc2a98b2f22ca355c40f8da521793af69368d491df63a6c7c391371c82314471e82fb21fa32dc87d8e27211641ec6a5952f00e6154ca4c94ad23fa3cd487f8ed31ed20404aa28d5b21ea09fc51291f51e1e355c6d28ebd09fa4ee4a038bc71046356c23b945b1eba358c79084e50a4a2f529dcc6ab2772328434b8d552666096a75eccdd1cea3af4163951ca8fb002ca56947d19f638f463f815d21a23d8c7dc93b904b62f1c8888e671e0143466cf81db1de931fe83d8d4b28fa33c46f486791bc636f463f90bd21ea34148688d4b1a9236f41ba865b1da23a8c934916b0b6e1b341e88f7f1ce9434687e89d10672233488f893104820f7c73a912725721ff2a3ec6790f123524a3e91289b4b38b46d39407189e36942048d27190251646a48e1f1a3642140148d851ec63ee49dc825b178e3e9c86851379a9241ec6db8e9b1b7a37a467891370f864822a4cce5b144a1fa48b28d4926e251f62a990bd21ea09ac936507ba0f6378c6a48faca13331ec8988ca50ea642648154f93a986002c79a8e7513a22e448fa87e918fe4b4c95c8f65038e33146f18dbd19ba36e47c98dd3194a0e8c6fc92a522624dc263dccdd1a165474891507ba0f63b1c63d94b928fa4ab4a4c8fe92986002c79a908b280254ac9758f611df637747a093ff02024d6c0e3913928be4e5c7698e270e5a50ea89ccc7b20f63b1ca5c947d255a52647f494c300163cd484594012a564bac7b08efb1eca3d049ff8409201244e47b08efb1f0e400422792d4a2733b4c11f8e30a877501c25f86911a8d4bae5f6947d27ba37749758f4127fe501ca2984bf0202475ca1d827b1c4e2bc451b948d24e244e4804507b98f6501c8278eb91a4e3204923907b1d8645d49928eb52942347c7b48efb1bba5264a61901502024dec005911128a63cd4845825b25d21a5ca00933f15e228dcac794071c4e08fc9e084ab1da5563ea4692711d2644e67029138a8fb51fc69394e7854a069492052eb9a4e4bac68f90152222096c34b8f5698f731ec7a094e7020251f4ac794071a4e470433c8fdf1d364edc7138625047e50a47048ec71fd20934a1f8c7b28fa563ca0391c10cf23f7c74d93b70c4a389c11f94291c123b1c7f4824d103e394423f8f4129ce04046938ccd198e3bec76986911a8e34cc70f84ab0a4a179c8ba8fe517ee3b2c91d89c5286246daa1fcf61287e1a446a38d330956179c8ba8bf7295248eaa14cf4129ce04046938c8128b2501c6ad84771dbe4ab49ee8fb91d8e3d8412d92471df63c048ba8ed328a612ac9e092e8a38347047638c7b28fa563ca148f4129ce13fc58f940723ae349c71892ad1d463954a469009276e3b449ea8f570d2e096c77d8f87182e38c4751948d201246a4a038d5b08ee3b7c32d8a0b1da247d477093d30f163c0412690571eae1a5c12d91111df6352460b8e311caa3a8ca038d5b08ee0bec7d09447201246a40148ed31bca3c24938880b0c2e34fc8728bcf1ded415e9b88e3d20ae3e1c71e8c17201246a40ed8ed31bca37c44a590792139415e0ed8ed31bca4e229ead3d31ec21e2c9bd93d51bca49c4702905717da3dac920945304f62bc451b9138a7ab3d849bd8f4127aa113ca1f51c198f651f4ac794291e82539c4518101280e356c23b8edf1a4e391464092471c1245d49ee8f611df651647c38fb904b644448e0878b1c9e3db28e0cf0128a62fdc9748f0715e228dc3a08e311caa47048728cc11f62196c13394c905f601cc2a994312372511c8da84c525095326a03824d1ab611dc9b88e3d02e2350c71190f5217a271470f94c91a7d44e61fd9138a91b375c9cb4e3186ea3ec487d8cf105f644aaa14cd5b08ee3b7c6938c811c4e189411f93d51e023fa412d8ec71c123ee4a2c558f9ab611dc6938c811eba54ac8888ec728b2096c7048fb8aa57356c23b8f5d2a554f567a094e7280e349c7228c81049a4f546938c8128b2563c08094072852514ca7d8e311e82501c57893c1291a12ac9798d1e9c634ba47188ec71a3e4ab47f294b10c9e)))) (q (q (ReplayFast.packedGroup 6 0x4dec7f3540798b63e0c7a05331a0f61ff4203916b1f16321c64c91669a634b446988f071a4f325c64a9580a6df4b44ac3936ea73f3f9c66d9171273d4dde8528d1b1b2a387c9bb53439d8e491c8ba934317594c1e9ed9347200a0df49839404a8ff51fc80294c119033ae4749940502863cd43fd8fd0a8ff3d5c7639356a7bb3b1c9238d3499bb33bc66e54ad9fce3d1c77d85c3185a3adaac6d07b1be63d1c967931508ee3b7c7728697245a405484e9173028656349224cd99b12317494555519276354a82fccf31f613526ac3934899bb170c94a8e9d21f13de67a3922d1ef1413e83d8f47259e4c5423b8edf245a4b9c82c5587992e3254ac3501586fa4a527bcd2d117614dee77d939ea9df33ec7a58f40a7a302849e854b398a650447a39314a78f314c62a93c69a3f33c47d84f619da64bcc98a526b911635cc7b352c19fce335c75b90631c7e3beaa0fcbdd17c6507a6bec4ef26e233c487c548f97c6523aab1cbc32ac53eb66f18fac9f3b38347158f9ca647314c991521792ba262490b5007983638ac8035525978a549265dcc17197550166f19404a20f41548834f8197ce4bb47c052c39afa4b0a955cd7d25552f4e5e992c0a573324495c50a199224282644cc8924d538566448e149c3330a470c51719a2e1aa277dcefb0d5153a660b94e8aa6715c4a9955738b8655ca7bec3c51ef9532e60e94ca98070cbc601530f9b7e4c3a94acdf325293aee75d9170a9af322c6925437983650da99dcc1b26753f8e60c8fe2aa4b35cca924cd38f06334a99bcc21266d516e5e3945a9e072f1c78155479bb2551aaaccc4f2ab154564ec9514a94f10bca53532b9bb64caa8d4cc1723514fce5e193f2a6374c6c7a65557979a555a9a4d2e32691499e82c9266a5ff3a747e84cc98ec63c0275ac37d0aa642f2a34c37d0aa619e485e53dba7b6391264ccc8f192241da696d19f1a5a1aa273acc851bc6185c73a84071e6a254c64c8c85191e46ca64ccf0b191a46ca80ecc472039508671594209fcf3f9c83dd07b19323b1ca348eb519921d0497f4cc9a0f6326476392ff1992535c83d8ebf1c7e345c7b08d1f296651a449d8c991d8e53bc9bd8f791bc64054888825b0d2e3d1c7c3904f1d72337470282c71a923a4c652864f0aa6417c71e8293151205c48a78e27089e50147698f3506fa55426a4cd4929ae41ec68b8f6119b252b49ee8c1728fe32647638c811a4e4d5c5f88cc91d7e38fc68f94b328d224eca77933126f6378c80a911104b61a5c7a384ff163e3e1ca03904f1d720b1c74991a91dee535c83d8d171ec23364a5693dd1d7e38fc68f90152222096c34b904f1d720b1c7498441182e3d1c58f91a9084e3814a59946912761ddc0ed8c671da634841be8e01236a29648154ef79c7a33ec7208ef70052417476990452a9e487a66ed47f20f632647638c811a4e4d5c5f98bf117de352466494d71d7e38fc68b8f611a3e52cca34893b29de4cc49bd8de31e8e0c4427f940719ba3f54a7e84071e6a32d476291af12a6487c9d48ef7210239047698cfb06fa49ec651902a9d6b52cca34893b29ae41ec68b8f6119323b1c75a8e5727ba4bfca568e5b27a5328e65186aa99b351fc83d8c991d8e3204693935717e2352466494d71d7e38fc68b8f611a3e52cca34893b29de4cc49bd8de31e8e13fca038cdd19b2002c5c883fd1e6a48146af91f51dc23f54a02921f058e109c82593a9236a0df477b83a3215239046e88cfb20f24142a34ccc920f6535c75f8f471046345c7b09469280e4c449da4cc9a9ae41ec68b8f6119323b1c6648ccb19b2352c05c94b3127641ec64c8ec71992332c9e98c9d1e3a1fcc7ea8e5f25ad352e6a594df19fe1b0c00590192116057487754b3a0f6326476394d71a2e3d846648ccb19b252cc7618e0920324f74a61800b21164cfc83d8c991d8e535c75f8f471a4e32049239175280e345c7b08e0927ba3774a3f94c300163cd497494d720f63afc71f8d171ec2347c8788f79202a444412d8697209e3ae41638e930c2e381464c8ec71c124f74a61800b1fbe396c6938c81248e45d4a598f47280e4f4c872878b179e4dec9d89028a5d34be49bd945325d249c47138101278224a422294cea67f4cfc05c90ef02ba4bfa814d2e907f6533a878c61713a2535c83d8d1719323b1c7b08e0927ba530c005908b1992332c87854cfa9ae41ec75f8f4715e2533a83dd07b1a9640a4a5993e71ce23b1c95694b91bba52b40e387e917220ff472d91eb144a30cc83d8d4b205252cc7638e71255a52b489b800a98674dc417d8553237230cc1638617285a4a1426290bc986741ec6a5902929663b1c73892ad295a002c8fd8f351bba4be46195029a0523b1c83d8d4b2a8a52e474392ad295a002c89b8e31047e389c8148ec7264a3fa483d8d4b1a925514a5c8e87255a52b45c891f520e61fa48b28e5107fa071c9ff810124de4dc417d914705f638c411f932520f6352c8148ec72a8a52e474392ad295a2e448f891f51abe3d9472d81c71bc632a47cb8cb71d6613f41638f932131451e8dc91471bc6501c66e8ccd198e328430b94e31fca36e476590c9036a3714a134e31a0f6352c8148ec72a8a52e474392ad295a3d947185325a0f6352c8148ec72a8a52e474392ad295a002c79a8d5aa05355149ff907b1a4e32049238cff2052) (q (ReplayFast.packedGroup 6 0x4e443fe8c171e8216d4947944d291a3afc71393f6a33b362c8698649220d39967a38f4126423c5475f8cf3295a3ec2601d07b1e8e48b49d484771dbe3b9434b8f571d8e491c8869005208a3bdc9d9cc9727662eb2988cfe7275211dc76f93b524663d1c77d8f410b6a37fc9888ebf1e2a2c9c601922f1cca3d1c9888ebf164e3d0478a8c17071e489c8ce8c47169e41fa8ced07b1fce3d1c91693a908ee3b7c77286971eae3b1c8ce8d3113c64ed488893111d7e305c7a08f15164e0e3c9138f1711ca3d7405c8917243a477c0bb8efb180648bc9198c8b259e16d471c8f7508e241fc6228eb7199641ec7a38f411e2a4ed4888922d275211dc76f8ee50d2e3d5c763924719a60dcc70f84ab0a4a457469a8d3f1c4624ec8734ccb99963eda732ce651e823c549fb8fc7182e311c76c8ac51a01399671c94ef19f2145477a8e6526f53f1e83d91a9275211dc76f93b52466322c60b8f471dca1a5c7ab8ec7245a34c4a608beb13c63f1c75c934725163a4c49d8d932a0d3b6660b8da317e62fc48c48d8d1db233628cecfe71e8e4c4475f8c171e823c54593838f244e3c5c4728917243a05dc8ce91df1df6300c91793a908ee3b7c9da923319164b3c2da8bd729da38e47ba813908e241fc6228eb719963edc6698373004645747118c270339332e6fb851519f237a46f28b6d2a4e4abc3fe90ff1eb1399683d8df71e8e4ea423b8edf1dca1a5c7ab8ec71e8248b42da8d931b3a367c7db8b6d2562470c98354ed871e489c7a08f15182e311c5a7907ea7ef41ec7a38f411e2a305c6d193a908ee3b7c77286971eae3b1c91685b5251e4f2c9468d891b0a34c40a481d9027253bc71c8c4720fe2b148c48bf52041300e83d8b271e8e3d0478a8c17275211dc76f8ee50d2e3d5c763922d259e16c478b8729158a1a8c91391df068e300c8af8d31054a03949fb4c03a0f6477c7a38f411e2a305c9d484771dbe3b9434b8f571d8e48b49678c031a6235741528d891b0e4a348328139182253b28afc32f27954c4683d93a908ee3b7c9da92331916384c77286971e8e3d0491685b519e64c441ba865b1d363a8c72a91c322be458473291651a5e5134665949d276a4c441ba8e550cb6458473293a908ee3b7c9198cf31916534c9d484771dbe4ed491990f70c1a3d1c91693110cb634bc75c83751d46457c72a8c8b1c2637b467390791bca49c430b90e4a9a728249968e14a93b527470a8a090cae15fc94950f7a0f63f9c7a38f41276a384c9888e9b06ea395491691c30cb6457c8b08e650b6a34bc9d484771dbe3b9434b8ea3289a332c7c182fb1c723ae433c82671cbe282c8f6923319e6322c77d88030cae383c70a80b9140a43dc8768e1f29a648e44058eb71f6e4c846d48c4b11f2519c86554d39c3e4ed488893a908ee34fc6f68daf19ae339c950894b1cad519e755882099973f9c9d484771dbe48cc6798c8b1e8e3beca778ccb20f64ea423b8edf246633cc64591111e8e3b9434b8f571d8e3d0491693bf26ba3bd48ef80b7293a3d74a338e15117a534c32b4ccba45e145495788031bee37e46f6549d99164cb2988d07b1fce4ea423b8edf276a48cc6798c8b1c26305c8888f471dca1a5c7ab8ec71df63d049169311245e4efca4e907b1e8e322c91693a908ee3b7c77286971eae3b1c9ed93910e822e5c872549d9a4e4d74a4e94ef199604e47108725251a51dc69f91df28ce186405b8fae999741ec7a3922d275211dc76f8ee50d2e3d5c763935d26923d049df8c170b6a53bc09c928d122e477c90e80b71996367ca268fb72a521ff2665d07b1e8e53bc9d484771dbe48cc6798e1322223b9434b8f571d8e3d0491685b519963f9c6798f471df63d042da91611cca54a440186571f6e385439693791c4e339c80690ca999717b46658e1f158e1cb430c93471f6e34fca568df518e9332e88893a908ee332c9bc8f5d28ce386aa4ecf41277e16d47c182fb1db652b47db8d9f251e527490e8916a93b3d042da8f831c720bec76d8e27295a3edc396949c99973d042da8e27295a3edc1b98d1aa76b41ec7a3922d1a6e3a24a689580a6233d1c7a093a908ee3b7c91993f1191633cc7c18fb121fa37a428a87c326f63d6467292ae9e2f2d3c60550799fce41ec7a3922d275211dc76f8ee50d2e3d5c2da8f411f6e367c9908e811e763b1c65a8efb185a3adc751948d1d2600fc22084df235205dc2b7891723be47248c99183243a348481d8d811afe395c852844f186e1e0c7808ebf238641ec9d484771dbe48cc38b8e1f19ee44447a38ee50d2e3d5c763922d20f20bec76d865b1416494c78b8dfb27a63e4283cd07b1e8e48b49d484771dbe3b9434b8f571d8e4f6c70f8f41209e4b3c7c18f4b18b237dc8ae8ea117fe1e2c59891a1200a4d1c5e284a5228602a419d9296a38741ec64b8c9523854f4e69f8b3106764d1a72bd07b0b6a3d047db93a908ee3b7c77286972642367c80d8573291a477c8d48e92994723c490b914aa4f73a6c7e453a99e8e4b3c98a51af92ae49fa9a0d24722ea45cc69a9587268132d65ec8bdf1a61536e67d937b1f0e536c76950639c7e30b483154fda0f63b92aa7cdb7196232b49045045a00a4f6c9a28e42a0bb42dc2b88f652289390e63e93b31c8540ae75f91711c7e467a77bcc951d933b249ed5561a0f63ceca2c9560a6f7) (ReplayFast.packedGroup 6 0x46ce6468c9122d932e68c98d9b259e00fc26f90a51b02369c8298f749ccb3c4c7a3922d1f364d2475c8ddf198a4ed49d484771dbe002c3f48b9107fa3cd474d8d5f1cca320c6608cb9236632346478c9122da3c2c85d8e1f120a3c049bd907b1b2a4ea423b8edf1dca1a5c7a38f410b6a37cc6fb8ce51f6e38e4a469271089e3a4c4e884df1b3642145149227203a43e475f4e6580161fa46ef8cc5275211dc76f93b5246639946468c9121fe543c6df8cf722da33a4988550f9e8e4dea8e4cc451b5241fc852921d01453e261468deca62347e440150ff9bbe2e446af8e65191a323c85d8c910fd245940058f35198a4ea423b8edf276a48cc6de916d1a0a1224949837d1fde3d6467290fe9ccb41ec0058f47245a33149d484771dbe4ed49198db3190e3d649bd4f9ba0f64e443f48f9aa89b41ec7f393a908ee3b7c9da92331e8e48b477286971eae513475183751cca3cd433c87fd27224c447808c1722223b1c65a8efb1f121e2c5988c03268e500c8e4950f1b3a522c7ae856f122e485496f8e1f1d4e41ec7f38e1f291605dc60b8f47245a4ea423b8edf1dca1a5c7ab8ec7248e443477d904f13c652f40ab93c3220e07f49ce91a31ade388c2a68d3f245e183485a4ea79a6235ac5e28ea72066461c8368e2101a648bc22c90b4a5bf41eca018f47245a4ea423b8edf1dca1a5c7ab8ec7196a491c886904f25be403c6b68d6b220e07f46984f89a0f64ea423b8edf276a48cc7a3922d1dca1a5c7ab944d1d460dd473284ed1e6a254c3fe939126223c0460b91111d8e3d042da8f89275211dc76f93b524665134734801329ad3e2660194031f12500c9d484771dbe4ed4919944d1d460dd473284ed26223c0468191111e8216d4a458917242a42b49d484771dbe4ed4919944d1d460dd47329403291644449888f01122e48547c88d03275211dc76f92331e8e0c7c7de937a9f2334fc19d8d6f25bd42b67db90ad1e8e35bc96f8e1f1f224dea856cd3f063e198c8564f89a68e378c7c48d3f20be387c3b18fb71b3e36ac9478917243a406a82fcf471f224deaa87cf47275211dc76f944d1d460dd49da93111e02340c919950f0176417c75f550f91fe4724a018d50a39341eca0193a908ee3b7c9da92331e8e48b477286971eae513475183751cca3b1c40d91c9279634c45e2950e986b41eca018c171e8e4ea423b8edf1dca1a5c7ab8ec7245a47648ef8f7727962f146984fbd99ee37ec9274e57a0f63d1c91693a908ee3b7c77286971eae3b1c923934722ea349aa26d07b275211dc76f93b5246651341ba8e6526223c04681948d1e8e3b9434b8f571d8e48b472b8c97192a2fac6939391222e34c47228b97248a362c75c8c031d26365c22091a9071e15bc83d8fe71ffa2f14a0193b5275211dc76f93111e02305c6d192331e8e48b477286971eae3b1c65a9247221a3bec7a0904f0b6a434c4788649220e35e46b88d6920423ef461a8c651d6e4e6c71c4e57a0f64d2475c944d276a4ea423b8edf26223c04681923322223d1c77286971eae3b1c7a0922d0b6a4dec67b8717249e36546e58df31bf6395c93993d31f6d4e6e6fb8f2ca89b4ea423b8edf276a48cc9888f011a0639546c59157280641ec9d484771dbe4ed491993111e023d1c9bd87171a0639546c59157245a470ca468c1722223b9434b944d178a2f5c719939b1d723a4c83c8d972b2637946f99483071e49cc7968ffd166203bc869917311fe35ac75390951eba31cc836544da0f64ea423b8edf276a48cc9888f011a0639546c591571e8e48b48e1948d1dca1a5c7ab8ec7248e34c49a48eb9289a3a4c83c8177122e37948c9921524e6407c5988d34a80741ec7a393a908ee3b7c77286971eae3b1c9168519094a34c26c5c78b1916422430b8e98a2af41ec7a3922d23864ea423b8edf1dca1a5c7ab8ec72089340e7a393f7805e4dea988d07b182e4ea423b8edf276a48cc7a3922d1dca1a5c7ab8ec72622300c9fb8d3129821464a26838f1ffa4f0c1e58ebf233a3f9c83d8e1326223d1c77d8c03245a4ea423b8edf1dca1a5c7ab8ec727ee34c428c8c17276a48cca60944d071e3ff49e1895d245e0f2c75f911106a23d74a3b83751d4646fc5058ee11a063d1ca568de524e636d480a937a9a0741e475c519d87ba4deaa26d07b0a324ea423b8edf1dca1a5c7a38f410b6a510c9e58f151cca3afc1ba8ea328994fde83d8f47245a4ea423b8edf1dca1a5c7ab8ec7196a4c446018c17276a44447a08bc5094a4fdc9a48eb9233a564c7498d0322ae2d5c94f90d3266e3d745388ebf0dfa4a3499094ad288d340e83d8fe71e8e4ea423b8edf1dca1a5c9fb93491d724c4460184a5245a3d5c7638cb5182e4674ac98e93178a491c8868efb1e82413c96785b5220e192486987ab10362d5c6818d8b1586500a6c5cfb72682376ca8793bf1e2a48bc75f837d2ae64dea8abcd71094a2f147a0918322ae362c8c3950f18c24efc94b550f96ae1eac60b8da3259e4a3c94694952a1d467683d838f1ffa15bc5e28f47245a4ea423b8edf1dca1a5c7ab8ec7248e4434827919ca7ef41ec9888c03094a2f1460b93a908ee3b7c9da92331e8e48b477286971eae3b1c65a9247221a413c9c8865b1cca4fdc1c7856f1ffa46729fbd07b1e8e4ea423b8edf1dca1a5c9168d271c8a491475c95931d26))) (q (q (ReplayFast.packedGroup 6 0x4b0c02790ba997337e44e292bc9f3b3d1ca77944d1df63d042da8c4908e23e74a5e8fb70d9e41fc051921d208648bc65c9337243e3d1ca7785b51e8252f47db8cb91df6410c917944d189211c4367907f014648747ce93a908ee3b7c772869723422f5c1b991c9214a3adc6d58cf51a7e27146c68c0d1d2642946ca92bd0fd24f326c6cf47245a3ae49228e331c8a349a8d0d4ef0b6a3d04a5e8fb72086513462484710d9e41fc39493a908ee3b7c77286971eae3b1c82792cf1ef2468456c83731b19487e88893b4a66f334c5d8d44d18923d1ca7784710d9e41fc3518729275211dc76f8ee5245a561c5d8944d189253bc23886cf20fe2b149d484771dbe4cdc78093b4976342846068fb920c23c0475c8d59176212ac2928dd7200a566469f893b243e34bc0e05337a89a3d1c9d484771df6149469f8df9138a476475b8cf5257a1fa4a6151d99b5208147554bb1a89a219c5d891d9178e3eec93385e7266d561e7a3922d2222558265cd44d189211c4367907f0146487465c87289b1b384ca7786cf289a312483f80a3243a486c90a92271a36429481a915b1b5612745ff8bfd21d6435a821d44d189253bc23885b51e8252f47db86cf20fe1ca49d484771dbe3b9434b8f571d8e413c9679043289a1b24a7785b51e8252f47db86cf189211c483f80a3243a36349138347158a1ca47ce93a908ee3b7c6118bcd1606561c75c8e81181a362c6ee911118e2461c1b98cd306d61cb468e8f011c16340c8c687e91fd9561e5eb8f47245a49147198e452b0d410e7bc91a115b21c7c1b98d1c98e340d45f78c711a2936366c68373214952f67a394ef289a31247ce8de51be248b49d484771dbe3b9434b8f571d8e491c886904f297a53bca268c491f3a3c2c6f88f4729de48b46f28f8d213652948889560a97b43fca5e909b213a387c46890432ac232d48888f01220e41b44338585200e3e8c6a34ea7a09e4b3c08e8ea6a08737c487f94bd2136387ca77944d18924ea423b8edf276a3c0443385e7200e028c90c9042a97b001c7b285ed1e8e4ea423b8edf245a34bc75c94c318193a9e05091a09f1b37949d484771dbe3d1c91687fb000e17b479a8f651a5e3ae46068e6b084e4a02a52d44d18924ea423b8f471df6387c2af86630f3648bc69f906d0b7a1b24a1b855d022e489ca524f0b9e8e3c2a99bd1d9289a2f2c82792cf292e4cdc8d08bef23c13c4e6f38df12136001c7b28f129f3b04e47ce531fa0f64c7a8e6d07b23994b9e83d92e6a93f41eca4f553fa0f654fa830d07b20c1303683d8c0cab2341ecac854d1a0f65342a07d07b281d51e683d9478a72341ec9c850b1a0f642c27f3cf8d1fcd47de83d91f6a0d741ec835505ba0f6416a917d22f1fcd4c9e9938fe69dcb41ec772516fa0f645ba905d07b2415338683d8ce0a22f41ec88b4eb79d6e3f9a6d9d07b1b65419e83d9066a2cf41ec8b352dfa0f630ac61292d920b54d9e83d93669b1741ec79d50a1a0f63fea791cf231fcd543e75c8d27269139760e3927ea24b4ae48b64f0b8f964dea667cf4712da4dea69dc9d31a754f6e32d93789eeb245c90e8177259e367c68d90cb1b4e0dcc7ba4fa3a39e01aa732cab324a5568e67c87172b4546367f38f4729de4ea423b8efb231a36546d58da91a7e3adc5598cf524a546368c690a515fe2f4a70bc7831f6d513683d93a908ee3b7c7a3922d289a385c60690611d7233a669393489c2f41ec70b8f471e8233a47c185ab1cca395c662944d275211dc76f93b524663b9434b8f571d8e48b49678ddd1f46002c3f48f35272249c49ed937b0d9a47346458f589c2f385c6678f471e8233a47c185ab0b6a38e47858e651cae4ea423b8edf276a48cc90e8ddd21fe340c7d18fb71e02002c6d08da709563a6c8658fc92249333e051907b1e8e3d046748f830b5616d471c8f0b1cca395ca2693a908ee3b7c9da923322223b9434b8f571d8e48b49678ddd21fe340c7d18fb71e02002c3f48fdf1d364e447e493db1d7e473462387c7191642349968cce9c2f3d1c7a08ce91f064ea423b8edf276a48cc60d8ebf1bba385a892c7c71d7d3a3e6df8e8e99d341ec9d484771dbe4ed49198cf91cca395c662944d1e8e3b9434b8f571d8e48b49678dbd1bba33a49bd8df7224a3d1c9da8e651cae3c2c9bd8ddd1b7a4ea423b8edf246633e4a7791111e8216d41ee90ff1a063afc7db8f0106e61b3c2558d1b1452489c78b83cb11ca300c7ae8c8b017239748725125a4e2523493986cd224a320c645950f20f632549c8911715f23cb46da51259eb2449492a90a1011a49848934ce9a0f637746de93a908ee3b7c9da923319f2399472b8cc5289a3d1c77286971eae3b1c91692cf0ffa3cd49c8800b27b64734645916b0b6e4a02785d3a908ee3b7c9da92331e8e3d047858e27276a3d1c9d484771dbe3d042da8ddd19d23afc59387831e023edc96d87e919aa4dea785cf831e1637dc9bd4f0b9e8e4dec83d93a908ee3b7c9da923319f2389c7328e57289a3d1c77286971eae3b1c7a0922d259e16d47858ebf164e1e0c7808fb71e5a1c5c66a8223249e1ff48e18d8b2a1d33a66798c8eaa1f4f6c8e64f0b9bba33e47858d1125013c2e785800a9a2323342138d1121f1335667b8df319a943fe7a38b6d26f53c2e6798e9b1f61323e17d92db1f2a43e2747c7e91d1e) (ReplayFast.packedGroup 6 0x46a460b8f471dca1a5c7ab8ec71e8248b462c8f8319b23d1c7a08c591f064ed4888922d275211dc76f8ee50d2e3d5c7638cb521fe46a46409247289a413c96786f109ca462c69f906f101651fc69a4cd9a312362466c92c913c64dbc5618fab1b1a4d22a5ece39297a36748ab93409c6718fc9465559a1fe37948abd1510ff6001c79a940522ad3c5e7a38f411e2e51346248c17275211dc76f8efb0b6a556471387831f6e30b45a78eb71fba37cc0e78e331e024ed2aaace751c6539368278f47245a4ea423b8edf1dca1a5c7ab8ec7248e443465a9107182e3d04a268bc7039e500c3248e4d18925552726c81b1eed39d69d484771e8251342da8d951bea37c469f8e3909ca4622a4fd3a908ee3b7c7198f01276938ce6f2855f21361fec0038f3522ae1e2c9395559a89a312460b8b4f20fd320660b8f471e8251345628c811d7e312478a95591c4e2d3c83f55598ade3d1c7a08c811d7e3c545628f172ab248b49d484771dbe3b9434b8f571d8e491c7198beb20de4f2c28c8d35275211dc76f8f47245a527c78093a908ee3b7c77286971eae3b1c8228b311cea501472690e29c673d1c9d484771dbe3b9434b8f571d8e5564916936ea2a30df47a3909b1be64dea640cf47275211dc76f8ee50d2e3d5c76395590ade48b4640906f26dd2fa684d855f245d32067a38efb19022fa491793a908ee3b7c77286971eae55642b78c17245a45444f18c5d17de4f728a8cf47275211dc76f8ee50d2e3d5c763922d1a612fa69d484771dbe3b9434b8f571d8e55647bc856f182e3d04a26904f259e4efc8af928f251a2fa46c4813922a13206aac856f1e8e4ea423b8edf1dca1a5c7ab8ec71df63d049168c812ab2500c7a393a908ee3b7c77286971eae19542b78c17245a389402d89e318ba37949ee8e3326f5320691793bf22be34c262ecf410b6a3edc9909540aab315bc7a393a908ee3b7c77286971eae3b1c77d8f41245a55649908f15277e3afc91794ad18ba564c56184a526f637cc6f28c81260e405464b8c95268531767a38f412ab24c8478a8ebf1df64efc9178c1718ba2b0c2528de5266e3e0c9bd8de5295a3204ac64c5d9e8e3d049908f151d7e3bec9df922f18ba36749bd8c81202a395a62ecf471e824c8478a8ebf1df64efc9178e2f289a1ac4436856f1b4641f47a588510de231746f291411ad6395c1be82fb19ba4dea8a0cf47289a2f3477d914122862f4c8ea8d7b1d6e55cc7a393a908ee3b7c77286971eae3b1c9168e1f06fa3f049a04c8199de52b43fd8e9b1f6138ce1be957297df379c1be8f472ae64deaaaccac50ade368c7a393a908ee3b7c77286971eae3b1c77d8f41245a16d48d49031245e556456184a517e62fbc7198ef529de3d2c71c8c81094a2b0c7a393a908ee3b7c77286971eae3b1c7a0922d0b6a3eac7db93412722300c80e8b9712763afc92e8fac99034d24822934719022f647a38efb289a369ca7b92c723ce35ec75b893b203a3afc7d683dd1aa532067db837d275211dc76f8ee50d2e43fc6404fab95864ea423b8edf1dca1a5c7d58eb91d2643fc0a18f47275211dc76f8ee50d2e3d5c763922d23923f441be93409f573d1c91692451c8a349a719c4a515862f5c7a38f41245a16d46cf8fb71c6616d47a38f411b3e3edc6c984a51586305c9d484771dbe3b9434b8f571d8e48b4a2694ef1be24cdc75f8c491f563c5c238907f1c4e4c1c90f8eb91d02362c8888f011eba52940ae909b234242f2719cf831b1a49147198e451a4d36367a393a908ee3b7c77286971eae3b1c9168eb91d2643fc0a18d8d0ff63cd48e49045280a4d1a6c6cf47275211dc76f8ee50d2e3d5c763922d1fa20df49a051c9992a325c6d987faa343484c512521f9e8e48b49228e451a4d4cde6f88f47275211dc76f8ee50d2e3d5c763922d295a4c1c64b8c9526860df484d8db30ff5556660b8f41289a16d4947928d2ab204e4a778e38a06351349678b03054a40c278bcf41289a219c5938f151e2d46166f29386a447378496d4bb1a1fa3a6c33c90b69ba70f747d855999eca54caac5cc1b2b1536a6a038f471df630b475b8df719ea36a4acc8dd31d7d56667a38efb0e5a48bca03844f1c2651346248c1b2b32367c6cd8bb09ba73d1c77d872d245e14949d48477276a444469f89c5004612ac70f8edf1dca1a5c7ab8ec7245a4ac48e18dd3268d36a6a038f471df630b475b8cf51bee37a422790612a1e377474794c2a34b24b48d251d9989a4762acccf471f3a3afcacc8cf129de37a4a26922d275211dc76f8ee50d2e3d5c7639247221a3bec8278cb51b52476475b866b06e637dc9118f471df651347ce8ebf2b3236a48ec8eb71bee53bc6788de9230a15cc8ef90d12a1e37747479048a447441c49684452446245c868950f1bba3a3ca6150619c5e3d0486893211ee9543e9d484771dbe3d1c9168c0d20c2543a8c2d44d0bce2f2ca7792c31b1e46126d4d3b522223d1c9d4847719e253bc77d8821258636ac6d48d3f1d6e0dcc1ee8d1b14e648bc65c865b1f614b0e8658c67210956667a38f9d1d7e3d1c77d872d245e008c29284ab1c3e33c491693a908ee374cacc8d8b222234fc4e28cb9103e3d1c77d872d245e387c85b4dd39b7a33c46f18dd322224ed26e9cde9275211dc69f906d1bf2271465c8db925624acc0e08dd31922)) (q (ReplayFast.packedGroup 6 0x3794ab9548f98ba52b47a09321277e32047bc944d209e4b3c2da8e210ebe25045818e39231e462c678952902721c7c8af832f291e196c2f681771c3e3f447168d1d1c5243e262ecf4126424efc6408f79289a413c96785b51f6e31748ef8c912316278ca88875f231e1c7c9555511a6423d049df85b51f6e3de462e89e323be3204a88871f255719ac1b9915caa233d04a2692cf29de54448c74c919e8e3d0499093bf1ef231748ef85b51f6e32049d484771dbe3b9434b8f571d8e48b4a2692cf179a2c0c1529557230e363c6bb8d6b29ee4d04ab08e39231e44446f48cf11b5234fc7808df91422333c5988dbd1bc649cc3fe8f35272245b44a98c91255642e48b489330336320c99853219ef23d1c77d8f41245e4c847a08f151e2d4c8675f932119023d1c77d922f1e462fbc6f28f9ea6434c848f04bef9e8e4ea423b8edf1dca1a5c7ab8ec7245a51341be880b2ac24d048888ac32aae34fa791cf471df648bc6408f79275211dc76f8ee50d2e3d5c7a0922d289a413c967918b1e464c8478a8ebf17de45fc726947927ba41bca0e838e9c9b3d1c7a093211e2a3afca5685b51c9a3d1c7a093211e2a3afca568c591f06533417d90fa9c9b38e46f88de521361fec74d8e4c9e473de47a38efb245e47849d4904f1ef23204967918b1e463d1c78b8ebf17de51e46f28f471e2e3e7c75f517f9e8e3d049908f151d7e2fbc4f18c8122fe46047bc922d275211dc76f8ee50d2e3d5c7639247221a3beca26904f259e55848838de5268244441b4906f139207f40bb91a318d63d2c8c78e23190246049d48c0728f1388e71195731bea3adc69f8b931ade4c8aa3cc4771dbe387c2af880b12963c047908d3f20da51e46b7898f1b3a41bc4e495369f3f3d1cab9937a9e473c8c8278f7919024b3c8c5944d1f3e5564a26838f283a395aaacd04f1ef23204967918b1e8e3c5c75f93a908ee3b7c77286971eae48b48378bef27b9395eaac8e569e473d1c78b8ebf295a413c7bc8c81259e462c91693a908ee3b7c77286971eae3b1c923910d2ac2441c6f28f231bca3d1c916956122223c5c75f94ad19023d04a2685b50abe4a442af8de5295a4e22948cf831c72313c73a909b0ff63a6ca014f239e023c8c9c48e1f06fa4d04837939925213c8e6f28f47245a55848888f171d7e32048c08f41289a16d47c18e39189e39d46038e229f3f278c60b8bc7058614649d38f9f2519301e7a3922d2ac244449d484771dbe3b9434b8f571d8e513470f837d10164d0469f8d6f1f09388ea56909b0ff63a6c17d90fa9ef34ea423b8edf1dca1a5c7ab8ec717b23de28f0c5b51e823edc640944d259e31740bb838f122e477c8c89215243648748f08c4f231e04e4335837322ba388c2da8f471e8251346278e391df63204967918f0cd604e4603922f1e2e3afc60b922d275211dc76f8ee50d2e3d5c7639247221a413c7918c81259e463c1b9866b027236a46cf8c17093a2ffc6008bfd047230ec83090a5206a36ac87590d69e47462c79185b51e8e3d04a268c4f1c723bec6268eb71bee30446b893a908ee555428a89c51ad24d349da4f23aac2441c88884451e4608e47268dfd15e2196c1338f5d22c2397c37e8e32a3c331748ef85b51e8e3d047db8efb245e3c5c75f8c81289a47849898bd7122e48546cf8f471df648bc78b8ebf1902460c91693a908ee3b7c77286971eae3b1c923910d209e3144a038da919e2464c94c95351902559ca265535aac2441c7808ccf1f620dd47518bbd1a6a27240fe8d6f0676424a8c9cda913c62fac0bb919323be0e3c7a38efb245e3c5c75f8c8122fa45ec91693a908ee3b7c77286971eae3b1c923910d289a413ca9a866b06e6457441c8bff17fa3c448809447179648ac7fe82a9297e01faa23d561220e4d24888844507ba3ae47ae8d21288e3a4aa9acf4726f54c4ea778f4b262654d47108c35089e47647ba8eb71c3e33bc17d8bb0986b38849da93a908ee3b7c8888f011a7e11ac61a51e198ba16d47a38f411f6e3bec9178f171d7e32048bf9181289a413c967918b23c2501c6d49155297a36546fb8eb71b462e4c9358d731c3152f68aa8f471e2e3afca03944d179a477caaa85151e8e3c5c75f940702723204726865b26f6501c678917d22f6513482783dd0cd60dcc929915d1c1e12a442382651e2147867a0944d259e53bc8c786f1262538ce6449068986b333ca018e9b0cf242daa01c2fb21f5511e37e9446a2033c64a264f67a2fe46047b38e198b7238648804e4d99e2374c726555599e24af432d8dd31c9b3d1c9bd51559e8e3c5c75f9407289a222c6d48da399e24ea423b8edf276a44447808d3f199e32e432d8fb098bb16d47a08fb71b3e320460b944d209e4b3c62e90d1251e278c8c7918b189e369c5f991889e2f320460b93a908ee3b7c77286971eae3b1c7a0944d209e4b3c2da8c491e2e1a8c91391df1b463edc62e90d113c6463c6d391550de23de48c54da39e2e1a8c8ef944d1892320460b8da31c9a35e45e590212aaa073ca018e3318695556a268bcb276a444487f93a908ee3b7caaa8f010bce556472b8d6d23c139369da911121fe3794a268c4919023d1c9d484771dbe3b9434b8f571d8e3d0491685b51c9a55547808b27297a4ed49d484771dbe3204a268c49222243fc72695551e022c9c78b86a323be) (ReplayFast.packedGroup 6 0x38e47ce8d891b26361ca6187e92b0e3e3465c8d3f1ece2e4c75b92279bee3a3a910cda723113e367a38cf526f5431e7a38efb239e48bca0394c31cb6289485b5407a642543a76ad3a908ee3b7c7138b271daa426a96ccf471df6473c9179321275211dc76f8f410b6a4b64a0386cf1f6e37c48638e27164e3794a7d90a11e02157c7c6909aa18f16d47a38f4125b21b3c7db8c69280e3bec8e7922f1836513462490c710ce3aa4051921924423d2c8a850c7a5b216d47a38f410d9e3edc77d91cf245e4c8472b8c7f2a1d53ee6f28df1275211dc76f8f47245a31fc84d855f1e0255828a8d44d10ce306c7ce8d931be23d1c91693a908ee3b7c77286971eae3b1c87f91512136202cab09341222253ec69f4f4ba80e306c7ce8d931e954886990950e9caf43fca038c1b1f3a364c6f893a908ee3b7c7a3922d2136157c780956098ff001c7b291449e97001c7b29048a5b34b649678f47231e3d047a58efb239e48bc9908c2d18fe3ada8c5cf65244531fe2da8f410f8e3edc6f98de521fe4ea423b8edf1e8e48b4ab0950f1e02488c2af8c7ea6bf157c405935ea5b316d47a38f41259e463c3e38fb718c23d2c77d91cf245e306ca268867164e2d3c7e78729014648646f292d8980f37cc7078c0721fe45227bccf791e8e48b49d484771dbe3b9434b8f571d8e491c886944d209e4b3c5e68bcb178e462c8838e5703fa0da4496844524414b668be917b230251348278f19234a4b6478886911a6546969908f791e8e48b49d484771dbe3b9434b8f571d8e491c8868efb289a413c10285e71d6e441c6038df32a1e469491190ff1c5a2e4477090c6a39f4b3c8e785bd085e463a8e7d44d0d92306c6248f791e82413c96785b5239e1d7c5818e39231e462ca1b847115b21c7c351922722b60d1c90d8b271f3a30146d493210dce381c86e521b9836513436491cf259e1d7c8c7904f1ef22c0c8c58471189250dc38f922715b2456c1a385b51e8238e490d811d212e30e48278f79259e5134581918b023a306c364875f231e11c462494370e52028c90c91911b0a360c3bf902111e240b261ccc392085486e60d944d0d92413c7bc92cf239e2c0c8c58c491e8e1d7c8c794370d4611c439480a32432464438f922715b2456c7168347243616d47a08e390aba4c8491693a908ee3b7c77286971eae3b1c92393b522223c0469f8df92a1e34d46ef8a1117d63e746c28d8320423fd42da8f41289a473c3af8e39259e463c3648c49286e15749d484771a7e4c84a8780a3243a21dc86c8a111e163c4a86cccd31f6d3fd6478944d0d92306c7fa9097030243643c18adf1f393fd607b822b1fe9301608e8ac7212d2fae9908f410b6a389c3c18fb71f1a431a8c8d19115b22fac9908f791e8e48b49d484771dbe3b9434b8f571d8e491c886944d209e30145e5851d2ac2441ca87934906d23ae411c8bb717762df48168e931d4e21dc9699341181e370a8e7d44d0d92312496791cf231e50dc91383470d4616d47a08e3922fa45ec8bc8c1b1ef2413c6168bf923162f34aab944d209e3de49678bf923162f3461186c91892473c8c794370d4616d47a08e3918364c84050956923ca413c7bc92cf17f2462ca268bcd0d9231248e7918f286e1ca4238917d22f6466c6018c41117a052468e4c039e223c64154519ba09e3de49678bf923160284a2686c91892473c8c79437244e1ca48cd8c1b08e21a8c2da8f411c7245ec9908c031e2222f46a1863f22b60dcc3738c391f3a381c86e4c03a89a3124364917d209e3de49678bf923162f3478c82a8a3cb47946c28c031c2e410aaabd55720ca34546c38d71117a410c7888b27253616525fcd44d0d92312496791cf231e50dc91383470e52466c8c8847122fa45ec60d904f15b21c7c68a915b17f2310c6208d4304723c4478c8c050551473ea2686c9183631245a78fdd244e0d1c8e78faf1c3e51343648c49183646245a78fdd244e0d1c2da8f471e82369c7db8d9518b23e0c990922d27523ebc9df83d32ac2543c8888e4720d94efea2686c91892306c8c48dad169e3f7491383470146486c3948daf1b4e45ec82793bf1f5e466c7bc94f906560e8468a8ea721b14efe7888f19277d473e60d944d1892462496786c9169e3f748e785b51e82369c7db8d8f26423de4827918b179a450c050956918073d1c9d484771dbe3b9434b8f571d8e48b49a0950f180643fca618e4928093ebe7d78bfd211d4efe8be917905524b645e5929aa6433d1c7a0944d182e4c849df9031071e5444a478c5d295a3d1c7a09321277e32047bc93a908ee3b7c77286971eae3b1c916944d209e4b3c2da91df230e477c05b8917242a523c62e94ad1e8e3d0499093bf190245f48bd8efb289a413c967832f29ee4c8419789e3016e523c62e94ad1e824efca0393690e3e33c470f866b22ba38b47e887fb1d363ec2a7bd18f29ee36246c78d951b5a3adc6778f0d06562ffc78892ab18ba4c847a393a908ee3b7c77286971eae3b1c916944d097e15348498c912ac233249a052ab9f5e387c9558e0f1bca4522955cf1925b13c36a478f4126424efc7868e1f1921461e8c58bcd054a461caab8d8f1ad653dc9a095611bca38e48888cf11be234fc0b5909b0ff63a6c7d85511a44e3afc5a791d0a0633d0499093bf19023de482792cf22be40c48c54c9198ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2349294bfb97f64a3a5d6cde702d6426a5fdcbfb251540968128baca48b49147228ce8a8bb0af4a2e4f5399c63a3a9c5cbc705863eea837d44d163e41ba768ccf70fe62e5c1118ed11f924c848db4f25a33e3c949c58f531c795166a268b1f182e3674561913f18c24a3a9fdcddb028642726f7d2950ec605ac6f7505386e610243bb803f1b36414c6c090a4a0d7325c64a906a9f9f325c64a8db2a7532d3c60d93a913463f3a643cc87190645aa93fc7fb1d36418c67785c31f613d867b08f409dab3b7c23b8ed5278e0984a4f85ab24fe396c51290bc9a9b38bc5ee8be31a9a48ec19d8d34a80f16ac93f4ed59dbe3b5423b52d99bba39ac21392809dab418c67a8df71bba331474790489f9f419c7e7905a9927324c64690c4a93f3b7c23b8f412752387c1dc894b0a520ab42cf8f051a9a418c98a8ed3293e31647a793c720563b549d484091e82353498a8ed31b5631fc7a7902b19de353c7b183dd25b23184a0392ad1d8e353c6d09340a80f501c6b793fb1c1e51641ee8cef1b56102422790851c5a0bec87c865b04ce494c8dc8dcb1a2151668338fb928b23a0475c8d48a80f4ab47638d4f26814b666d593a90812353c80d8d931b363684688917305f6491487c8eb904ce3a4c05e91b8a93f3c1476f84771c3e3d046a6919f1a5a4e2ca4f83dd1cad3b5667783dd1bba323a63fcd9f0052406a72bccf51bee4a0c962865b1f614a0e67a93212505398673090f4a93f4ea420493c718b240ac7a08d4d262a3c947698cd31c7935366a68d6f271d3e0e9d493151a5a3d3c76952f39e824ea420483111a9e30a461292f31a724bec2278ec72012137c6cd94fb24a636546fd90850a4a3c12a7dce0f011a3c142928d28a64337dc28a92bcaa2f325c64a9516a9df33d412c92b1249e1454a77550f9a9e34948718d27263e02e468954ada0b61a5a9ebc5b10b7a302a9e3cf41278e4c5469693d71f0d418e831937a9f6f1f2c831937aab27513458f9592a217365c124910aa89b3d1ca268ebf1f6e52b47a0950f1d364c8468f94fb1f05543e990800b1f6e37948245321a642543aa7dcf47289a3afc7db8de5295a323c677937aa39f33bc87c4ccf91ba178c69053b5a10a31047944fb78b6a3d1c7a08fb7276a513475f93212a1e3d047c18ddd199e33bc1ee8c8e999f3d1c9bd4e499bba4b6c72493869b5337746778c8ea9df27146f75365a4ae494c005865b26c938e692a8a0aa76b4ed471c8f47289a3afca778da9275211dc76f8f01199e473c68f83751eca412271cd3211bba543a8e7d3212a1d51367a0944d0b6a31248e78ac51c7253bca7d8f471c7253bc8e78ac5289a31249d484771dbe3bec6f88de5293e401c3648867245e395c78089dd0abe426c9908c7f2a1d395e7a38efb289a38e4a778c49239e2b14a4f90070d9248bc43393211cae4282a7dcfb70f06562aa4fce391bca37c47a394ef1df6527c2de922f29f63b549da549f964e389c71c8df11e8e53bc23891cf158a306ca268c491df63f748e881cf293e48baa7dd32118fe543a71cd1cf158a306ca268f471df63d042da8e3929f61f1c3c192d8a9f73edca7d93b5275211dc8888f411f06473c5628c1b289a31249909407275211dc76f92191e023c2c2af8f47235a3d047c18a050abe484c51290bca35b4dec6f98de52135501e7ae89e910263aa46f29407000e543c7b29222a9f748bc3648b4f1fe1501e7a394071da94866a2691cf158a306c6248867164e2d3c75454079be64dea96cd1cf158a306ca268c49169e41fa8e7d44d18923d1c77d8f410b6a473c91792d9280e48647138b270f063edca7d8f831c7246b49da85b51e821e0c7db8b27289a31248888e7521fd486690c85b51e8e3d048be92cf231e48847db8efb239e48bc72b9406a35b13948d64e5798fe395a90cd2d9289a312460d92cf1e8e45f48c7847120fe028c90c85b51e8238e49108fb71df6473c91794071e9645428bed4070b6a3d1c7a092211f6e378477d91cf245e4b648be917b2302306ca268c49209e31647c191891b2a36bc6318dad1d6e2d3c83f87290146486487f88671ef2469467b8c070b2a3c443488d32a34b3d0462c8f83289a469425451899e8e3d0462c8f830b6a48847db8efb239e48bca0392d9289a31249d48477245a462471084e51f3a3aac102956126be44449118e7524393e76a268c4925b246247ce872909ca3d1c7a08c591f06501c2da92211f6e378477d91cf245e460475b8b4f1be6462c7108de1275211dca26886726be488c5c88e5b1dc228948288d0b1ea1462e8c591a51e8e3bec8e7922f0b6a3d049108fb701463de490c917d22f65134624904f1e321a9478886911a65462e2da8f471e8248847db8efb1d6e37cca268c4925b246242728e2118b23e0ca038de1239e48bc9d4847726be487496d50ff9bc24ea423b935f21fe426c8c58006a43b37845c88e5b1dc228948288d0b217d3e7696c8c1b289a31245a7907ea4434b64a268c4926763d1c77d91cf245e501c66292d91836513462493a908ee3d042da92211e8e3bec8e7922f280e306c7a085b51f3a3884a2684e5014648747a38efb239e48bc96c93a908ee431c70f8d1b2b0e34fc15680e120d93e7671c8f9d1b123884a268c49275211dc7a38efb29861fa4ac38f8d257a32e46fb8d3f1d6e0c947555221a442) (q (ReplayFast.packedGroup 6 0x3ae49168ed31f0e318467d8e3d14e64c9c7cc8cf11bd24bb47228cad196244bc6ac8d9b2b3648f472e959900161fa472d9209144a498c7d692651bba48b47698f8718c233ec71e8a73264e3e646788de91e8e10246598cad195e3e9473492711c4e45b46ca8d052586387c85b559b97ae5302897cf9918c233c467d8dd51f4a41cc8fa92a29dbb3abc6308f9919e2353c23b8edf195e3b746a784771dbe48cc75c922d1da6113ca608bd917b644ba76ececd1e015666acc8e5c9d9b37747358e691f493abe7578ecd1c4e4c6c8508d4f08ee3b7c9198fff1f72402c7cc92ed1d0a3b7489786251e013b3698d90a1222248b47698f8718c233ec71e8a73264e3e646788d4f08ee3b34acd931b2142353c23b8edf1d5e48cc9168ed318c23e646788de91e8e0c449768cad19623a146b9888b21023c047d883750cb639548e292630e821e2c871559b9a7e32e432d8fb09d9b3ae49a4512f9d72443c886922d1f0e318467d8e3d18d2319c7cc8f4725da32ac7218fad22ea514c40e9077925a11148a74caba45a3d1c411938b27422072757ceb9221e44349168ed31f0e318467d8e3d14e64c9c7cc8cf1195e14549a48eaf1916390c655931b245a42848888ed31f0e318467d8e3d14e64c9c7cc8cf11a9e11dc83b8e2726363ffc7dc92ed245a42848888f8718c233ec71e8f9919e23b4c7a384091a9e36ac8978571103e46f476692bd1b963744acd922d1da64bb46d08d9b174e551c6ac559ba586387c19d85b9174e41b41d190baa0ef34fc65c881f225d32ae7d883750cb63a8c95e8dcb24e13abe98d9349245a31847698f8719f638f453993270a2a3e647ff8fb919e237a47a38409196632b46578cb11d5e48248e28f8b0cf24abc1ba8d951b963ec471390f5216e32946558e1f20ee566c961512f9c4e4c6c8509111245a3b4c7c38c6119f638f453993271f323d1c0808d4f08ee3b7c87a90b702ba193c70f8f5d20da189478083510526351a630d22d1c823e1c6288e3d18c24c6c7cc8d4f08ee3b7c7a392ed1ffe32b46578cb1225e389c7ca912f1c4e3e649168e411f0e31446a48e3c9f2b42846068fb91d7235948878f9519e63ec41ba8ea324e2371c6f191c522ea2f3c6458e431d0a1c9c9dd4f95a45a35948888e271f323b4c7a388231a9e11dc76f8c7d18f232bc658923305f63e542278f0121f60dd475191bb1d321e2c721945b1eba55dc88c4f959d3643ea897d22d1c823b4c5b493271fc248b4720912f1e323e647c38c511c7a0bec7698b69264e4c6c6a784771dbe3ffc8508c0d1f72444475c8d652692154c7ca80731aca353c23b8caf196247f4abb86ab1eba1d047594f958f1219e47ca922d1f0e314471e8553195e32c4abb86c30b3648348b08a611c653e567ae8f951c8650c4ad290f4a35f46bc2a98e789fc348b47c38e4118a238f465fc5ab1f320bec63e8cdf18f2377496d8cbf00161fa45c883fd1cb633048b491f51efa289498485532abe46e4952d46f25493ace7218f95a45a3d1c411945aa25f48b47698b69264e3e1c6288e3d1b4e4c6c7cc8d4f08ee3b7c17d912f1a9e11dc76f8e81181a362c6ee93f11f2a4b6a897ceb9225e443c8868f99245a3e1c6288e3d05f63d1c4118d4f08ee3b7c6578cb10b56377475992db00163cd474d91fd1cd63f249f892351fc254fca6087412aee390c9f08f5ca25f428491993f106ea3a6c8dd8679214244447ff8fb9221e44349168f470812353c23b92ed195e32c474293490aa601cc89786ab1c5a1d0472190bd21ea2f1470f9433210a1c9c5d38f4d1f423da44d18d1720f6366c97194c1178a154c5ed8bd91e9a3e846c98d891ed204046a784771dbe32bc7fd8fa91ede002c6ac8f351d363cec93892f927e2389c7808c4f0de24e841619153103a298c4968d469ff741ec6cd8d9f1e9a3da44118d4f08ee3b7c7ff8fb91ff635648888b5922464b8c7b882db1d363f22891cf71126248cc90791230d86526a68bd01d1a2d4f865e2929e9f3348b47698cdb273e3e64a6d93e09f3348b4769939f1e8e268c7cc8fed243248b4769939f0f063d1c20489a3163e353c23b8edf1f0e3ffc6578cfb1c7a434423890a1181a3ee46058eb91aca334c8298e1f1ab2375c8258d0f1916390c9a487bb07964c9c780851528460b6c33c936d194a42d27ccd01d1c81412e6eb8cdf195e336c3fe885925f2412ca464feda43248b4769939f1e8e268c63e8cad18f232c4662933b1fda30546459209261244627f6d22d1da64e7c90c8fed22221e0c7a3840913463e1c6a7847725da4cec80e8b4f182a39046058cfb1c7a334c1b990531c3e3e647ff86971d723a4c6ee920505b61ef49514f99a21e443472187bb01764c9c7ae851526923e648ba8da126ed3fb66c58e811d723774902800b1fda071c9a452a39966337c65782bd254548669cf922d1da63d1c58f8d4f08ee3b7c7c38cb319be32bc90c8e4119f638f48688f0b189248cc6c590a10f06414c6ee8d59057a481416d87bd25453c2e9168f4713464cea951ceeb20ee032c95152059bba337c6578cdb1e6a48149388e6b209548669168f47134640726a4c2fb280e002c74d90faa9a3389c70f90caab03488c6f08b911dc2426a742d2ad1d8e4d5c7418fff221e3ee47424e89978e29948194d379a6e3a24a689580a8433d74a108f0099d3) (ReplayFast.packedGroup 6 0x2e443f48e811b1644447578ed31e8e10247c38fff0d2e3f8467d8cf1197238f49518d3f1d2636ac6cd8aff26c2347a8ded22d1da63d1c58f8f87237a434471e51bda45a4d547578fff0d2e3d1c58f91bd245a33ec7208ed31b3e4d547408d8b1d5e3d1c58f8d4f08ee3b7c97693f12466305c73d93e517f638848d88dd7245a3b4c67d8e411b4e46dc9938eaf1e8e102465785531efa101c23f927129a242fa8d8d23b1d0546f68d48e92a7e348b47698eaf1e8e2c7c60b95411c16375c8db93271f3233cc9168cfb1c824d547408d8b22223abc7698f471a9e11dc6598caf27e24f949f68e211a7e46f48d890f5216e43f42a9826b2b114fc69aa8e811b163e646a784771dbe31f463c93f106ea099c7be8c9ea37b3e646598caf0cf215c474d91bd21fa342477551b7a45a4d547408d8b1d5e3b4c7ff86971e8e2c7c6a784771dbe4bb465791b7246637649aa8e811b16353c23b8edf236e48cca3b91b726aa3a046c58d4f08ee3b7c9198f99280e002c74d8fcaa8ef51dca614dd9981a367c8d48d2323d2305c749923f24824a3c6ec85931c86322caa45477a45a3e1c71e8f9926aa3a046c591111d5e3b4c7a38d4f08ee3ffc34b800b17223a6ca3b8f5d117a05c495194eb1d254a8e8fa90731baa4a8a8dbd3551a9e11dc76f91b7181a37749168f471da650447208f9919e24d546a784771dbe46dc60692bd27063e1c67d8e3d1d02362c8888eaf1ffe1a5c63e8c79195e32c4824800b0fd22e448fe916920e647d43a081c725461aac7498e290dfa2bfc1a594ab22b14e0e6f48c7d18f2553c00594ff27054af69168f9926aa353c23b8edf236e30347c38f471da650447208cfb1c7a33c47408d8b22223abc2048fff0d2e4af48248dc91bf2364c6ea8d3f1d262bfc69d4df99bd232b46588df90e4a4ac495991c523de3cdc59b8ec09a7736ac69d52bd99623e649168f471da650447208cf1195a37a400592091d361fa47c38cfb1c7a4d547408d8b22223abc2048d4f08ee117495e8d1f1bf2389c69f89d318c146de9168f471da65044720922d1da6367c7578f47163e3e1c67d8ef51c79560e6cf8c1d251d4d5675c93552b0646dc75c8cbf298146de99391b71e6a32bc73591fd221e44349168ed31e8e0a1c9769349298251ec7cc922d1e8e208c6a78477195e32c460c8bc51086434c81981c71bfa23fc4ae86ab2a0a3c82a3dce431faa45d46d08d6b28f546de00594c2a8f70284a3d4cbf9f324d54ac18edd0016480c8ff8e9b1e6a47e47b283fd0fd233146568caf1962336c65f93552b064bb47228eb917ae48f40e3922d1f323b7400591fd1d363d941fe8b910fd233148878eaf1da63d1c2048d4f08ee32cc6568caf19624c243a08cc10d563ec417d8e27236e54cc8268f35195e3f52826d1751b7636848268d3f1bba3b348b68f211b2a432a65fccbf1cd646dc67895331cee48246f68e1524c63c64a7a53559d72443c8868eaf245a3b4c7a38b1f25da391460b8d9f251e2fec9aa923d26fe390c6f1893b0e823f62ac1ceb9221e44347cc922d1a9e11dc76f8f8725da337c85095831c86402c9199269264e3a149a48bc528661c9c8ba8de326c614547208c511c7a0bec2a980731f92282c1338e9b23ea3df48dc867925494d8e91691111e8e208c6a784771dbe32bc9b18f01253e3d740ae8e6128ed50ce75c910f221a560c72192ed245a402c8508d4f08ee3b7c9199269264e3a145e293491f3230648888f47104650cc86988ff1eba0574a3b8e9b0cf243d2934cf992142353c23b8edf201648cc6798eb9221e4434ac18e43245a3b4c9769269178a210c6559175183244449168f471046353c23b8edf21a640cc47f895d284149a674292ec9957210c9168f47050e36846b5947aa0173c64ac18fff1f72402c85092ed1d0a48b47cc8eb9221e44347218eaf1da6353c23b8edf1e8e32b46588bd9195639ec7808e410c4a37a46788fb106ea49a48e24e89983248b47a3882310863a22ac1d0a11d7248b4976958321423ae46a784771dbe4bb4722931b24663b6c9768bd71d093b6e91e94c1245a3e646788ed31a9e11dc76f8caf1db6389c2278f010f163a64734903e9db748b47c38cfb1c7a443c7578ed31e8e10246a784771dbe4bb476d878b12763c048ba84ab18c13b6e3a0910f25da3b6c7cc8cf122223abc9168ed31e8e10246a784771ad641349e88d3f264e37e44e292bd172e438a76dd1751bc63f62ac1ce412b062f5c74255839f3248b47c38c511c7a0bec7698da7221e3abc7a384091a9e11dc76f92ed1c8a32bc658923d29821d040398e7b0d5648cc4a38ec519e6560c73482671e023f5476d91751c4e3684865c4ab219531861b98d1aa6374bb498d8bd71d094c6e6458d0f172e4bb4722923d0e82439273dc6f127c9560e3c586252b0639ea9f2cda727c93abe9168eaf1d02362c888931b1a9e11dc76f8c0d1da63e1c6308cfb1c7a29cc9938c6918da319c7cc8cf11ffe1a5c7a384090eee337c657912f1d26366c6ee8ecd1f4a3c048fa8f0f089e4a1c01f914f207634847088691032636047008f5d20da4b0c22c8e1f21653b766ee90489d5f48b47698f8718c233ec71e8a73264e3e646788cdb1d723abc76e851526924f3ca61800b0fd2396c8fc91ff240632e45128ded21ea057470a8f191e893b7676e8d8b1d5e))) (q (q (ReplayFast.packedGroup 6 0x431479a8f99245a3d1c4d18b1f1f0e32c46ce928b1dea076471e925f19f64e7c7208c4720fd32c69168f47163e46a460b92491c4e43148fe8f351f32268c7c38d4f08ee3ffc34b92ed195e32c46f2925f13ba49d49cf9547298248b47a389a31046353c23b8edf26ce54641e58f00aa8f36dcaa38c8b1faa32b48ba8e41221e31446238eb91c7a41fc7408e930f5a38a44098d8b0d56521c8885547a18a47ec6a784771dbe3ffc34b8e431b6a44346b2910f1b163ae47808e931c8635946c591111ffe1a5c7ab8ec71a9e11dc2d888e5264e3d7482283c52a8e483c51294389b6f48b47a389a31b6d4dfe9168f47163e380c9bf948a98f3497c9cf4c7d9d064bb2ab8ccf31f6149268628f351f3232bc9534f41989248b47a389a3169e41fa6a6cd4d1e81364e7a08d9324914f669ec8f40981330247a04f559eaa3d02978d2f11e8132b68628cad196255c2a60d4c118fa3e646f090491cb631e488e90c1218a3f7c3a08c8b21c9430686090c523fa32c465781c70e821aac7149527264e3cd47cc922d1e8e268c6a784771dbe34ac92f92a7246a4e7c71385b125de302aa60d527264e3e646f090c51e6a48b47a389a31a9e11dc76f8caf24be4a9c97c939f1c4e306ca608d8b1e0216c49778db6a98348b47a388231aca3a047218eb90f7653045e28843206536de5a78c0aa5df48b47c385bd085e4bbaa93cf99245a378486090491cb628948628f351e8e268c6a784771dbe3e1c63e8c79195e549c6db8c15198248cc6c58d651c864474aaf925f254e4be475a939f1c4e48d471e83cb200d557eaaf90c499833e646f09049172241cc3f48db71982343c9b893550b56396c51291eb1eca0ff46628cb318fa32b463c911d28da154c85e880b129636ec942916d236a0a1419c91309b6f549c7cc8de12092396c8628c7d18f236dc88e946d2abd36de6588cad198a43149048db72a4f3e646f090491cb61fa466290c523fa3cd46598c7d195a31e46578cb12a4e33047cc8de120921fa463e8c79261245a2a93d209191644740e387410d56549c9368df1197245b47ea9264a18331f47cc8de120921fa463c916921824d246ac8f991bc241243f48b91198a43148fe8cb3195a32bc65881c70e823c64355954f19824c22aa7d52724da37c465c8dbb22d9430699390c12a9e4e7a936ce5b144a1fa48b28f9926e249b4686880b2179549e7cc9527235e4dc2aa7cf99218a3cd492f53499ab2431479a8caf1fa9430660d90c09ab34314aaf8d5926923564887910d1c863c647cc8de12092396c51287e9198a4314a60954f1d124c9c1be8eb526e2341c82e4d599f32431479a8d591e324cac6248e2b245a3ae47408d8b1f32378466290c51e6a3d1c4d18d4f08ee3b7c7c38caf19b6553c86f92f919f63c0471e8867200d356692f939ea1831b24860532ba18a3cd47cc8caf1c4e4a9a860cc49245a3d1c4d18f87286e38f467d8e41085e3fc461b908ca8db396c51287e91f320df485e855328d943167cc800b218a379c82490c11d72443c8868d4f08ee3b7c9958d5921823ae4887910d237a390c862893b1f32379c63e8c7922321d047ec4d599ab244449198cdf1f3243146f38c7d18f232bc49d8c8b1fae1d0488c4cdf9c863e648628de719be4c9c4fa831912a648b47a38d4f08ee31f463c91192982549469f8df502d642ea6acccdf264e48b47a38b1f1b16428465d8d58a37b530466f91bca657431416d8c7d18f2551c88c50c199be4c9c7ff8697245a3d1c58f8d4f08ee3b7c6068cbb1d26431416d8c7d18f2551c88c50c599be4c9c16d8d4f08ee3b7c97690c521823034a73932aa18b002c7cc90c51bc24122862d2ed1d72443c8ba90c51ffe3c6c8508fb922223abc6cc8d5925da443c8ba94c119be4c9c16d922d1e8e0a1c9768e451a9e2f5c050923d26da3804322906d16ca403a757d0c521423c6c75c94c119be4c9c7578d6b014248b47a3828702523f02757c7fb1f32353c23b8edf222234fc6fa8eaf1c3e2b1c78089dd21353abe9168f471ad602841439094a183002c7cc8de12091431666f9327245a3d1c58f8f3923d13c6e6f28f98a17736e485d83a31e3643142bf90c0a8cb0284a324cdf80163e6466f8de12091337e7cc87fb0f7a19e416d8cdf1d5e44a467d8df1224e379caa3837d20a251bc7af51279f3244a46f88cfb1bd23abc3fd87bd0cf20b6c6598cad19be449c6f28f98a24f449c930880b138a414485f864f194a4db47af51299d5e3e6491682db0db2353c23b8edf1e8e4bb47ff8c7d1c8244a42a9946926c2387c405855f1296347c8888daf1e0234fc9aa8073250a447c36187411eba48047dc9565248248b47a382871ffe1a5c6b792a315863f02951d4c1247e3ae472192a31d254906920903d26a548069168f4710464bb46b292011c864f847424d1f9b16480485053619d5e44a42a9867921794d4e9a98e42a5471a84ac95201a45a3a0475c8f47163e4dfc9aa92009b5f48b47a383111a9e11dc76f92ed22223c0469f8aa11f0a36bc9358d6f24813f866f88cf90a2a4aba757cc7d18f2446276ed22d1f0e08ec4b392eea6573e649168f47163e3e1c7ff86972b26305c79c8e93251a382c09c932b1c7946f67449326a6ab3e643d6932aa36f375499e4f99a45a3e648db932726aa353c23b8edf237a303476e800b1d36) (ReplayFast.packedGroup 6 0x4284ac14caf995e53ea5fdd0a117f541ae7cc906aa45b48b49d35541a142550283bd07728993f3e7cc8fcea71748b49c552bfa57e5132a32d465289951ce9169472a7af362c9eb5053a0a651326b2cd6524924ed2ac5cd8b2b153c966c58f24a35342848d44ef79f323bda7cdcf991f3544468369110a3873e648e1526b995e49aa65acf9919694b96972944c9a633e64698536f9f324dba868d0a121a1457e850915ea6833e649a053eda7da51327a7cf4f289947466c591d09b6336c4a26531f9f324c7a9d0d3a1289947a685091e8a39b3e648e6509f9a9e427a669cd6519a53e166578f84a0474c348114d45a89a178c6cc82870eee35146bf909ea75f3e649d74d93a142364a80ecd8b203956467cc9590aa3348b46c595189977428465d535d9f324d7283acf9920e9503e7cc940ea8874284a21555da45a5572a4bd22d292d4d1e7cc9346a7e74fcca264f03a45a3c0aa74d4e92899542e850950aa4f3353c93c4fbba45a3eeaa2bd45728995146a28944ca997532ca265453a8a65132a1bcd8b286d35868508d60aa2b5454a2653919f324e42858cf99216152fe91694bea79742849e554a7a94e5132a08d411289951d6a3a944ca89f3d1ca27548ba142522a9fad3f5289947de7cc91f6a26b44d4a265335a66a513289fd13f289934fe69f91109deb428477a507da14241f2966cf99259948ce9198d36a0e341c469b516f9f3245ba905cf99241533867cc8ce0a22f3e6488b514fa29e51326d9cf991b653d767ae91109e033c0469b51679f32459a783cf991e0d491e7cc9246a6af3e649ab533b9b164cea7e6cf471f994b7e98692dea29b4534a265153a2a651328a5d14b28993f8e9168fe29d1748b4745501b9aca406a81acd652069348e8508d229fe3362c7f850079b16401a813d30d204d34866a78d209e833d0470e4d5da1423572739d0a11ce54a3e850928ea51b428494650d3a45a434a866cf4721994a2e850928aa51342849444d1b9aca346a852cd652149423e6db908e9a5332bc69450859aca42126a3d2491a8d3ca69248f28981f49246074fdd9b163f72846cd8b211934566db8d14a06748b48194d33a49234ca605cd8b181541fe6c5907e9d53362c7544f77a45a3dda776d22d1dd93a369168e8c97eb4284a268bf517e64a34947814928ad4c9e8508efb23d1374667a906299db4b447c050a992a61fec8548dd119d9497e11d8d2ca44f002c92f92269cf751347179235218a00a473d4bc9a1423e646cf8c1717f638bc77286971eae3b1c651940f1791328e7cc944d1cf64dba5e4cd2d262a33ec91a52179f3233bc8b7522985f644b2667cd4f007e333a634cd8b211a31a475450958f963352ab1cd651b5614942279084a4b7496ca265111a22234da77dcf3911a63afa6a8cd511df52f0e7d88ebe9e871c9c7a3944d18323d0c6b68bc31af23684ab19095067648a490b4d71a45a51346b88bc9226a35e46118843227e30648198ca321a54bbe6168eb698bf3b4c77d4eb1a492179c75852d19f322f749684c7f9aca369c63f4ea19aca346c8528e1f1b2a3a82752cd8b1e4955aea26956b246532b69d0944c9aa332c47c3530b9b164c2a93accef289a35c45e48b6d1be643e432d92531c1e44d2aa3d44d169e2c9c8a74cb1a18a38f29bfc00b038e4a02764cf991d9134e67cc919f1eae3b1c69c52b791ce3baa622d44d188a1fbc95b510f9be2426a721cdf121393596204944c9b17268ca264db7955651327a0c70f289932be188944ca5db228ca26530d89fe5132924c1012899428658f944c9a9f1ddca264f47850e5132916c823289949167cc9244aab73cd40059048a90b3cd400587fd1be24a0415e91249cc73e647e7800b1cc539be7cc8de513ba39bc9398c8522ce1ff2667c4df199d39ae79a8e6aa42f308c60c88232066434c89f88f12296485ca42510b983a442a6bacd751786556a6efcddf209134de7cc8d36a983113c2048101154236ac29293b4aa2f545c82255839f32470c82290752b0543866418c8521c14e7e7498c0d094a564a92fcf9919ea482a76ecefb245d3ffe23b8edf181948d6a268b1f1f0e3b4c8688e3c98f33b9434b50c599f639027cccf99218a3cd463c92351ffe3b7492f939e9fff31e47ff94c1218a3cd47cc922d1e8e268c6a784771dbe4284924925f13ba4e7c9868f0098f3431479a8f99183631e291ad0c51e6a3e6491a925f273d48d691a8fff2982431479a8d4f08ee3b7c9768caf164e3d046db92330796362c8508d651d02390c75c8fd5221e4dfc8ba5235a46a3d047139248a46b3ffc7cc8d4f08ee3b7c91a89dd24913ffea6090c51e6a3f7c7cc8d4f08ee3b7c7ff92491c4e32c48508fb92222359492f89dd273e3c04aa38f99218a3cd4a608d4f08ee3b7c9168cb124be4e7c60d90a1249227747808de52222389c8fd8fdf1e8e268c65792751aa2380c6da8c8b195a4cb47208f5d18be3a926a8d4c11a9e11dc76f922d196230347cc8de5218a3cd4657927524be4e7c60d90a1249227747808eb9221e3ffc7dc8d651c4e3d1c4d1882325da45d449d8e43079635447cc90c51e6a497c9cf92ef264e0df46f88cf90a2a3be451290b69aa3390462f8ea90b763bb46a88bf118f9551e6db83cb11ca390c7ae8c8b265932c68628f351f3232c476e925f273d32c660b92491c4e)) (q (ReplayFast.packedGroup 6 0x3b7c23b8bdd262a374472092e526ce40f2972cac327e94d9e8dc8d871dbe11dc5ee93151ba239043788eb9268a4d9c972902aa6cf4d148e183751b0e3b7c23b8dd11f924f1a972cc5125ca4d9a6e8ceb91b0e3b7c23b8dd126894abe6ce8ac320f9374628a8dd11f9e4abc6fb90629b0f361c88651b9a21a46e4a7e8ac3207a2fcc75c9345221a2f7498a919f248e3b1c7ab869720b6358462d93c7246a37446f8906b256935867c38e0d1aa238f46b093b5047651a493d902a9ac335846ba91c306ea001c7e4902b188e4b948a98f611b2a0df482851b988ee3b7c9238ec71eae3b9434b4d879dca1a5c7ab8ec7248d41460a19050a9fb3ae49a2910d17ba564ca7e8d871dbe11dc98a919f276a491c7c38ec71eae402434b83c520b646e482d9315276a316c9e38fcf1fc146e66a88e3d0476154c0a1902b1f920bec8dc82669b0f44349238ec71eae3b9434b54fd982e3ae49a2910d17ba522c947928d207a367c09c936708ee3b7c9238ec71eae53f434b5367a62a3d847c38e3d1f9e51a275ccbdd1d724d9c23b9315233e3b9c1528f39182e361a9b3d10d248e3b1c7ab86971dbe3b926c3d28f251a36246c381391aa2039489f8c1122a533860a190ce9d73443475c8ce1268a44349b38edf08ee3b9c9238ec71eae1a5c82d94651f3640f29b3d10d1dca4d9a75cd2ad1d8e491a670d10d19c24ab47ab86971d723d5c34b8c2f1dca3b7c83184769d733ae49a292c120c63b9c67b8c5520ce1c5c9bf8c95192e2f746ee802f1fe640aca8a8d2d1bee3cb488b537f9ec237846f98fb724ae4dfa75cc4771dbe3b92670cec7248d3fce67b8ff3191e4f1a63ccc791d8d3cb69248f2d19c152166428c8321114e0663e8cf327012ea666294851751491675c924498f331e47ab4c3d971e4332660c5bd19813a963c18ea51816369c61e90a4a86f1b2460d8b4f1fe2312436494369a833504a944ff19fe23542968cc492b163542acbd22921f1423e60c94969fdf33947f753d7a33e40ac9eb8ee69e83418c6178c54a61b461472487fd1afb3a8c1ba8d7caad7008487c4ed5a78e489c688928098ab52b48318cef258237748368cc51a22323c9409227278d3a3e6778cc51baa4cf43f48e8f244e4dc46728c8e99c7257c2f6909b213a23447af505599de0dd47d854ad9bba4124a56902b20aa338c8318cf718aa416c8028ed52ad552b6a56902b198a30b483192c12872489c7b09267a03a34b276acfcf0015415682a94ad233e40ac59388671796179c78c90069d1b491c8868bab1d1a40968228c97192a4092746ce8d195a34c282ad4ad20564154831902b1c2633146f98ed5275233dc74790489dab418c6f994ad262a3b54923910d1f0e338c8158b27198a545c61083cb18aa3a3c9409223038e38f46348c111f7655ac9335055a0aa3d8262ac3cb18422c9c60a8b4f1d513b5681594ad233e3b1c7ab86971dca3b7c98a8f87164e384c6629063275233dc9eb9055169e3b9c7b08ed52872488c774933d1c7a064c1739009007e453a629cc2f20c53e0ea1c92271f0552b66ee94ad205641240058c5318aa35447e792fb1a721a5c6148c272092384c6629063261a3d047b054ada05652b46138c251dce423c6f090491cc6002aa56d02b1dce309c612908f1bc2314c62a8d511c2633146938d390d2e4124986906299c740ac6718c27184a52b4acb8ce325a240ac7638f570d2e3b946148c2721823d047b054ad9dce43048474e639f9e507a847d08f1ec14afe9c8941e99c7565c8158b27233e418c671930b2055338e67192bf198a37846f991451cc63a3c7648cf729594afe7b0901d1aa23c94ac58cd30d9e0dcc6089035257d338e5a78b27198a41547b08de11be645140058b911d1e36cc7708ce320ee38b484e5055a33e2d3c593901d1aa20dcc83b8db300ea41540058e5d2231565e8159597261640aaacbcc2d2b2e34ac8cf93d71dce45140058fdf1bc2306c5938cc520c64b045a78eb51d522394a879227278e37cc6df914500163cd43f48de1198a2db449d948d2b02449440592649d6b3054a1c53d7964e16c4aaf8c471aa219ac9eb555f983650dc8468cc1885e3542695d5271ec130262d88c092119549e8cf8b27203a2d3c6a88f252b16334c3678373182210d483b9035226a499aacbcc27185230948608f612b2e3d5c34b8ee5211e3d0477355979d8e33b27a0cedf1daa3ba401180e103263d02847c5b1211d430686090632b2e37847098cc52619430634b8f571d8e33b2acbcde12091423e3968c09211d4c36a1c8cf72751401e6248c1b200e42346a8930d2b2d50e66f98e8ea41f29cc68d4fcd9ada36842558fcca6cb33bc9b25487a0ce1a5a714d27f1016157c6f98c7d27f6395c9e35367a48e1a5c5f8cf571d8d31f62e190629df33cd43fd909b1be6418a6dbc5c319e63ec2927cbe3262a3ce48af4def800e09646f985c319de37bc9274e1d82d64a548314f47a0b6179c96f4e659bf639926a7c96d20c541b61ee9062a49300bc83154599bd236f46f28df1224936ce03a90551b652f36837936f179a35aca2c53b59ec248d401490c49b170b5493853a78476259c6a854fb9f723d8c606905b20ce3a4c04684df2ac63c126bad2ad23524022885c261237155ae34b8ec89a6f55ac69b50a1a142442aa26cd7528995306a60944cab07) (ReplayFast.packedGroup 6 0x32d42279247221a483c1618c1927162f1c5df8eeca41f3eb49a08fb109560dd48e290b0a9673b9c39694b31aa20dcc9074bdb97b62f849b751c5925a3ca66a3850b1e512efe5df91069f5b3eb48124d65889e35945c58d46a7af4c2c629cc5327ad41fe60d8d9f02624a2c0ec907ea63f32ec80452b790163b9a6edc7bf27f6376c3d68dc5256d4f5e9228e131d0231548318dbf27ae33bc1ee931f1ec2113c8e28dd7058e52343fe84071d4639a47c583751d76418c9eb83dd238a5234751837523953aee919905b1dbe3ee460b8d9f1d7637ec6888eeb229e0dd4677852b21f23b9ca779228a29f550406281d9229e1a449bc8d129d773b7c6df8e13258a3c146fb8ebb2ac61eb4775cc991c5a038477590cf1dd237043228c872235471683193d707ba47147518375239649148e28ea306ea39a43fe8c55263e3d8472b906327ae0f746778e812466416c34b8fb91d26137c65d95631dce3c1487c8cb9245147169228c55263e3a048e29245263e3d847e48ee70e5a315472b844f20c64f5c1ee8cef1c263a0463f8fc91dce4c7c67d94fb197648d480493151d8e33b2a7dd24520c637dc62a931f1ec2395c9eb83dd19de384c7408c0d1ec653ec749925509be4accab187251e0931fe9e382fb21f2196c63f8f6329f63a4c92984df1b2a42128e2d05b0d2e3ee47ab8e931d8e46a49da8ced262931fe65d8c7f201234b47638cec9f93418c9eb83dd2506491462a931f1ec2395c83193d707ba33bc6df93c71f920dd432d8a0b1d363b8433c91c5248a4f5c9e38fc91d3619e432d837518aa4c7c7b08e5720c60f746778e131d0253ec8e192f3262a34b49da90b723523b948df51c5a4a6372c6e68dfb24e2470c36692f3238a4c546968c8b21ca3d849da8e291d8e560a872cc0d1ec63c147498cbd89be558a8dfc6971d25395e9228d9f1b363d8c749531fa0c64f5c1ee8cef1b7e384c6f9931f1bca49fc80a909b1016395c9e382fb27f643e41ba865b1d4639548df9265254e49cc89286171b6a32f487253d7a48a418c62a8e131d0240ac9eb8c29205647e48f6949f1dca1a5c7ab8ec7195e40ac9eb91f923da527c77286971eae3b1c9609063264233b46964caf9ec243446a88ced233d30a682d86971f723d5c8f68ec718523d5c76390d11aa233b48cf4c299ec237cc5b68ced233e34b46a894ef1dea3a8c6cb948d1d254c865b68de51be633dc67d8fe12642338c79a948ca93f40ac8318cf727ae2c9c76f949f1dbe40ac8fc91ed27ae2d3c60d8b2720c6367c86881312516354460580c5233e23946148c251a2632bc63b8f052a8e37ec3068cf7055a116485a8679103e09fc9888e511906324c8fb55479dd2064c0709546a93f3d846f98de516da527c7ed8e0f1e0a442c0c981d51e5131de6d58525203547e692293d72056315460692ad1dbe3b1c92391f9233e31dc7828f4f248a3154606902b27ae3b7c9568ec7248e47e463b8f0520c633dc6f98de516da527c707910b164e064c0ea8f289e9f3d847a7852519a63542885cee912963be484d92710bda082c21389d126424f1c4f5910aa93f2db46f28df31dbe4524929949f0ffa17b47749271213a064c7028e2d2a8d31de831860d011a31dc8318dfb233e2d3c5939527203a3544792958b06e6334c3678435182241dc81a84ab004644d46d991751dd227d46dc8e6c98ef3d846f28b6d1fb547e662a92ad1d8e4b329ebcc551dce4f5c8fc92ad18ee3b1c7c04e29a55a47b48158f570d2e3b946ba90b71ec237cc7148ddb20a142de63f8e1f0a4a42dc3068f04a3db305c5938b4f23e93bd64b38ef4a3eb08ec623907ea63f418c6f98c7d19de4b0462a8e131dce379498f91f518fa4ab47ab8cbb0d2e402482d948d1cfa36da8facec723ea47b48318ee7263e3b7c63e8cef18aa47d471092451bca418c6f98c7d19de52349388e0513a243e493a865b141634c4a948ee1249e4f1c84e8f6313d638b47498ee911ba086c69051ed9c4249c430b89d121f20dd432d8a0b04ce42c4929952923da3b8472f892d1c1e4f1c84d909d1a1627ac70f92a1181e14e48768d129a5304e46a84e218ffa3a8c73495292b2f0dd4acb51f59dce4c7c5b68df319ae37948fa92451c4237cc7a08e131dce3a043fe8f350ff634a482d8fb923f233bc84d92c50112494a8fad48d24e233b44e893d719de43e432d8a0b22ca494c8fa8ee12136427404488d1252633ec7af4d299d460dd43fe8df31dce33dc6db925327ae383c0468c291e0a1864694531fa48a2db47a08ee5181a48cc34b8cbb1d26523475183751b6e47e68158efb164e2d3c2d88c0aa3ff202c77c52039cb62894005920323fe3cd48fc8fdf0fd23314919931f1a4a43949968c8507a2185c70a911d1eb232349058dd51b7a37743c59271224a56447f7860d216e3e247a24dd58b5637548fe4ce599ca3d4a8fecb9120e6002c8fe8e5b03f21efc81c8c99223944fe60c8bc51d722f6c5ec8c231ad61c9ca39913f220e31946bc914b11e2434a75cd10d248e3ae476392ad268a4e443f48e5c9d733ae49a28bdd2372361c76f8477262a39ec7b08fcf1ba2316497293c728d240f26e8d3451f9e1fec6c38edf08ee46e45ee93151ba239ec7b08c17221a491c7638f570d2e467c75c8d2d1aa24abc81e8de706fa443c7db8c7d275240aa6e8d1b91b0e)))) (q (q (ReplayFast.packedGroup 6 0x4954922906307ba3a64a46923f1d1e3d8474094b324f23b1c92392cd221a3ee47b190671d261e2c667951728e64dba92ad255179a3b948338ab31e0a3ec499a90b0a4ab33bc92a8a0b1f6142c68588374979b491474086971f723d5c749906f1d8e564c690cac31a6149e69568d9f291a40246ba8b7d07f6110493c8d211afe238c86652cda59a467c8688bcd1aa13dde3248f769d1f418c9228e8f1bce31f474094b319ae37cc6778def1eca4054773929519de31f43fd8e9b1f614a5694a8e1d0ec63c048339071258a3c1434b94631eae4cf47dc924f21863b1c9b750159d1e49fc80a4e8fa48a31f474094b31d1e419c8318c2f26ca47fc7dc4e8f9d1e3b9c2af957320c53a3e63e8e8f20c633bca948cd520c60bec9e38cef18fa45948318cef1be6389463e92551566350432d8fb0a2cb282c7d84cd5a1f20dd47518cd4aa534914a949063185e31f474094b320ce47fc7dc4d41a2ca3502747ccd720c554a683193659bc2331463e8cd71b7e37cc6779365191e4f1ca948cd71d1d54a6a3191252a5228c49324e9d9d3a426a861c2a528e94c7e98f92ac981b33bc75183751ba53356ab98de51be633bca46927328c606e492955739bca55ca8ffd2451bca418c6f98cef258252cc8338e210d2e5234749946319764b14773880b24fe426a99dd23f20c652cc62491d11dce4cec7b08df31bca47fc66a8c0d1d463be42af8f0129de430a606d245233e474477394b3291a2d3c6068de524e6157c5de909b0ff617b45d792651d72516492f8e0e981b3c048338f050d2e30347498d5112ce46a28a4cdf319ee1c5c2af9148a1873c146068d2c99ab37946f994b3184a30ac6768ec71eae1a5c833855f21363be43fd85ed1cc6335481190c3200947fe6f290631be648fc8e88ee7296647fc7ed880b213652345a787fb24e62ebc7e78eb91c1e08ec4b38d51233e34e46128c2b283e1a5c81190670f164012707d245189252cc8d48d751fba3a4c76381cf0d2e40943c59066a3a3312436488d323a230dc84651ffa3fe3b9c4698b4f23a14cee098933a981b08ec9f6523fa48a418c60d902b19de374c32d8375247e0f7474094b3291a305c60c8c0d1f723d8c95690671d263b1c6ad8e6522ea3c148e190450f1649cc6e58de524a63d847078ccf067636ac9358d309f331c9c698523f99de3a8c1ba8dd297573a0492254879b663b7c23b94b3290e2f626d9cbd91dca1a5a5eccbdf1eae3b1a5efcbdf17b24dba5d7cbaf175636ca75cceb9247d2f6e5ed8f571d8d416682c8f9925cd48d691a907f188e4312852ceeb1e0a36ac8524bc9979248ca8afd2451d023ee48af8d231a6137ee6fd8ce8a967418ca598f570d2e3b946298e131ec2315425f82c310ce0934773902b1a2641b46778dd306ea196c1338f6522c2397ca6192ad1b3e53047828e391972565c64493c700521bf45028d2d20d202e43618f4098ab30bc62a8e131ec2113ca568cef20da52cc7ab86971dca314c9568d9f29823c146fd8be5089e1cb42958f291882346a5f2cee72b2e38e40ed80291aa2467c6138bdd17ca2f9c61592df1e8e48fc88393db25da38da9edce0f1a26494c9ed4f41a83e4012a56d4b318a652b48158f412559565e6779597291a35d271cccef1bf6023471c91caab2f1ff47518e691972565a7a0cc49183e04c48464e13a9663d5c34b8ee518a6384c7a08de516da4ab49d48b6d1bca314c82a92a71c0a33bc6f98cd729663d5c34b8ee51dbe5234804946324a6383c4e890f906ea282c770909d213638b44688e1f1dd2303ca598f41255a17e42208d20981f064c8588c0f266a12fc95b8f04a75340ac5938c4910ce4ea460f8ea9211a30fc4698ee71fb63c145508d32a8c7196ca318ce2a0ab3a8c82a54b3a966387c62293811d8e491c8868cb517b6441c629892d1e5152cea598de518a6418c985957320553116a598de5188a3b1c62992cd1e5e384c7138b272056418c66b8df31c424a9c4e890f90cb6282c9628ee1204e426a622cf1918a5513e923910d196a2f6ca279106a04f387c9c08ec7248e443465a8bdb220e52cc629880b02d63b9c9a0944fa8ca4dbc08e944ea703314c9c0902b204e4b046228d8f28a1409e9228c53270240ac813919f164e2f2c2f38867200e52cc6f28f4120c62db47588cc11dce4c847ed8d2d0476303499a8f049d6349146f98c53204e467c5938bcb0bce219c8038c491e82302c84683bd187e307c6a88eb1181a4fb470f93a0a4eb3be493953a19e0a426c9ca87faa70352cc62994531bca4e049d0906320da2eac7639247221a384c71092a724e645d44e8893b24ea40948478d309c431ff479a87fb22de485c6f99253258a3884044909aa743335c8315381a0c652cc8368c5328a637945e58bab1d8e491c8868df320aa4e04751927322ea24ec1be93a1204a3b9c7f18d30a967314ca5985e728a62f2c7b0844f1d8e33b48cf91751bc63a347638c532966514c8ba8bab20c6491c88683dd274234c4aa88c19292d3a36a56902b1d1a219c49d90071e4a322c3e38fc51d4a0b1c72b5551a04a55447d65175a48e34d48ba917317ae349c78354b39ec2314c2278ec7259a467ca5993d720563b1c9668c531ec2491c8868cb517b6441c4968f2f20c60f749c590251f620dd475194052682483c2558da1250635946d38d2ca41f) (q (ReplayFast.packedGroup 6 0x562c80e8d50a0ff49247738de51d1548d67b08783246949d675183751e5a40ac60d84071f1639a43fe8da11dce4924aad8dbd24ea3d843c18d9f026241fc9458d75182a382c1638dd720c61c5c7758ea09a4739a40098da10f164972773d55b1b4252cc7738d2322be3b94833924f255a3b1c676919f17b2322c74c878b0ffa3a8c734837500263cb4844902b0172306c61b8d130e8633025ecd2452ab6493c9568ec7248e44347b18bd917b652cc8af90671a463b9c8128d711832556c92792ad1d8e33b48cf94b322be419c6918ee71b4252343fe8ea306ea3cb481587bb2abe33026b8ce931ae22fec60c955b249e4ab47638ced233e52cc8af90671a463b9c3fe8ea306ea3cb481587bb186e33026b8d247221a291c6a291072aba35c46984d45983251cc5be8d451a6130de6d0955f988e34b4ad1906299833304aaf8c371fb9493ea59915f20ce348c7738da1182e493c65d8f391d8e4024a4687fd080e3a8c7348f8b06ea004c77d8f2d23d240ac9c8923b1aba4e448f48dd7058e2f74a0f8d351662554c6128c270f76164c68a5553aaa640126aed19f1aba34d47418b31290a40143dd8593251a076409c8ff0a90b375c1639553aaa652142918c9922cd3ce6773924f2966457c8338da11e723a8c1ba8efb1e5a40ac676919f1aba34c279cd4b322be419c6918ee717f647a46768f3926293cb673f8da09df739fc77d515fa48a348c773955b1b423a0434b8fb91eae493c65d8ec71d265234751837522be3d847969315233e3ce46988d5d205636dc8314d5d982e35741528d89251a529c6944f2d8d2e3d5c7638ceca2bf491434b8f571d8e3b9caad8e811f7214ac8af4d23a48a3b9caad8e81296649247f990671ec21a5c7dc8d231eae493c7638d309d333684645878b24e63a646e58a691e5a088c6925033a7221fa48244bdf97be491c8869032aab73774aad911b1fe637746628da124e2418c2138cf728724a028b4cc87236645a27f9cb6d20c5446e88d8c2f20c5446e8318f611bba331488d8ce520913c1678292faa23736848318cf71bba33146de94b32236418c6ee8da11fe640ac80e93c700161fa47e795a31a5a4e1c97d53c7a0c637746d0928125b6109c9e392712b461ff288dd0670d2e3d5c763911b1b42418c67b92c11bba33140058f351d3649c467689d11f0643e4815511ba5024b6c21381c7278e49c46fb87fd1cd246cc643911aa70f4e1c79a93951f9e2ef46a68f04a70f002ca614ff39fe63686a598da120564e1c83390710d2e31247ab8ec71a9e49147d894b3270e419c34b8f571bba36f47638f011dbe41c46628ed5185e418a76ad2c120c637cc5b6945d1daa3a4c04080072136427470f88d11ebe3ba4911800b0fd23cd48929273272235dc29693471b3230f26a7cf611a9e33b48cf5387a70e30bc83153879f624b640038081270e3d846f08fb728ba36f466292c120c637cc84d909d0ec61e6c3318f5f24461fa45c88dbb22494e1e7d88da12056377492493871d8e3d5c34b905b1892353c8cf8c251856408c97c8f350016412297ccddd25f249cc213878b25024014731800aa70f49247d88ddd198a368481593871f62377479a800b20914e1e9c392f920c6109c6769281244e499a7d8d2451b4240ac60d8e8129663ec460a8c4920c641c4919905b1b7e3b7c34b8fb91eae3b1c9249541248a52cc6d0902b1f623124838905b0d2e49247408fb920c636fc6238c151be637949688da120563ec4624905b0d2e3d5c7638ceca5a3467c69693a71bd246a4749948d0ffa321c8d99166aa833d843c181312a82367c96892352352382c3fe84071cd24c547498e651f16364c16390a4a5a336848158783203a52345fd8ced179a467c968905a9f63491474094b31f62368481594b31f321a5c7b19067286e3d847db933a9f6341c482d86971f723d5c7638fb1248a50dc7b08f571bca49247638da120564e9c8d48e93291a3a2c77391e926fa1d8c9a0537da86e3d849248de5291a3cd43fd92bb26f93ec6676919ea6fb4df46f9909a9d17157c77c54379b4240ac3c1907e9f333d5c7638bd91f3249148318da120563a04a598b6d26763ee48339247221a36848158c1b19da467ca1b8ee724ea2cc43c5903322e93e667b08d4f19da467a819d025039e2f1c8198e8b1f31353e6d0902b0f06562c6a78d50a4eb49246f2855f24e93b567b28ea31daa37748814ed5a48a36848158e8126763ee296ccf651d464b626a7cda1203a40aa6d0d4b31b4241c482d8d4f0d2e3d5c7638ed51f620dd4751948d179a2fea7d8cda120c652cc8388d4f19de3ec26d0cda11dab33148318cef19ae0f746ee8c8f1da9368692290631d0252cc6d08d5b1d1e3d848688bc91dce50446a8919f0a56418c1ee8ced1d8e35d4606948c9ab73ee495690671d8e353c6068bfb977a45d25e4ce8f1ec243446cf8c171b42418c5e48bfb19de52cc8338d4f1f620dd47518d5b271d2fee34b8f571d8e33b25e4d315233e4ed46a88bc917f64fb47828ca31d8e0f74acb4da1a0c633bc1ee8da11d460dd47d84da1a48a418c1ee8e8f1ec236847018cef2966523492a89d10c2e2f3487c8ee520ce0dd432d8e552386399475c8f051b560cec6a6901b262a4ed49568f631d8e3a4c6678d3128ea1c9ca8b878b21c5495683183dd291a33bca5992711b96) (ReplayFast.packedGroup 6 0x416492d8d30a3a337cc6f28f35181a1fec75f909b23a2157c76e4de9a46637946de948d0ffa101c79a8f8b0ff637a48b788e71bb6390a6f4d3911be633dc9fd91691bd24dc2922cee517563ee434b90251d2649148508d309c87390c9b850559e02415496c4bdd9d7e3c046248867183e31a484692fb84764bc26a3cd4725f62f7463c8d26aaa336ccaa852039dbe480a63ccedf18f24d5a812cdb3204949169228edf273d3d869228f551ec208ec7ff5575aaea4912831d0631a7d48ce76f92329dcb3b7c77252fb9dbe4bea7aed0631eb93c0676f8f00a0b341646d991069d273a4c9224cad995a525c6984d479a8e317c6a38c2d2ab5317e7698c5f185e4dea62fcedf1bba40cc6de8ed318be389c6628ea91d6e30c47808b271d7e33bc64793d91bee489c8b492810ffa196cab59270aab73b7c77286971c4e556c9d78db91e0246149868de1198a34dc69a8eb7250245c46798d10a61b48cc9868edf1b7a37848198cc51dca1a5c6f98ce322d233d49b88bf124454c3675b91711eae4c34763920b0016377c9a38ac7289d4ebeaad8e27275e34dc75b9171261a482c00594c2a30b3b7c6f091851bc2331469a9048a30b48cc8c290631bc251746de9033198a335c6f98ce322d2449467a92171aee4dc48b88ebf2b0248bc7208e1f10163e1469f51859d6e45c4824930d2416002a69bcdbd1bc240cc6628df319ee45a4671555b9dbe389caad8db9164e3c02aadcedf1c4e4ebcaad8b271e01513e69b944e99c71ff48c28ce2a4473b7c6f08cc52446392400587e91722482c79a8ee1287250147e89233268e387ca29944e9b7337846628db91cde34d49114d479a8e491c5d68a7b225a530a5d6d247185e2eb4a614d479da6351c617937a9a8f351c6ee8c5f198a3adc67294c29a8f30b476f8eb91dca1a5c6ee90331d9236f462f8cc51d6e3aa46a38edf1e02317c75b8ddd28ba3b4c662800b0fd23cd474d91fb257249c49398db5239e322c3668f58a39f48cc4e8930b239e3afa6dad0631b66416476f8f01198a40146da930f1a7e5134883892d1a660b0c1e5923319ee2f0a6a3d2db25024f646fb8cf522d21ff421392709a6734cc4598d469d53317c75b8ddd206636f46628ea91dbe30c462f8eb71dca1a5c6ee90331d923d5c7638ed31c1a331400592271e6a4f645de927317f636a43c58ebf200a30845ef906724653aa696d928127b237dc67a91690ffa109c938512d985e45d25d6c00b1e6a461490552479dbe491c6f08bad225a29ec5b69175209144b66458de1198a34d4911912d25012eb676f8dbd1bc240ccaad8f01175a2db411f8eb722e23b7c6d9905920c63ae477286971d9240141e58c211bc233145a78ea9182230548a28fbb0fd2441c8b4944d1be9491e919924713ba2db411f92651e01491e75c8de1275e36e4a618edf1b664164780923300161fa45c88f351dc24614a0293471a6e441c90592471be63f4484e8e1f11a23ca42c29110a4cb3adc96cd30b22e136e69d78de10f1649cc79a800b29854ebe76f8db320b23784a2e92331b7a3ae4772869720664ebc7648cc5200a36e46f0945d198a4b6400394c31b7a002c3f48f35230a2ef49058fd11be6198c93291249b733c046dc938b220d45d6905800aa68f3b7c7728697268e45d2737cdbd1bc21e2c9398e6f191a2ea2896cdbd084e16dc89692a69a6b002ca1c8f35230a482a6facdf51a7d36e6831944d28a632b469f8db91a692eb65d68de1198a3cd49539185084e4a04a1c920a975b002ca61512d8ffa39a48b58cf9225950e667b94389b7337d46dc8bad224a17b2aadd55b13ba3cd48c290952985556e00594c2a0cf3b7c7728697239a4d1e7ab8ec6a12b002c3f49095241537c66fa8bac9fa3426c7e88df11be64dc431b920aa39b3b7c8318ee50d2e3b248e693469b673b7c6d95059a0b23b7e76f9063a48e11daa59c7c70d9e3542671c7e91bc246dc9118ce2a05741bc690948aa21b14648865247a48a491c81594b320c6419c34b8f571d8e556c7408fb919da4c548cf8ff32469467e92294b320c6419c34b955b1d023ee4923902b1eae3b1c676919f274e46a47498dd7262a3b9c6d094870ffa101c79a8ea327223e2c8d39235058e3be47f0837d129644ac95487ad19c1521e92294b320c6419c34b955b1d023ee4923902b1eae3b1c676919f274e46a4a468e92a21b12946985247a48a52cc83190670d2e3d5c7639247221a556c7408fb9290e368483691cb06ea3a8ca468e932b26470c5e690752aa245d2924c60f1a61418e83192491e5a36848a48ee7186e40ac8e583752386196c6798f61177a5234aad8dbd25061c5c71c92531b96373493992710f161b348b58bcf1e0a4c5469692ad1d8e2fec822913f1a62183ca5f52ada55a4ed46ba4f059a9a3c128a4d2491dce36846f2914920c530de9248f2d291a556c7b08c37248a4924796948d2ab63d8471f9235233e3d8c749958b0f06311c8298d50ab171e0cac5901d1aa130de98a8ced1d8e4ab40988d74a0a71b3c8294f2da4921ff475183751e5a40ac61b940f1a46556c76f907f257e1ff283fd00520fe4aec5f18bdd1d460dd4796902b0ffa4924773955b16624e44676923b1a723b1c69a8f630d42564ca4590090262375c7458f60a0ff41fc93a92aca0ff3b1c6764c37a33e30dc83f8f610f06))) (q (q (ReplayFast.packedGroup 6 0x1e2c6ee802f24e63cd400590489d6f3adc8b8862524e63cd4751800b06ea4a0446690faa207306c9d9910318323ae477286971eae3b1c7358e9317f655746a29058a2073adc8b88625220639248b74d459a8a51cc9244c1b9dca1a5c7ab8ec718363adc6a38e6b203a3a4a60dc02f183637748198cc51b7a440c5fd8bdf0f1649cc79a800b25b64dc467a8df722d12fee0178bfb1e6a002ca61555d9a8e55749f98f431a6133b67728bab1f7233b478091b71d6e3b248b88e4922ea530a724cddd05aa39246c58d7d2205362e5348d8a9d933c048db8eb7246633146ee8dbd1a8e3b243fe8f3500164b6c94085b726e233e48b58c8b29664eca764d1b71d6e351c5768c1b1d723b9434b8ddd20663b249198e2f2aea351c5768c1b236e3adc77286971bba40cc7649233198a38bc8028aed07965462802d0051916530c7b28d79182a33e4604912b24063f9a6bccd791dca1a5c7ab8ec71b7a351c00587e9172245d49048c8722d241cc8fb8a690b6e365464c8fd51d264d1c6cd8d6d1f9a12ac8668d31210a1c8c611914caaeb4164a59900529863d94aba8c1519f2302489592031fcd55d677286971eae3b1c6628ddd1b7a351c3f483fd22ea45a45348dc51faa55d49a38d9b16fa12ac1fd90cd1afe35ac84f8d30a9672bb41e59519a96654628dbcddd198a351c7728697236e3a4c67b8ce5298533de6cd923319ee440c6fd8cbd20c5440e6ee87fd0fd2440a8dbccc51bba46dc672945c99db3b945d58fb91bba40cc34b8f571d8e33b49198e7f246637740178bbd24661ff479a8ea32b46002c96d912a977b49cc5de878b239939fe75b8e6b1d2639fc75b901d1a8d39fe8b88cf31cfe18941ba8d1128c139ae8db82c71cd6002a80ec783203a414c6a84f1d9faa24ec79a8e691e3a254c00990e09a8f351c7728bab1f72302cab88ed31dca351c5d58fb927ea379471389dd16da08fc78092ef1f0e307c6248867211a31a4aa84de59dca1a5c9fa8f571d8e37946a38bab1f72522c77286971eae3b1c7c38de5280a1ff42038f3527223e2c3fd8ddb1e6a1fec3fe93911dca1a5c7ab8ec71be6426c77b8f0326ba4d1c3b1837d20aa48ba77bcc172b263bdc74993fb1c79376e8b78ddb1e064d749a3893b1be242a41be90630ec63f9c6d88f009bb7305cac98ef71d26376c71e54059dca1a5c7ab8ec7280a43147819346a917522c9a3893b280a3cd47348f1d12a6004c8704ed39da63674713919d27ee2f726cecee50d2e3d5c7638d9d1bd23cd47348f1d12a6004ca4593471bc624ec8704de9a80a522c9a3557198163b946a38bab1f721a5c9198c8b2ae23b4c7ab8ec71bd22db411f9591172e1ff4a6390c525dd37a677286971eae3b1c6f48e931b12564aab8cc0b1dca351c5d58fb90d2e55c47728bab1f721a5c6238f571d8d311e6238b6d26f5311e9198c471e064d1c49d94051cd2004c92e4c479dca1a5cac98de91d2555c67ab8ec72ae2389c8ce8ebf188e3c0c9a38de312762d3c9198c8b182e47d49788ef51b2e541c74955719dca1a5c7ab8ec72466351c5d58fb91b12564c6238e931d7e523473e95709b3b3b9434b8f571d8e36749a38de31276501479a8e691e3a254c00990e09b3b307c6ce8d2120fa4bec9474d2193923482870d0e125ea445aa45cf032915554611d8cb0a7eb4fd45b6937aa7eb3b946a38bab1f724fd4763955123a21ff4618916ea7eb37fc7728d4717563ee49fa8de51e064d1c49d94050ffa3cd49c889530ff64d74a068edca7eb4fd477286972b263a4c7158de5058e52343fe84071e6a4e444a987fb1ce6305c701906f264e542c6988e0b28ea3ab48318dc51dba202c84d4e73a68e24ec6f8906328ea34c44f18e73279650349d3922ea7eb4fd475f51d1982e474498555519bca49cc9bd878b26154fd67728d4717563ee49fa8eb92aa14fd69a3948b99da305c6ce906f291641f469893f528ca21448c786b0a81b0df4a0652efa2e24bbaa63cf03298e4d1a862cf87182e3b9434b95931dee3a4c71e82c7218a3f5411d948b268d36269198f03268e24eca028e6900264972623cc171dee4bc411d8c47251e4f2c6c48d3117ea454a781d06f1a41302e7728d4717563ee434b93b318163b4c7ab8ec71e06467475f910d18393c0e772869718163d5c7698d471e063ae477286971eae3b1c7698d4717563ee49d99233248a52343fe8ea327220dd483a8c1d23963afa60ecc1d1dee4bc462c823b1eaa4f2c5e28d309eab3d547b08c47251e4a340a494569def04e44b3928ca7673ae47728697200a3b2477b93b298173ae47728d4717563ee434b8c0b1c8227747808e431eae3b1a720ceb91dca2eac7dc86971c823d5c7639025248a390c9168f01039e29949c48df31bca523479a8c0d0ff645c45f45389985a4e22720cee50d2e3d5c7814c0b985a3ae47728d4717563ee434b8f571d8e40949228de91c4e27745b6823f1e023adc8b88b4f274e0f2c60553899f0e379475b8fe722e2157c9c48e4118a238f40a192ff28053c0e75c8ee517563ee47639025248a52343fe8ea327220dd483a8f031eba496c5e38c49039e532a92dcebf0dfa43ea916cbc7182e48b4698925b094a3ddc82c530b9e024c2c75f8cef1be6335c6f28f191c425234938931f28c6274476e92c521f2202c74e4e43a04a0b0c9c58bc7245a) (ReplayFast.packedGroup 3 0x37146e0916722d240e46789228a4674ecc6a390d1246646a4098852b00523e1c75f8edd19e6523477286971eae3a4c763959319163c0ca639347172e3b446f18d8b22dd52368ce948ca3533b9434b91a91d263d5c6eb82c71d8e40ac78e9346a767351c9d98d9f1dca1a5ca218f571d8d510ea218d31221a2f14a744cf399e61ff475183751ba6472c87e8ceb22dd2eae6168baa9f0f32c47c34bab9dca2eac7dc8ced1d723b9434b8f571d8e306c780938b27663774a2993469bbb37746ef893b00162e4472d8fdf1abe4382a29cd47089e3ae4a2984ab238a41629c5d38b183232b482c4c1b9bba306c881878b1d6e)) (q (ReplayFast.packedGroup 1 0x46a409880291f0e3afc60b8dbd1dca1a5c7ab8ec7268e36cc7d65347a68e348494495931c163a4c6eb82c7291a1ff42038e6927223e2c7628ead1932) (ReplayFast.packedGroup 0 0x175648cc9d98dff1a8e43446cf8eb91e32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040182011000004000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040182011000004000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  exact peel_all [8,34,47,58,66,103,106,114,134,156,160,169,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
