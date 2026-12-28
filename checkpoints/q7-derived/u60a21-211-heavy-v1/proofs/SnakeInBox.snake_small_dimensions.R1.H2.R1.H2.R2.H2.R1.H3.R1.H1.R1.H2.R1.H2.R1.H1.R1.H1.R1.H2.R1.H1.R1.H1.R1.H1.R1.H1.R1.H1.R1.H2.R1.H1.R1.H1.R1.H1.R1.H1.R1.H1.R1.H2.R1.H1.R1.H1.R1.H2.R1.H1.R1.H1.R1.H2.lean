import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4538849)) (leaf 134705812644067)) (.fork (leaf 4473237) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 53332287348761)) (leaf 1138976170883411369896696709196)) (.fork (leaf 96218744217647) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 35736342732825)) (leaf 461765157637)) (.fork (leaf 4374789) (leaf 53328528777233))) (.fork (.fork (leaf 122) (leaf 127008828055651)) (.fork (leaf 80823433846787) (leaf 30239321546759))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 70927023808609)) (leaf 1138976170883411369896697167948)) (.fork (leaf 53795217) (leaf 451160662759))) (.fork (.fork (leaf 4588009) (leaf 57269049)) (.fork (leaf 55530505150469) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 29139004465157)) (leaf 599)) (.fork (leaf 464449839883) (leaf 51132995575837))) (.fork (.fork (leaf 31339772813353) (leaf 53746059)) (.fork (leaf 58186665) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 21442020302851)) (leaf 45501833335)) (.fork (leaf 673482905652448238364382035976) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 51809779796) (leaf 112705378295877)) (leaf 732911280207620468745741565960)) (.fork (leaf 59928820162629) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 693292363247137775041065943048)) (leaf 53942691)) (.fork (leaf 4489725) (leaf 62127843418185))) (.fork (.fork (leaf 66526426882073) (leaf 62129722466349)) (.fork (leaf 615) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 56875785)) (leaf 4358525)) (.fork (leaf 137997233119323) (leaf 734096635537178628))) (.fork (.fork (leaf 94018647187587) (leaf 136904835915977)) (.fork (leaf 4440461) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 66528305913909)) (leaf 4505997)) (.fork (leaf 437334549187) (leaf 124808731320451))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4440517)) (.fork (leaf 68725718556749) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 454113813233)) (leaf 4309253)) (.fork (leaf 105014032031895) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4260137) (leaf 657)) (leaf 87421577486363)) (.fork (leaf 655) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4366867)) (leaf 4399639)) (.fork (leaf 443643552467) (leaf 120406925860891))) (.fork (.fork (leaf 4506083) (leaf 5021748)) (.fork (leaf 54532587) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 85221748859011)) (leaf 46843117578)) (.fork (leaf 1134023806189555049689116655690) (leaf 4571551))) (.fork (.fork (leaf 476933612333) (leaf 113811198828687)) (.fork (leaf 1163737994057491022556762914902) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 58384705)) (leaf 4489727)) (.fork (leaf 1158785629363652716749034520660) (leaf 47782756376))) (.fork (.fork (leaf 107211712913411) (leaf 4473289)) (.fork (leaf 645) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4538831)) (leaf 693292364427837485998026178568)) (.fork (leaf 58203051) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 57285435) (leaf 841863304062557166928214392852)) (leaf 4522389)) (.fork (leaf 4497955) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 57629541)) (leaf 55056939)) (.fork (leaf 4588017) (leaf 55810695))) (.fork (.fork (leaf 4424109) (leaf 4522493)) (.fork (leaf 812149115899509316028228730888) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 68727732084829)) (leaf 53330676293649)) (.fork (leaf 70926889607261) (leaf 51272843340))) (.fork (.fork (leaf 59930162520133) (leaf 68725718491165)) (.fork (leaf 970605443289509498214958530568) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 56515293)) (leaf 118209782210711)) (.fork (leaf 4538777) (leaf 53328528793617))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 757673105447744466510940487698)) (.fork (leaf 54876693) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(monoC true 27 8 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4440571)) (leaf 139103322218701)) (.fork (leaf 623) (leaf 54483429))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 136904835899561)) (leaf 136903762026697)) (.fork (leaf 132506789388457) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 68726792429613)) (leaf 445254361817)) (.fork (leaf 4407767) (leaf 12645390409731))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4325717)) (.fork (leaf 4309265) (leaf 4506059))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 457335431929)) (leaf 955748349207967563039883952259)) (.fork (leaf 57662313) (leaf 58384765))) (.fork (.fork (leaf 54352341) (leaf 56351433)) (.fork (leaf 138003407855771) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 125909316690019)) (leaf 112707257376845)) (.fork (leaf 4358441) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4227361) (leaf 99513654485043)) (.fork (leaf 136905372803303) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4555241)) (leaf 58006419)) (.fork (leaf 4489679) (leaf 442032743119))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 55531042086981)) (leaf 72018749874179)) (.fork (leaf 48856629288) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 66524279119897)) (leaf 4571547)) (.fork (leaf 1005271995260933923337441165334) (leaf 4260121))) (.fork (.fork (leaf 136901614280873) (leaf 681)) (.fork (leaf 822053845287203943693542785036) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 990414902064898750246649167888)) (leaf 454248047345)) (.fork (leaf 4276565) (leaf 58384657))) (.fork (.fork (leaf 4571523) (leaf 43488321625)) (.fork (leaf 52883652708) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 99517815234611)) (leaf 473980461859)) (.fork (leaf 4506031) (leaf 452637237995))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 53401953)) (.fork (leaf 1015176725534081272640691126410) (leaf 970595771292620742025836265480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 53221707)) (leaf 123710025179351)) (.fork (leaf 4227457) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4489723) (leaf 473711993635)) (leaf 46440415236)) (.fork (leaf 99517816021045) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 124806046703747)) (leaf 55958169)) (.fork (leaf 124805644050563) (leaf 56335047))) (.fork (.fork (leaf 138003407790235) (leaf 467805692693)) (.fork (leaf 4210967) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 577)) (leaf 4391289)) (.fork (leaf 99515801968661) (leaf 51129237069837))) (.fork (.fork (leaf 128108608430249) (leaf 96218744414255)) (.fork (leaf 101716973658265) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4538845)) (leaf 56138415)) (.fork (leaf 118208171548823) (leaf 226))) (.fork (.fork (leaf 130307497500845) (leaf 4358465)) (.fork (leaf 29140078370853) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 58219437)) (leaf 35737953542169)) (.fork (leaf 4473239) (leaf 4243813))) (.fork (.fork (leaf 119311441764505) (leaf 1178595087991454503742496538716)) (.fork (leaf 4555177) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 18144022454287)) (leaf 4596271)) (.fork (leaf 4432411) (leaf 4538829))) (.fork (.fork (leaf 69827243728991) (leaf 55777923)) (.fork (leaf 54303183) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4440501)) (leaf 4456879)) (.fork (leaf 1079557465668652625655670014100) (leaf 41743278143))) (.fork (.fork (leaf 450892194535) (leaf 132507191861423)) (.fork (leaf 4538783) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 54499815)) (leaf 31339772813337)) (.fork (leaf 931005867408065628105368862776) (leaf 131404458745903))) (.fork (.fork (leaf 4276503) (leaf 4276553)) (.fork (leaf 95111849811981) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 9 3 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4325753)) (leaf 134702322458677)) (.fork (leaf 42334217707533) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4292893) (leaf 70926889590881)) (leaf 470758843163)) (.fork (leaf 85214097530891) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 62125695688749)) (leaf 140200686117039)) (.fork (leaf 66526426865689) (leaf 87421577519247))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 55024167)) (.fork (leaf 132507057627309) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 15971647750865510403)) (leaf 53332555767885)) (.fork (leaf 4587981) (leaf 4522489))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 35737416605713)) (.fork (leaf 101716973494325) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 47380054034)) (leaf 123709890928845)) (.fork (leaf 4243811) (leaf 99513654517813))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 69827109511255)) (.fork (leaf 135804250415255) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 128107668906181)) (leaf 1143928535060736335292688089166)) (.fork (leaf 70927023349823) (leaf 44025258081))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 47832447000599)) (leaf 831958574674898568059919368264)) (.fork (leaf 30238247673863) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 43433863536647)) (leaf 99513654485013)) (.fork (leaf 66527500738601) (leaf 125906229502117))) (.fork (.fork (leaf 136905372803241) (leaf 460288582399)) (.fork (leaf 434515632827) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 64328745918563)) (leaf 51944013910)) (.fork (leaf 58384725) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 25841275035655) (leaf 55827081)) (.fork (leaf 1059748007188411278803332268172) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4489631)) (leaf 1143928535577245169356555534414)) (.fork (leaf 68727597867061) (leaf 128108474425541))) (.fork (.fork (leaf 4489697) (leaf 4522461)) (.fork (leaf 1168690358493065901385463300184) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 625)) (leaf 66526426865737)) (.fork (leaf 21441483431939) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 980510172086854270676569718796)) (leaf 14844816416771)) (.fork (leaf 53959077) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 443777786579)) (leaf 66526426882133)) (.fork (leaf 44535523123217) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 134702591025205) (leaf 139103053717709)) (.fork (leaf 72019286728707) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 69826975031351)) (leaf 4588001)) (.fork (leaf 4440475) (leaf 136904298930389))) (.fork (.fork (leaf 70927023808577) (leaf 4506063)) (.fork (leaf 136905372803273) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 4571533) (leaf 70927023824991)) (leaf 85218258313243)) (.fork (leaf 4424133) (leaf 4211027))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 46732801155093)) (.fork (leaf 4505993) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1242968575382764907675556167798)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1124119076801860423673539772486) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4407727) (leaf 58384767)) (leaf 24740957888517)) (.fork (leaf 58384761) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 99509896421429)) (leaf 250)) (.fork (leaf 99509359501333) (leaf 43354087511))) (.fork (.fork (leaf 96210421899303) (leaf 693292364427729395758477246472)) (.fork (leaf 139100905971885) (leaf 134702859460661))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 125908377215173)) (leaf 469282267927)) (.fork (leaf 50601672770) (leaf 55417431))) (.fork (.fork (leaf 55530505183301) (leaf 1168690358751333830316596461656)) (.fork (leaf 121509793341517) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 53598585) (leaf 140200551833759)) (leaf 25839664226311)) (.fork (leaf 105015642808479) (leaf 467671458581))) (.fork (.fork (leaf 134704738771141) (leaf 18143888236557)) (.fork (leaf 128104447402121) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4342039)) (leaf 35736342749201)) (.fork (leaf 53205321) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4563499) (leaf 106115288703129)) (leaf 4227357)) (.fork (leaf 458543538941) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1010224360840251973481320742936)) (leaf 4407799)) (.fork (leaf 45636067449) (leaf 4587991))) (.fork (.fork (leaf 4391269) (leaf 117110136316053)) (.fork (leaf 792339658304644129070137081888) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4571575)) (leaf 120407194820635)) (.fork (leaf 575) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 62127843418129) (leaf 106115691372703)) (.fork (leaf 48934106505241) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 137997098901595)) (leaf 96218475782191)) (.fork (leaf 58384693) (leaf 4407707))) (.fork (.fork (leaf 67626206978075) (leaf 4440451)) (.fork (leaf 457066963705) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 461630923525)) (leaf 4440573)) (.fork (leaf 1242966761957119472988094644342) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4456849)) (leaf 4309293)) (.fork (leaf 55073325) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4440525)) (leaf 1109271653573455062324326301760)) (.fork (leaf 128106594902153) (leaf 54628696190))) (.fork (.fork (leaf 44964896879) (leaf 124805778268291)) (.fork (leaf 35737416605737) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 58384737)) (leaf 4210999)) (.fork (leaf 95115071037453) (leaf 4260119))) (.fork (.fork (leaf 4538779) (leaf 827006209390692394298373619726)) (.fork (leaf 635) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 51129505521691)) (leaf 139105067180253)) (.fork (leaf 18143888236565) (leaf 69825498701903))) (.fork (.fork (leaf 58384665) (leaf 4243789)) (.fork (leaf 46732801122309) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 822053844696854088489839919116)) (leaf 56171187)) (.fork (leaf 1010214688548219814063071363096) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4325757) (leaf 585)) (leaf 4522465)) (.fork (leaf 583) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4268551)) (leaf 653)) (.fork (leaf 4235779) (leaf 54319569))) (.fork (.fork (leaf 57056031) (leaf 26941189365777)) (.fork (leaf 24740152582149) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4563499)) (leaf 4522491)) (.fork (leaf 127008828317795) (leaf 463107498759))) (.fork (.fork (leaf 43756789853) (leaf 1124119076506712518494186946630)) (.fork (leaf 665) (leaf 4391277)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 437468783299)) (leaf 871577492225609516479488393296)) (.fork (leaf 631) (leaf 4473299))) (.fork (.fork (leaf 4374801) (leaf 1158778375661147563935220793428)) (.fork (leaf 827006209981051255601953816590) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 140204578889967)) (leaf 439079592649)) (.fork (leaf 4522423) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4309357) (leaf 35736342700049)) (.fork (leaf 4243835) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 120406926254107)) (leaf 4571537)) (.fork (leaf 4456905) (leaf 139104933028021))) (.fork (.fork (leaf 55614063) (leaf 66524279119913)) (.fork (leaf 53331750395977) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 5021876)) (leaf 123709622509769)) (.fork (leaf 132507192107241) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4424185) (leaf 57731139264581)) (.fork (leaf 4243763) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 931005867666333557036501762104)) (leaf 970605442699177659059233914888)) (.fork (leaf 4473335) (leaf 26941189365801))) (.fork (.fork (leaf 51407077454) (leaf 56498907)) (.fork (leaf 70926889607285) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4227369)) (leaf 98416693764227)) (.fork (leaf 453979579121) (leaf 133))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 1262776220732490710621275799678)) (leaf 4456945)) (.fork (leaf 70927023611969) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53332287234073)) (leaf 673482905652376172523805573128)) (.fork (leaf 131403384741935) (leaf 4334095))) (.fork (.fork (leaf 4571561) (leaf 990414902064898750246649135120)) (.fork (leaf 4391241) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4342041)) (leaf 4530727)) (.fork (leaf 55528894341157) (leaf 139105066262651))) (.fork (.fork (leaf 56367819) (leaf 1064700371882249584611865968782)) (.fork (leaf 4506001) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4309347)) (leaf 4358453)) (.fork (leaf 29138736029701) (leaf 38521659407))) (.fork (.fork (leaf 140202833862871) (leaf 4424141)) (.fork (leaf 4301323) (leaf 131403384938543))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 62126769446957)) (leaf 443509318355)) (.fork (leaf 106115691372719) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 55450203) (leaf 56924943)) (leaf 4301323)) (.fork (leaf 56908557) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 119311441272983)) (leaf 53332689952847)) (.fork (leaf 4211071) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 70926889525313) (leaf 1010224360840251973481186525208)) (.fork (leaf 767577834835439090877182820374) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1109271653573455062323789299776)) (leaf 121510330736837)) (.fork (leaf 1247920940039705221736103870584) (leaf 4456929))) (.fork (.fork (leaf 53926305) (leaf 4522391)) (.fork (leaf 473846227747) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 1228113899115955198962762645616)) (leaf 54122937)) (.fork (leaf 713101823203226734181224742928) (leaf 50467438656))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 42414448713)) (.fork (leaf 99509627953173) (leaf 70925010329693))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 42334217674757)) (leaf 105015105675311)) (.fork (leaf 469013799703) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4358521) (leaf 33538661785629)) (leaf 463241732871)) (.fork (leaf 112711552868493) (leaf 122610110881991)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 113810124972175)) (leaf 105015105904687)) (.fork (leaf 1143928535577249675705230868558) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 4538769) (leaf 65424633258007)) (.fork (leaf 732911281978543928618877485064) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 30239724216359)) (leaf 4260161)) (.fork (leaf 140203907735727) (leaf 470624609051))) (.fork (.fork (leaf 140204578889951) (leaf 54335955)) (.fork (leaf 4506055) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 1158785629363652716749034913876)) (leaf 70926889394241)) (.fork (leaf 70927023825015) (leaf 54893079))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 56711925)) (.fork (leaf 1183547452611514839355532492894) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 53331750395921)) (leaf 1005271996146377638875499642902)) (.fork (leaf 4276505) (leaf 4587993))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 4473257)) (leaf 55433817)) (.fork (leaf 4424105) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53332555702301)) (leaf 4456953)) (.fork (leaf 53332555767837) (leaf 4473271))) (.fork (.fork (leaf 139105067245789) (leaf 4235779)) (.fork (leaf 1010224360840251973481320841240) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 48934106112023)) (leaf 122608365592731)) (.fork (leaf 117111747322053) (leaf 4440469))) (.fork (.fork (leaf 48453926946) (leaf 38655893521)) (.fork (leaf 437603017411) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 4260113)) (leaf 455590388467)) (.fork (leaf 53331750035473) (leaf 112706183602245))) (.fork (.fork (leaf 4292909) (leaf 136903762043081)) (.fork (leaf 48934106603603) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4358445)) (leaf 52822711)) (.fork (leaf 1178595087991454503741959667804) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4227393) (leaf 458677773053)) (leaf 89620063739907)) (.fork (leaf 119307280507029) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 812149115899509319876720754696)) (leaf 931005867666333555936184696888)) (.fork (leaf 56187573) (leaf 26941055115281))) (.fork (.fork (leaf 4571585) (leaf 742796666782183246296282071052)) (.fork (leaf 80814775779332) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 44535522664463)) (leaf 4325661)) (.fork (leaf 68725718556701) (leaf 70925010083873))) (.fork (.fork (leaf 4587983) (leaf 673482905652448238364382052360)) (.fork (leaf 105015105871919) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 54843921)) (leaf 4227333)) (.fork (leaf 4309329) (leaf 140203907735759))) (.fork (.fork (leaf 4424177) (leaf 136903761928345)) (.fork (leaf 4407703) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4424089)) (leaf 4555181)) (.fork (leaf 44535388905489) (leaf 57826173))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4407779)) (leaf 4407803)) (.fork (leaf 46734143692805) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53762445)) (leaf 56892171)) (.fork (leaf 31339638497305) (leaf 66527500509225))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 96217938927759)) (.fork (leaf 66526426767385) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 55040553)) (leaf 629)) (.fork (leaf 140204578660475) (leaf 4243757))) (.fork (.fork (leaf 4440523) (leaf 85221614641283)) (.fork (leaf 455456154355) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 119311441666201)) (leaf 4440493)) (.fork (leaf 123709622509721) (leaf 134702322327605))) (.fork (.fork (leaf 4276601) (leaf 66528306044981)) (.fork (leaf 464718308107) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 53328528744465)) (leaf 70926620958785)) (.fork (leaf 4473321) (leaf 4407751))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4243805)) (leaf 792339655980340863884071403552)) (.fork (leaf 861672762837928402911926845516) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 58039191)) (leaf 101717107974313)) (.fork (leaf 58022805) (leaf 5014111))) (.fork (.fork (leaf 112706183635021) (leaf 66526963769417)) (.fork (leaf 55401045) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 99509359386645)) (leaf 58384685)) (.fork (leaf 64328477483107) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 106115288719541) (leaf 4325657)) (.fork (leaf 871577492225609516479488393248) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 110512261243017)) (leaf 136901614280857)) (.fork (leaf 95117218521101) (leaf 4243797))) (.fork (.fork (leaf 56548065) (leaf 4374825)) (.fork (leaf 4506061) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53332287348821)) (leaf 140202833862815)) (.fork (leaf 457201197817) (leaf 55530236715013))) (.fork (.fork (leaf 119310502109321) (leaf 435857973953)) (.fork (leaf 140204713140347) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4506057)) (leaf 4555235)) (.fork (leaf 4374813) (leaf 66528440148023))) (.fork (.fork (leaf 53017886822) (leaf 43085619283)) (.fork (leaf 4407759) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 69825364418639)) (leaf 851768033450251791294591041608)) (.fork (leaf 53008689) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4342099) (leaf 1109271653573446052925511303232)) (.fork (leaf 4342105) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 470893077275) (leaf 732911281978543932467369508872)) (leaf 123710025162911)) (.fork (leaf 62127843385361) (leaf 48933972287513))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4571545)) (.fork (leaf 4440531) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 72019286745091)) (leaf 40669405231)) (.fork (leaf 4571573) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 85218258296859)) (leaf 4358451)) (.fork (leaf 16079734143533146123) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4473303)) (leaf 1188499817268446144018875940960)) (.fork (leaf 35737416622125) (leaf 57252663))) (.fork (.fork (leaf 95111044505613) (leaf 172)) (.fork (leaf 56531679) (leaf 4473305))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 136904835915945)) (leaf 136904298930377)) (.fork (leaf 136905641205941) (leaf 4456873))) (.fork (.fork (leaf 106115691307167) (leaf 4506089)) (.fork (leaf 4325725) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4374849)) (leaf 18144022437905)) (.fork (leaf 4325697) (leaf 4505987))) (.fork (.fork (leaf 53565813) (leaf 68725987057741)) (.fork (leaf 54494462076) (leaf 4522495))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 16084304263614980227)) (leaf 53331750412361)) (.fork (leaf 444985893593) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4489665)) (leaf 58384669)) (.fork (leaf 4424129) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 643)) (leaf 4596271)) (.fork (leaf 53823291506) (leaf 96210421866511))) (.fork (.fork (leaf 119307280507017) (leaf 4342113)) (.fork (leaf 35736342732817) (leaf 95110776004621))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 46734412161093)) (leaf 47833655336967)) (.fork (leaf 44) (leaf 4260217))) (.fork (.fork (leaf 139104664330421) (leaf 4555191)) (.fork (leaf 139105067245805) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4571567)) (leaf 53331750412365)) (.fork (leaf 4407711) (leaf 116008879808643))) (.fork (.fork (leaf 54663675) (leaf 110512261177481)) (.fork (leaf 132507192058031) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 1178586625400023222798062420060)) (leaf 4588031)) (.fork (leaf 123709622509781) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 58384681) (leaf 53975463)) (leaf 125909315919971)) (.fork (leaf 4211023) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 53331750412305)) (leaf 85214231765019)) (.fork (leaf 136905775308983) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 40132468775) (leaf 18143888220177)) (.fork (leaf 940910596906454227163330347068) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 139104664461493)) (leaf 4276521)) (.fork (leaf 464852542219) (leaf 89619526868995))) (.fork (.fork (leaf 4374809) (leaf 476799378221)) (.fork (leaf 458812007165) (leaf 4489647)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 633)) (leaf 132506789159081)) (.fork (leaf 52212482138) (leaf 58384719))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 47245819920)) (.fork (leaf 53778831) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 7 5 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 127005338443943)) (leaf 639)) (.fork (leaf 132506789404841) (leaf 4456897))) (.fork (.fork (leaf 62125695672337) (leaf 41877512257)) (.fork (leaf 130) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4465183)) (leaf 841863303177095435342177665044)) (.fork (leaf 136904298930329) (leaf 29140078338053))) (.fork (.fork (leaf 4440533) (leaf 57731139051561)) (.fork (leaf 5014110) (leaf 53332690001999))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4243781)) (leaf 39035280089091)) (.fork (leaf 14844279480323) (leaf 24740957921293))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4538755)) (.fork (leaf 68727329169461) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1188490447982663666200514658400)) (leaf 1084509830362490931463398277174)) (.fork (leaf 1188499817268455153417153937504) (leaf 4342021))) (.fork (.fork (leaf 4243837) (leaf 128107668906121)) (.fork (leaf 98) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 43435608825863)) (leaf 57088803)) (.fork (leaf 53330676293661) (leaf 4522487))) (.fork (.fork (.fork (leaf 54696447) (leaf 871577492225609516479219892256)) (leaf 139104127393965)) (.fork (leaf 136901614297269) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 106115557138605)) (leaf 58383297)) (.fork (leaf 69823216672815) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 49796268086) (leaf 452771472107)) (.fork (leaf 4424161) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 649)) (leaf 45631544647683)) (.fork (leaf 4530727) (leaf 64328208916533))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 5218911)) (.fork (leaf 4432411) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 836910939368709853920291733522)) (leaf 53332287332425)) (.fork (leaf 4588027) (leaf 59930430972003))) (.fork (.fork (leaf 123709622493337) (leaf 18144022454295)) (.fork (leaf 4456887) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 445120127705)) (leaf 4587989)) (.fork (leaf 100617059377319) (leaf 39192829977))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 140204577906811)) (leaf 4268551)) (.fork (leaf 935920755438411884356153589818) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 69827109511223)) (leaf 42336097181701)) (.fork (leaf 439213826761) (leaf 132506789404873))) (.fork (.fork (leaf 44535523156041) (leaf 475322802985)) (.fork (leaf 68726792233005) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 72018481422339)) (leaf 436126442177)) (.fork (leaf 4522451) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 136905641074869)) (.fork (leaf 35737953558581) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 42817151055) (leaf 4309321)) (leaf 4473301)) (.fork (leaf 4260169) (leaf 432904823479))) (.fork (.fork (leaf 130303739125805) (leaf 4555183)) (.fork (leaf 4391267) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 469148033815)) (leaf 4260193)) (.fork (leaf 461496689413) (leaf 55990941))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 138003542139035)) (leaf 54680061)) (.fork (leaf 101716972740661) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4555261)) (leaf 111610833232003)) (.fork (leaf 53332690018391) (leaf 4456911))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4456919)) (.fork (leaf 4522421) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4522395)) (leaf 1158785629363639204299945443412)) (.fork (leaf 990414902064898750246514917392) (leaf 4342033))) (.fork (.fork (leaf 4407775) (leaf 15976151900248694787)) (.fork (leaf 35738356211759) (leaf 4227401)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 112713163448397)) (leaf 671)) (.fork (leaf 110511187435657) (leaf 70926889607277))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 70927023825007)) (.fork (leaf 57645927) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 96211495673871)) (leaf 4342049)) (.fork (leaf 647) (leaf 4424081))) (.fork (.fork (leaf 16079800114231795843) (leaf 122606218076311)) (.fork (leaf 4555201) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 464584073995)) (leaf 452368769771)) (.fork (leaf 120406926319643) (leaf 4440499))) (.fork (.fork (leaf 42682916941) (leaf 140202699579551)) (.fork (leaf 99517413531813) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 53025075)) (leaf 4473241)) (.fork (leaf 57105189) (leaf 53188935))) (.fork (.fork (leaf 58384741) (leaf 48185458718)) (.fork (leaf 123709622493385) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 99509627953203) (leaf 7129)) (leaf 53582199)) (.fork (leaf 58399683) (leaf 85218258280459))) (.fork (.fork (leaf 47834058006599) (leaf 4227345)) (.fork (leaf 124808194449539) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cce26d8a7c966306a453e4b2f86b229f2596c02714f92cae4868a7c9653188453e4b27861e29f2592c77b14f92c8e24d8a7c9643056c53e4b1f84f229f258eca7d0dd629fa58dca7d080a29fa58cca7d0f6a29fa58bca7d032a29fa58aca7d068a29fa589ca7d001e29fa588ca7d0c5a29fa587ca7d063229fa586ca7d0d4a161a585ca7d077e161a584c60300d12c1e2c68a7c960b180c48a4b038c061fa2580c60309f92bfe301837095fb180c224833695f7193c53f4af986ee29fa57bc8e114fd2bd62f58a7e95e70b9453f4af194fe00b413349ab935629fa577ca7f0c4e099a576c8a914fd2bae2de8a7e95d30aac53f4ae78e4229fa572c43914fd2b8e0788a7e95c31f9453f4adf89f229fa56ec1c114fd2b6e1b78a7e95b329f43188a7e95af29f418f8a7e95ab1e1453f4ad394fe129453e4ad194fe216c53e4acf94fe1b1453e4acd94fa0f8c53f4acb94fe027c53e4ac994fe22d453e4ac794fe172453e4ac594fe0ad453e4ac394fe23a453e4ac194fe090c1334abf94fe1adc1334989931229fa55eca7f04b229f255dc3ed14fd2ae60538a7e956f230453f4ab58baa29fa559c2c314fd2ac63988a7e955f180c0cf4aad8b72126426c8699043e1f3409087790fe60f340334aab951203d2554c71b04e92a9e53e875106b21e5c2d1800d15470cc423f4a7594ea13a41534a7b952a12843bf88ab09fe237453d4aa58fbe174c2558a9b0a0a0f7c5528a7514862a6416b83eb054e0c8c274840f049203ec5514aa585360d8c1534aa388ea06ea54dc7bf14862a6a550c23f0d6a28bc51987c8953f291454ec7bf1537207c0dd4a9994e223fc4e689cb046205443098a76952f22ac27f88dc9507083449e493990b215cc12f493d90fe24f449b89390ffe1144037840a927b29bc3de80c30dde01bc3ff893d08a12a3e547896d12d2170425088ab09fe1dfc5414a958b822a3e0e38a938ea6083443f8a91152624e449e8a8e95272a4c13d867f0ea60b8410688c500de279c2284a938186102c3de8a6f126e1ffa548c93b127e2a3e53787ff151b1bbc3de4a8b85360d8c1ef4a8987ae0c5406b869d11f2147c057886b017e1ec2542c7bf0a82207c37a8a84950f0e942284a8586d228f40dd4a838afe29ec50388dd08a208340374a81841e014a53ec87d14f929fe2c88a7d8d360eda53dc9690afe28144b588c494f30f1c4e486ac94ef0f1c52c86ac94eb226c539c83914e323fc17f4a6f8c061462536c619096929ae3b884b494d3054c25a4a67907a12d2532c4ed0969298e0d984b494c30d9c25a4a5f83e212d252ec4b504d6060252dc4b50f4a060252cc4b50676060252bc50f0b0d29560ec858694a70e142c34a518092161a527c7490db1293637286d89497100436c4a4981761b62523c63d0db1291636c858107ed290e36c825d07ed290636c80ad07ed28fe36c88c907ed28f636c873707ed28ee25a8199016528e625a8349016528de25a8013016528d625a891f016528ce36c86e1066d28c636c83ff066d28be36c80b7066d28b636c87af066d28ae447858694530d942c34a278b0e00c41334a258b0e1d041334a238b0e07bc1334a21866e020436c4a1f866e226436c4a1d866e16b436c4a1b866e0a6436c4a1988e602ca50bc12f0165285629f80b2942708440594a118d0a02ca507c3e90165283605988bd0f41282e05982bf0f412826059844d0f41281e05987fb0f41281605985110f41280e05986e7066d28060598403066d27fe05980bd066d27f605987b3066d27ee189858693f30cdc24f80b293ef0cdc0b080b293eb0cdc42880b293e70cdc2b580b293e30cdc081800093df0cdc3fa800093db0cdc285800093d70cdc0e8800093d30cdc32b800093cf0cdc1c0800093cb06e40c049e391aa06024f0c5df0301277e169818093bb018c0c049db90e206024ecc2710301275e36f818093ab0ff40c049d3830224bc25a49d18302190c25a49cf865e06024e6c18104c212d24e5c181119a12d24e4c1810e7a12d24e3c3af04cd271603b82669387222413349c18b42099a4dfc17107ed26f643283f6937715f41fb49b984b60fda4dbc6cf07ed26d61fb85170db126ce0ef83f69363060407e87a0935f06043f887a0935b06040e687a09357244c13349a9826e099a4d3c82304cd26962a2826693471a2c13349a1875a099a4cfc88504cd26762ce826693370a1c13349998dfa099a4cbc26700c2161a4cac58b04cd264e133826d0b0d264613383f90b0d263e13380b50b0d263613387a70b0d262e13381870b0d26261ec8266930f028c3d0498591721e824c1c5cf0f41260632c87a092ff23b43d0497d8bea1e824bdc2ed0f4125e63d08691016525de3d08075016525d63d086ff016525ce3d080cd016525c63d084d5016525be3d08907016525b63d08305016525ae3d08775016525a63d084970165259e3d0844f000125963d081090001258e3d087fd000125863d085150001257e13382db0b0d2576092826692b7204c13349598a6a099a4abc20504cd255633b826692a70e741334951800209dc3d0494f88ee00024a6c1330001252e41080009293085400049478d1200024a2c01b0001250e00087d7066d2506000873f066d24fe0008807066d24f60008529066d24ee0008395066d24e6000805f066d24de000886f066d) (q (ReplayFast.packedGroup 6 0x1e4a5f6cbed0aa533065158b550f212e0e5188a2d14ae16543924a9995322e0c1534cbf837a14ca65ecbbf02e529e65158b5510c52a5e5058a09152d2dee02c8acf0ed129c652e8a5b046229c45bd8a7897c702fc5f14cbb97aa1ec265ccbeb0c7d32de2218342996b25542cb876299672d1c50e8a1b0b0632c65c7879e995f1d445484cad809e1e342a14a8193562d544cd8ae708362a02655cb7314a6094c4714ca996e6294c12988e2994f2c2c3cf8b8f12712f665ec83ba972332645c8893897570cfc5d58938994b2d2c0724ca396c628cc5168bf311ee306660c81b699432d1c4ce84f50289327e40886e2993b08c42d74c9b945615ea64cca2d145e075264bcb350812295c3ed4c95857224ac5234c9394561d940b74c9182922252647cb551456249c3f784ad0df2238a646cb5514561e42600c3310f392aa616b8c0703b6050c14580250aca1f8455486b1154a3002545ca59078e2a2c1534c8b828e3182627cb551456313c2434c8996aa28ac2428253095a238c643cbcb00112de62118b790afd3216551892698a32d54515840918a1320e291826897d31f7c2828be907bd30261f88c090651318e5a88c6299031ac40744c7f905631f61a7809097d329745f44c7b960e1fcc2d14be997d2272435682a716f631e61b18231053531de57c893098eb10a41e085570eda29e2639cb5d03ad31c6394888c98df299c2a14c6d8ca6084a635c699019d2a1654284aa98d3094c2a14c67853a001c4e74c658f7e12aa630ca2b18c1318e3a5871e98c32d543c84c498af2312262fca45081e2f740dd4c5d96c624c262dc4a70315316623486e2989328b45178a31188231242124c57953612aa62acb750d45314e2a4870303f9304e60987de98a3121c627cbb10af531363d886e90961312e04583c714e216ba624cb9d0b85311e54f84aa988b10a4356876d0781310e247823105360d8c1534c2f881e30bc2a04c418882289c07b4bd5897e2f525e9c17917a53016602801894f7089c53d4c07980e095a53aca750b312f765ee8474987f174419881e4987b22c448c82a6987709d461cc4f30ce92ed659a8a5716861f6c5da82a1186f0cc42774c358886000a619cb6d0c46278c0d54c3187760d3c1c74c2f854e1f7c1b18c12985b1de41e64c2b821a0ce2614cb611405309e203854f037d309619885d094ef10a41e085570eda29da611c24f0b6130865ae865a983f0cc44434b1b966a2ebc28188b706c213ac21687db16362c164f98b0496ff2dfc1534c1d852218a25f4cbe9054d306e240841c98331c3c3314bf98c3e2fe260bc24f11753056329868698270f7c2824bb994f6089c47c851f177202ba5dbcbb710d5304659a87da95232c2c5484c0f871e30361a7828898170a4408780570aa530260878057105d29fe5a88a7e94fb22fc4784a7f874619ec53f80ff14f9301e4918c0584fe29d60988bdd97ba29d41244c038c3e1ac25f7cbef0aa52ff630f8bfc9803187c1c38bff8a9210725fec23b06fe019a5fdca9d0f1e00da5fcc23b00cd29ce1b18a7301152fde42e872697eb129c2fd4bf391a62c742ee4bf18da61ce25f7c0570f62043c37484b107e12fb61f8810f00ad2fae1a7813497d3296c1e38a8b8fbe29c454585049407280c5198a3903112c6e58c8b1b14512f9e062886097cb2a8c0f24be390d62f8634e80af0a3e23e25efc6f509552f7607d87de97b704d45ecc34f064d2f5e0d88a2897ab16145e9c8cb03ce18241dc8a7a97a31f343bc4bcf894e060a5e6cb930c6d2f2e22180f8979304340714bc784462f163d8818f0dd21e625dfcbbf126e1ffc2058a8f08461a7447c851f015e21ac05f87b0978727441cb4bc1961a290451f83270c6e0ae445b872b09d62bf44f989f7145126160a2898504412efe53787bd01862a3c211869d11f2147c057886b017e1ec25deca9511892eee34e87b111f202fc28f886b015d2ee64358bb7817e1ec25c7cb8f12652ed65b182730fe62c1c08d4bb3934a2d1c1d3822097630cfc0868800975f2dcc2bc88e295232cbc3cf4a8792822a1c5484ba196aa2e825d6c9eb12792eae42e8192973327ec5d48b9910d12ea64fd8a5708121c925d3c33112652e964fd8a31145a21a45cc87ec97471c3c4564ba1828e1e425cfc0f9088614725cec34f07752e6e42e833e973322b4387892c972f129c25e4b95857a2e4e38781b6972317445c7c33100192e361a1844300112e2e4998331124d2a5e4b4896b0afe23143148a96971322ac27f4a9591ba083253dc4e314f61f440b18a9494f729ec0b9820d170f27a449e4b85878e0a9c5388b8385360d8a5c0cb7b0d592dfe118829b06c60f7c28287de96fb10a42ab83c696f723fc3094a7194e20542539ca7301052de63bf8a9495271fac5494b778b520a325bac70508412dce06887ce96e3137c0d64b6f86ba00aa5b6c9110c492dae188877c96d312740ae4b67909e15a25b2c23f0d692d8e1e8809296c3229c2dd4b5f886e03ba5aec36d00792d6e46b85e296b30b743a64b5788d6049a5aac8150a6d2d4e104867896a30e840364b4f81821ee25a6c4c1032d2d2e48e862e96930c743c14b4790b215ca5a2c24d0d852d0e0b38a7c9683215c53e4b3f8ade29f259ec24714f92cee35e8a7c9673180c0fd4b378c0619ba59aca7d076a161a515ca2b14f9) (ReplayFast.packedGroup 6 0x2c7a708c70f09d628a2707c70f04aa283a706c70f0b9a2bf2705c70f0e9d382638783fa9c0f1c3c0b54e058e1e1782701c9351a9938063a38bc29bff04745e14dfd8c922f0a6fdc3ef136537e61668ad49bef07cc4ca4df588b626526f9c1051a8537c62258d429bdf1cb46a14ded8a1a350a6f5c5271a8537a637b8aae9bcf132c5574de580ba2aba6f1c4d11a8d378620b8d469bbf1f1c6a34ddd8232297a6edc2cf14bd376622e8a5e9baf0e7c58f4dd58fb228a26e9c3791b4537464728da29b9f010c6d14dcd82da283a6e5c85f141d37262bb8afc9b8f06744304dc58ef2023a6e1c0d70629330e1eb80f494f723e453d4a6f88de29ba5e4c81914df0e945374b6396c62f225c8cb5b172133ae6758cc298a32db46284dc196da3142647cb73191d2e665a38b989a732d3c69c4ca396da328a6dfcb7314a6323a638cb4b18e12e965a38ba49a632bdc6984cff96ee33fa65acb47196926165a3898496bf2db447b4c7b969631ea624cb5f189131de5b18c769b7b2d8c0024dbb96ce0f926dccb7311c536de5b680549b6b2db417b4db396be0a4a6d8cb5f084936be5af87089b5b2d2c4504dab968e21a26d4cb470b05369e5a387969b4b2d9c23d4b5196a203b26d1c9770ea936865a387629b3f2d940104d9d96a213da6cdcb4b0e2d36665bb848a9b2f2d8c22f4d9596c61d126c9cb63023536465b182d09b1f2db43024d8d96da1d9a6c5cb4b076536265b684869b0f2db447b4d8596ca0d426c1cb65019536065ad81d49aff2d2c2d14d7d96ee23f26bdca21013535e65a881289aef2d9c2ba4d7596da243a6b9cb4b01c935c65b681aa9adf2db426e4d6d96da0d6a6b5cb63030935a65bb82f89acf2ddc3054d6596b601e26b1cb5b076135865ad888a9abf2d7c1ee4d5d96da188a6adcb6d005135665a382209aaf2d6c34a4d55936a1e4a6a9cb47090535465a3854a9a9f2d1c0a24d4d93a61c526a5cb5f0ad935265a381769a8f274c4814d2f95de34ba6a2ca3516d2205a67eca2b19f9333e5aa8cce99b32a7466c4d439356074a66dcb4f19b531865958c6099332d6c64c4c9b96aa326a548cb4f15212fce5b18bf299df2d2c6774b0993fa2c22557cabf155d2f0e5788bc296f72ddc5bd4cd39696334a6a0cb630f462b4c25b4ba194562e82645cb2b19153426684838a9a7f2d6c1de8175111534f65b189ad135e2bec3ca87a29a7728ac5958cfc9a73262457488fa9a6f2d1c5188a2d0b562e62611c121105a1f3264bc9d1146228b45d48c9718460f6a69ac4430aa934ce5a58583001a0d0c198844308fe14744468a150ecd34c65b18867082a24c2697cb5500a6089428d4d2d96de1c025dccb0717712f265198a2d16563184583833f1792117a695cb510e3d302e4fd8938952f2d4421a4c39968e0a0c2c14d0b924e28ac67e4be397c619d43d881bd09e614cc6858c390dd208342588a9707e2302c0b94a9f94a61fb262fcc5f0646174c1f584ab05ae2fa454f4d29924e349e19886b29a4b0d5c11d4d2388ca1f3432e86989a4318fc68fcafd069e1caa68ecb5f01b1333613d8ccc99231b4c39c83911921346e0128d11851629c60a18c2f83b6301e60380a5064630bc14d8a71081e34442a04bd597aa1ec268cc32307d52f8e3d88be31505345e2fe8d1580f6344e26c8aa9893232ee2dc8a95952a0e6c65d4a9b8246343e6878a9b19ee2aa2688ccf705ad343e5f48a9a952b00ec33a836b15292efe5df867509e627bc13a4a8f951e343a5dfcbbf1a1f27b40b94a95997a09d261ccbad04e9250e4a18c391529250e4f58274951b2a34547cccd08462a3a54acbbf151b27a40b94a6f951a29ba686cd0d152a250c49e4d0d928234244624d0b93e209d265ec9f1197934266848d0b0166209c19b4d0b9a161e843bb80b29a17000442283369a13342468580010abe0cda685c7a1060e02ca684c0b3027e0cda683c999169e26244298add0a4134165b782b70e521c02681cb7704c52a1e5d6820d13de27ac2f488dd10322a1c4624d01999a2a3c4f8842302e533fe57b8285091533f65aa857a99a328c45168cd099f728c45178b5f09c92ee65b18a33145a040459f874499632d3c5858b4719621e5a544c9e9127a08344f688c511ba28745448bb9087a0ca454886d099f3163c1964cf7939a272c66549f793ea27dc2a14cf596960872675c9b5157e2b3c6754ccf95de034c4cd81e29507035c5068a9715052a764f88275153a03a44e589cd0d62333c6658a9e999f333c30f4bd3817e2f4a501cb610f52280a679cbf7032533c651a8a3b0e4933be34b8b15111933b646e853a99d71e4c566818d155e12441404ce9913a19ac4ca4ce788ae0f0c39a897d00a53396291845699c7115c291873499c31d2c1d94cdf8e5e23c266ec6990f99336e4c481e899b32bac57383290dc620445dc4a7394e60a9a66bc60303892f46047869917a133565af8a2f14620a4a669c431159a16d2657cb4f195d33465298724953715042078323014a076c0a1828b004a15943f0871b0d6209d430f8a9b199f107425585490ba60e1a666c0c308161ef43ff893714dd332e5bf8cc995162e0254ec9f1148a317c13a832301d21ac430f841d0a920e1c2e983eb09560b5c5f48a9c998f1a0c1c44cc589e6080a661c9b5169e2afc47d8111113a1f0431c8aaf15a6))) (q (ReplayFast.packedGroup 6 0x236c7608bcf186a11543b08d87142a31c27a7ce9115ca36b46d08d73128e1e6c74b86609e9b2dbc6be4f4b82ca3b527a4cabf19d13d1e15b88f501ba3c9463e882b02fa338458e8d029e8b368441f8ed89e8725a45bc4f419e762a4a79fccc312d23aa279ec93b127e3ada79dc9691839345e66f8d1719ba3ce66e28be2978715c45e14f37976e29ea79acafb1de93cce4ad8abb1bc9317e2e98c5f19ee311a798cdc519ba0e1c7538bff1846314c7518bf910ce06bc0ff8d569e5f33746358cbb035e30b2796ce491e570e3c6c64f299d422f9a793c07f1b553c965108a1d01ba2a5a63ac48f18e93c8e7508be69e43291478fcbdd1d3d36f66de8c7707e62d8278ecc13176e310c53d81171a0d3c6e6e18f19976e2f82783cd0d1e0e24ec49f8eb69e2f343c5228ea09e2b2a2c609802314e53c4e6e38a4518d93c067808c3c93cf279c5c24f118a662fba787c9fd13fe33d2786c9cd13963c2e64e8c4b13cf29645c04f0793da3c1a666cccd13ce175c2f4812a93cf279c49e4f09953a14cc6264f07977a2e1a782cb291d813c0e4518eea97172ca411782231d822e2c6604f01939a272c2478a769a672db46994b1b93a2294458d4aa796962a9a659cb4f1965329e5a78ca6989f2db46274bc980a211443ff88c506e62f22537c05108a21ffc2eb804114dd33865a58b2519c13bfe5778b5506be146a644cb7319112ece4aa8bb2975f29445d74c1193a2043444f8c109dfb2b0c44885070be13bee56185b3008a17c26aacac10a5e18e46aa4ef9958614bc1be85f09def2744387842d182135ee38786bf1af53bd6560817f1aa93bce4e882a118213bc64e8808518213bbe4e885b1182133fe5768cfe99272d546494bb593a216545da4eed93fe2d241544eeb93fe2d240734ee996ea08b2773cb75029d2d665ac8a2f04693b964c48b4f07253b8e4c48b4f0cc93b864c48b4f11f53b7e5b58a37012930865ab80b8936326c46104c73936231ca4d6c9ad16d20c6a76ecb69146a14e24b1cb4912c61eb276dcaef16aa014a76ccaef16aa0e3276bc989169e23ea76ac989169e1482769caef16aa078a768caef16aa146a767cb7510693b364ff8b4908653b2e5178b590ab93b265aa8a2b09593b1e5aa8a2b10c53b165aa8a2b02dd3b0e5b58a3707a53b065858b4f0f3d3afe5b48a3504153af651a8b690cf92d765188b5d14761b2275dca3116ba28ec1284b6196c2259c4674b0592be110c2708b0496132af4198820116113ae64af84b901aa2c1275bc05108a21ffc2f48bc89d6b2af4387867316113ace4af870f06c22c12758cabd0a622c2259bcb57145a2cda59ccb57145a2ce2757c9970d0604f43494ead932e1d743494a9b8f62063c54d858f0c812f4e3d88bd3031d33e63d88a9b19f12fc61948bf10722122253dc32914f602bc28f4c1d82e630742bf4b7996f205ca648cc9102e52f560b98291062932060b98423094131e663c82a69a330da401b86f50f1d29d61b482d714ea34625efcbdf06d12f9e5f383689a2b0b5c2328d15117e012a602c2d7006e30141f54c1b85ae103c68c4a7d94fa0b5a68bcd1705820b5a554c12103fa2aa441680ce9a27344c10f8120985f04846178c1a94e329c42d281fc98d707f46358aa89a2309d43388d1106ae320268dc27500ce346c42480e8998b09d43718cc517a9300e13a8c0301d13aae2bf80d70c513aa6017857e993b32740454c07980e144c2324ea78cba1192692c67100ce34446924ea58ce2019c54a890b07993a8e338890b011d32ee65d830d0ce130b60338c2d152931b63ef8c6d0375305660a87de9d43207c0dd4bdd97ba06ea74fc037081e18d2687c0370f7e1e3a62ccd0f18b126ce34188c313652656341852d13292abe3418411155d3a7634182ca9d371a0c4774e998d061cea74bc523018e2aba74ac52303d53a4e29185f89d23148c1194e8f8a4607e26a3c10d0192351a52fc10d0e86297a523c10d0976291a514c10d085628a2746c10d10513a2e08685669d1304342f74e87888606445234e858886037c5144afd88861b1c57e4e838886151a740c4430f1139fe22183529cfb110c01a4e7b88860ba273cc44307a939de22183da963f0cc40358b1e9ceb0cc40508afc9ce70cc417e4e718662086a737c3310f0d39b619886dc9cd70cc411c4e698662025a6a1c0ab0576350a733c0ab05022aba732c0ab118d398e05585da9cc302ac0ab4e5f815607724e7c8910f56273a72ec891015226ca56ac89109862b5272dc891101626525e1c89108c22f0a72cc8910225395e44885d89cab22441644e538972081c58f4e5189721c345144da3897219446d14a0f897212a45074e4f897205a457e4e4d89722132725c4b911cd39261a7801f1a8d391e1a7852b14bd39161a782e71b45390e1a786cd141d39061a7848c9c7f0d3c0af4e3d869e186a71dc34f079535362d982a31a9938e62d98733136538de2d983169c6b16cc3fc4e338b660e62718c5b30da938be2d9846c9c5b14bc19e89ce9c5714bc16289b29c5314bc0088ad49c4f14bc0fb8bc29c4b14bc3fb8d429c4714bc3e08aae9c4314bc48d4e1f8a5e1b6a70ec52f0bd9386e29788769c331b4412082ae9c2f1b441eb843c95271b444558a9299db23142eb83730255333646285d719da333270ac70f1012297a709c70f10f2) (q (ReplayFast.packedGroup 6 0x27bc4f58c5b141e407e0a38ec6a03b0adc539501b8812310280ccd890812297a80bcaed1ae5405628e8d8ca0273b4441f8da0a02333bc50a8d8ca01f10ec6c6500d8aa236c2805ca5319162cac6e0832719123d92804c55101e636ba803cfbf1b1140165948cfca00733f47638b29178e40066838c089fff26740758da09ffb316c67e4ffb9d4e17145bd4ff9989a14cc0de8dc519ba29f452d8a5d1ef53fde3768c529e733db46298f389fe325bc6268533037a371466e8a7d14b63fc27fac57115153fce5798d989fe329747be4f939f263f3a7f7cbd51c2d3db67b68c6a9aa728bc518807f1aa53fb64cd8ae51db52a7e4fd8a31145a2a7a7f5cab11e92210c7dc86a89fd319a44ce89551b42337465d884b18d631264aa896d12d62d1427a8c4903c22da455b8dea9fcf294c7af4fe595721b046f54fe389ea32d27f0c44518b936ce2e98387145e28c466e8c5314fa28dc6d786071b653e3e65e8c59193e06f46e28f8f19b93f7e7da8fcd18993f76629842717f13f6e5748d729fb32bac76b4fd79a5236727eacab312b631b27d4c09d15163ea45c04fd395ce34bc76d8b8100462a2a7e8ca091f9f29f46268fcd99ba3f2e7e585329f43174c1c38bff1b8a337453e8fb51a1e20cc44b8fa118a53f2e6e281bc9f932da42628deb1572344a7bac9f1198631347ba4fc797ee36e27ddcd01145e28b46c088db16de3eea7cbc8d1134a25547cb8eda9f8b2da42628deb1572308a7e1cc131886234463c896b150e27bc5d68cc31c2e33b45588ae5134a25546f58edb1a5e27646644fc19826310c3348be9154a0e1c5178a31052a36846298b451aa53efe5d186629f4328bc5188a35146e3e842e18579173a36ca514ca290d713ef65188a2d188232ea7ddcc0915c63b5a7d0ca31145a3e827dcce5712de2ac45728e251db634bc4ec89ce9f6f13d40f04fb599ee2fa453e4fb393e233e46484fb19b8a262e53e8cdc9aa715e46d84d519aa2262c6a94faf9ed6371c6218f011826313462b8533037a371466e8a7d1f5b296c52e8c749f5725546ac4fa993363e9e0698ed89f4b15c47ce4fa399523a8a7d0cc411d453e7e1f08af91bf93e76558895d1bd53e6e4e38dfc9f332ba408b8f6b148628fc4cc8ed502ca3a840f08be71566256c1a08de49f2f2b346f54f959db626846268c089f27297452d8f8b98f23e2c5c24f91950e2e244f88f8c9f1f3e3c504896f14f93e3e5438b8913e231345f68f8d92d23072625cc4b193a3e2e4e48b809f13385c7c3c9691d513e164cc8d389f0725744598dea9f0302746f58f7f932637f27bec4d306063dee5c08b7c9ef3045c6728a770e6a3b6a53bc48f09a60c0c53b4f77834a29ca665cc5709a60c0c6654bd18a6629f45e881bc9eeb2fb45ea4f7393de2eb4537cced127624fc4a08a6e9ee32f546268bec96072f745ef4f1f94863c7a64ccc171cf232641568b029edf344c7b6c96f14f9343e7b58a431d42343a7b5c96f1a2d360e5198a2d1686365a636c4af1bc9371e6e38a4318d93bae6d68e910e69367e5038a051c193b3e51e8bde9e072a2c2a04f6799ee15027b4c669133a37d43888d4e951f12147644aa786be3b4a71ecc5918993b0e5358db494db29b46da4c95944e2cbc3a88939001a2a8c7878b2f0ea2289c49c800d172e11544968e0b194e08bc31f87c3069620dc2668a1d192a28c44f58ec314a2135c71e8b471d7a2c1c0198aa69c7b36d451b8e3d0876390a71ece3f173a38f47b28a8e9d8727ac5978e6f154639047618a5d1c86069426b8f6919de0b647b34ec394622e745178a33145a2cbc7378c251546390471f8c0d1c7a38ec7618f03141229447234f039e0633d40d28ecf146628c40d284d71b3d3b0e5ce8db11c8238fc6068e3d1c7633bc6c08ec3141229447234ec39d863bac6c181a51d9d32565248c949ecb28247234f699c823da4583830b1eca35da7b4ccf511463d9e50a8ee91bc13d962df8e449ec7296c6e54d839a3a3b2c6c14d9f960e0c2c6bb8d9f0e2636c47614d9f9a3a3b2c6cf4a8f9b1236d41758edf16b236c2546cd01151a2a3c7064d2197c229ec6808a8d151e2cbc3a88ca7127228746904f619b863d8478388811c2d3d86640888115253d7e2bc8db89ebb1dcc0d18cc8952b30b466e85d314fa0e1c5f18bff17f12ab65568a949eb3250c61d896d198a3d6479e8bbf177a24f27adc2f51a5538b65718ed49e9f30f460a4dbd95f236f2756c729039e308c6164f4995ca35ca7acc96d15de2f8c5df8b891eb2234416384530e6a39942478c431d32331c7108aab176e2f846e1896f19020e9c68b8c13188e29f44b5896912aa3aac5d98f4912aa33747898c13187a287c5a3822b01b620cc6168c6b1e2e3ab44e3801709922df47128b1b15721eec6894ead9d5a066c7128ad315622ae47138e171a262ed45be4ead9d5a2da42b88b1b16f93ab67128ad31572389c6898b7d0f762c6a7a4cf4912aa25ac55583a712da2adc5e484f51b413d267128f551e6e3d244aa896b19ba304c4ee8ead16d2287430682fb1e2e26b46168f511e9e385a756cead137e368474b8f569e93368427a87111e9219827accf59074e3b6c5658acd074e25bc4aa8aef01c2034c41f8da10cbe23cc72d8e2513ba38b27acc3a71db13d5e27a8bc89eab36843538f5395c63b527a8c729165e) (ReplayFast.packedGroup 6 0x41365298be9154a0e1c6098c43146228b462087ed12be3f1260ccc1318863f944ae8be9154a0e1c5198a2d1f8a30646115041a082315c5f48aa5070e2ffc8268ea3037a32f482a8c9f0a6631345f68f91028e3b1c0048cb720420ac40a084550c66412c65d8f1f1826310c5218a3f206a289c4af8db904a630e42fb8ddb20b2308c55c8deb16d236d4778841916762ff46dd505b95c22f125fec7511a5941568258b6713e2315c5f48aa5070e2ffc8268ea3037a14cc6268bed17aa32ec78f8c13188623440f68c79150e266c7e98a730caa0adc6118e1715723d22825d04118ae2fa4552838717fe413475181bd0a6631345f68f910b5627c45ea8cbb1e3e304c6218cbd150e28cc516904b1e3e410462b8be9154a0e1c5ff904d1d4606f46098c43197a2ae482a8f1f2082315c5f48aa5070e2ffc8268ea3037a14cc6268bed1f2216ac6098c4311a231e4680899b1fa629cc5fe895f1b562e5c22a8d8d08762e046978ae3034a302282acc9f204240d422a895f20aa3622825cc232096385c558905b18ae304c62188d118f234045f0899b1fa62b945398d2f1da23bfc5c08b5320622f1282dcc9f204240d4217895f17e641565b48deaa09b315c6098c431fca41044b6896b1e3e02c45f48aa5070e41345b3905518ae304c6218fe51e3e23445f48aa5070e31e454389f1133640f47e98a8b14e62e0432a82b71a5e308c5728dc520a6385a82ad055204240d41589049144e36e437c825305062dbc7638ddb001232dc6d485f720b2308c5548c2d035e35846b284af20b5413678f904118ae304c6218fe512ba2fa45528387150e27c48268f1f12ba315c6098c4311a231e44cd903d1fa62a2c5c28a731702294459d8d2f159a37ac5b48c98a09b4134810903508aa0ac45138d8d1b1236e481f8b6904a63e746ed8e170f76414282dc80f03c14166019905796863bc282acb671e3e315c5f48aa5070e304c62181ed197a2a1c4f88e3d193e2fb40de8bd51b8a308c32a81cf14e6385c5768ab11ae5414e0de8f1117a941465ea8c2317da413e6e28cbf997e3132826cc571826310c7f290411e3e2fa45528387197a2a1c4f88a33145a38f462c8c9f17da06f45ea8f911b8a16ac611904b1c2e3e745b48c199b1230645f9504b98ae304c621811717d234045198a2d160e3f067e0842f08aa36546c68b430876376a7e0cbe1172e2fd46d48ce10ea240068008bc4993336246088800a08327c462b8be9154a0e1c5ff90411d4606f42998c4d17da2f547ba8f73133a25546098c430cd232ec78f8cbd1932407464f90212092314c38e8da09933315c5f48aa5070e2ffc8208ea3037a14cc6268bed1f223dd47b9899d12aa304c6218669208632ec78f8cbd193227c462b8be9154a0e1c5ff90411d4606f42998c4d17da2f547ba8f73133a25546098c430cd2410c65d8f1f11a2045c63c8fd31f8629cc5fe8c2317721f7460b8d351f763f047524c99993e40840a3814b08aa3b1c7e08d8d00123a9481f8c98a03b3c7c62b8c131886234463c8fd3203a3f0a5fecc43157237ac5b4824b1b122e14618c80114a22cec6085041a0823c7c62b8c3117fa30c45b38c571826310c7f28f1f17d22a941c381ed1f66245c7ba8533037a37146118655039e29cc70c8ab115da35ca5fecf73133a2ff4825902120912ff66098c431fca2fa4552838717fe19a465e8c59193e3dd40de8f73207637141158bfd1845412e6098c431fca19a45f48aa5070e3dcc81d80db0456314c554837f18594126158814b18ae2fa42bc8baf19aa1f9c6ed4c31a08230c44ce8f731eea412462c4c31a082315c6098c431fca257478f866917d22a941c38fb3150e30c4810904908aa3dcc81d8d8d01b640fc6c48b691f3a3e2421d80f31bb61eec5544c319e3e315c6098c430cd22fa45528387197a28bc5188e3d18b2327c5f68f75037a3e447b9903b1b8a036c629857901e615446188db0a07f3c7c62b8c1318862fa44f789eb165634ec6278637124e2da47078aa31bd6285455e8d8a986330c46c6504198ae304c6218fe512ba3c7c4688be9154a0e1c63c899b208240f481f8fd315162e147b98a731702036c59d8d2f159a29446f58b691dee198c2818d891ebe195455450499eea14cc0de8dc518ae2fa455283871826310c7f28c231f6625a46618ea9028e3b1c4938aa3204210bc78f8917146628b45f98b690f763e746ed8e191656257402d8455007e10bc78f8c571826310c5218a591516094c21d85711bc2363c6f58ebd157a2ee48234fe592ba3f92823cce11b16411616c8ee8a0873dcc4ce903aa083315c5f48aa5070e2ffc6098c430cd2266c81d8f750a6606f4751903f93e2330c5ea8c571826310c4688c7913363f4c67c903d15162e046978ae31eee2fc281ec95d133626ac4688571138e37ac5688acd1bea0384768503b9f563dca81ccbb11b1940de4fd8c5717d240dc2d58d371b5618fc0c990331c8d40de62b8be913de27ac5188a2d1b96283c73b8bcb175232a46ed503397ee32a281ad0350b56051c8198daaa06b315c5f489ef13d6372c6e68cb7173636ac2098ec6a0672e34763503184a610ec06e8f2ca05f30e45138db8a05b2d1c2d58d32a057266c3a88bf115c640a67a980871da1409e4338d6097231ca416f8b90a04b1c6458150238812376a810cc5717d2)))) (q (q (ReplayFast.packedGroup 6 0x2a941c38bff13e23a8c0de8533189a2fb45ea8cc31ee61dac1aa8ea49afb294c6dc857906aa3f740de85331eea3dcc3b588971af93f765ff8fdd1b893ea67bf901d201e315c5f48aa5070e2ffc6098c4311a231e465e89f1145e28c47d48ccb037a33e46248bed1c7a40dc57181a517e1312662b8be9154a0e1c5ff901d1d4637147bf900f1826310c33489f117aa330c7b98955133a225c6298c491b413ea65398c19193e38f40de8bed1b8a3a8c5ea8cc31ee6225c6298a530af236e40e58b9d1b6215447c84ccba01e315c6098c4311a231e465e8c9f19963ea462b8c13188632f42998c9f1eea3e5c7b9505397fe2a1c4f88ea320a641426becc531859414603990511c2e0bc45cd8d3a9eff40748078c5717d22a941c38bff1826310c4368c79150e27c47bf8fc71d4632ec0de8533189a2fb45ea8ead20423e440a5842f0b56051c7638637124e0c9c5518d7d13e2315c5f48aa5070e2ffc75181bd0a6631345f68bd5197633748078c13188621b463c8d0b19f632ec5ff8bfd06aa3a9267dcc331ae22e045b5825319f6297c7244d7d94e641446be809d20ae29445c2505199762ffc039859b0f8a385c7528c2316560b7c63d4bfd950e220c267905b1c2d3326482884119913ab64f88c570a6631345f68bd5201e304c62188d118f234045f08cbd150e327c4cd8ccb1d5a3fb481b835f15ae2b345718f91178a302470b8fa90b5608bc3a88deb12be32c27e3ca53153e2e9435c82831f8d3dfe80e900f18ae2fa4552838717fe304c621886d0cd231e47d989171efe4084217868d17fa14cc0de8dc51d46337452989692086330c75490511f6625a46618ea9028e3b1c31b8dc5201e315c5f48aa5070e2ffc6098c4310da31e4685904b209a3ecc48b8883099e40c2826c35517f1414653990571afa2d9c3ac80730c2e356c70c8ea716d60b64550505796d20acc04e8c2320ae2e12685cb69013a40fc5c2504b965a294c6198c891701297e3ea8a5f18a540c682d8e1897fb315c6098c430cd23dd48214d7d986635745c0890515153dfe8078c571826310c468866918f2410c7ba8c591336332c7568fa9206e034c5678acd170237ac7bf8a8a979b2da46ad501da01e315c6098c4318f240745e68f831fca2b4c55e8acd156235f41de84e717fa315c5f48aa5070e40c48258c5306aa30b25feca731f562a2c5c28b8110822ff462b8c1318860cd45f48aa5070e28cc5169021029610bc6a98aa916de2d0c6cc8b671b292ff662b8be9154a0e1c5ff8c131886045c65e8d01193e38f40de8b6f17f2135c5fe4d7da01e315c6098c431f062b3456988b3066a21b463c8d7d201e315c6098c431f062ac45668abd1fca22cc5e6901d16da2fa44f789eb20622cb467e8d0b001218dc1938c37196e382c7078c270b5641448078b6d18ae304c621886d18f228cc5168b3f1b2e365475f8b6714b24132828cd45207e391c6d58a27191135f65398fab15162e044208d5b13ca2dbc6be4b8396862e0c2ca8e771ddd40fe5288c9996763bda818cc571826310c08b8be9154a0e1c65e8a871a0227c464f8e3d037a2fb46e28bd51846385c5dc8b33020210bc5fa8d7f0ea22dbc5fecc0913323b82825cb2d19fa002469a8d52a0ab391419350199772351282dcbb91845297e3db8ea6a09b30cc5c04bcda01e315c6098c791886266c6658ead206e034c5678b811516171c7cd501d98ae403c5f48aa5070e304c6218fb3122e3e0c4598fe5157a2b345589037203a3dd470c853318b22cac0de8dc518462f34826501da01e315c6098c430cd240748214bcd979a33f2826d00f18ae2fa4552838717fe304c621886d18f228cc5168bb914e63eac5458b8517022d0c6ca8b670fe630cc1de8bf8a03b20cc7b95037a01e315c6098c4311a2266c6658eda9d5b403c62b8c13188623446658ed8a0833aa46614fab8b8e271c4828af31bf93fd62d5843b1b5636347aecb9708a9267e4ae899f11a23d7476d8ed9159a034c6f58ff5170126a67b989a9029a3eaa803ca31145a401c620500fa01e410478f8c5717d232f44f88a31145a3ab481b901d1d5a403c5b390411e3e294c62b8c1318860cd44688c7917d22a946808be113de27ac66e904d048a1ae45d18e4d141e40845fb8663195236e45c08a5f0df21f0c5b784091b6a304420c8a1515b22c5c5888b3b1d4e34ac5398c190b8a316482d8d68a03b37140de85331eea31347b98bed133a2f5480e8c9f204209141588c411956408a756d00f20823c7c81b8eac9f7f27ec6688fbf1b693ab662b8c1318863f948208f1f0cd22fa45528387150e27c47568b671e3e315c5f48aa5070e2ffc6098c4303da19a47d9891713e219540e7837f14e6405c5ea8bed189a14cc0de8bf9201638645588aed1ae53ab66118dc5037a14cc7ba8c4d2086402c5f6819b1d5a2f547ce8e16a0173dcc1159042a02f2a1c70b8ab1202d30664cd8fd2a01f410478f8c571826310c65e8a8713e2403c60c8dc5037a14cc6268bed17aa3e4481b900b1b8a06f42998f751ee6315c6098c4311a219a463c89a520763f4c1158a7306aa30b2805cc9f2042402c22a8e171b122da47ce500fa0823c7c62b8c1318f228c4516900f18ae2fa435c8ba317ee198c6549018a01f310482684091b8a2e140de89c90a662e046268ca917da2f2c7c8851d201d) (q (ReplayFast.packedGroup 6 0x2f8454389f1133625bc7c18fe515022af45668ab11db634bc77f8ff109a63c2c5f68bd51f22385c5048b3314fa3dbc66e8bb90202371421781bd17ea14cc6c5874b178925ce4b98fd09eef3dac6e38c3d1eee310c6098d0f1f5e2fb47c8901d1f1e3f4c80e8f8f1eee310c6098d0f150e27c47b58dc7187a3ebc5f68f912066266c504895d17aa330c5b98f732016036c8298f6d209a03cc0cd8921134e41444b6896b156237cc6d08e971f6d414670b87291b1a147460b8fbb10060444672873520a137be72b8dee934f340457184d718113dde80e8f771f1e269c4e088d11ed6371c61e89a917da25bc6d18edb1db2412c0698ff8935340745b98f770d42414c3e98f8f134e19a44f88bd51f2226a45048fcf1eda224c4cf8fe5203a28247b78117150e28bc51880f306fe36bc651822916d230947ce8fbb1c2d267e6878c13133e31e261fcacd1db53dde7b58dc7187a40747bb8bed12de3f4461f8c27203a2fb44b78fd119f23e3c4cd88d11f662a1c81e8ff91d5a34bc5f88ad715ca32547c44c3f9ed6371c61e901d12d219a47d98ea91986402c829901d12de33e45f688d11f1e40f47fc8ead09ae2fc27bbd01d1f1e266c46881170cd22dcc4f8896f17aa3e446618fe514123f3c7b78a7d1eee3dcc80580db20a63db461f8d0f18263f0c63c8aad18323eec539902b057932563a88c9519f633cc760504d81e628bc51885511b5e1a7c4188b9d1c162fdc1c78baf1b1a36d41bf8ebca0572e4c5dc4c3f941240747f28f6f022e2a1c1bf80f319462da47ce8e171b1a30fc7dd4b7396e640aa825c57112ba2b3c5668fc1978637ba5d4cae51da137762628ddc9f9f28247e74ddd941228cc5188a2d17e6328c3ee8c37087639dc5d48ddc9b47068c3b98ff8a0573dac6e38c3d203a3e3c8158c431f5e304c5f68d0f1f223dac6e38c3d13e23ebc5f68bd5198640cc5fe8fd3933628244ae89f11f5e2fb45ea848f203a2a1c7e985ab1ed6371c780901d141229f466e8dc5037a14cc4ae8faf1a02368c16384531d323f045bf8f6e9b4716ac4cd848f17c2368c56b8ae715c6327460482b70ea240b26d1cedb1da234bc77f8b53188a2f1452c843b04a61d2c5be8da3004611546f08c9d022a36327e9ce1715623f4c2298e2516d215c43608b7d1ede2d0c5288ef70cc636245b38fea9fa72b94558899b1ed6371c780901d141229f466e8dc5037a14cc4ae848f1a022f847f68ed11a5e3bfc5a98c45178a296421d825316fa15c40118e25193a1aa406e8f2d16ce32925bfc6c115723892819cf6b1b8e30f47d78f01091e257432f899b11e6395c2ff8f6b1b8e30f457790331da234bc0708c670ae2271c5bf8e24a0a328244ae8f6b1b8e3c042478c3d203a3b6c6978c4518ce10ec2b880231c4a327455c82b71ede13146514b7f95a2396a819cd0115ce2b8c64e81a518113f3e4b78fce973327ec5188a2d0b562e646d5863f032640cc7b2502ba056282480e8b7f20a23dda5bfd01d1f1e266c8158a0917a219a47b989571ab141464b78fcea06b28bc51690349f272a647c94f77a03a3e3c4cd8a0911a2045c54389f117da25bc5ea895d1fca3dbc7bb8a09203a2fb44b78a7d19ba37140de85331fca3dbc4f88bd51336234408b8a87207a16ac8288c1316fe2e147e98a510f762d0c5398c110caa412a828d05112ba25b44b5896f133623446808be115ca3fb47cc8d2f1dfe30246338bc504322c8c117868f209a40742f390311fd541365c78da8a0a33f0470b4f779a1e304c63c8fd314e63ddc2b88fa51bd6385c55e810117724144599904c9eef304c4688c791fa634045458b811d5a3ddc604504da09a35fa5c7cb8f1d8140c61d590529f8328246808a33145a2c1c0e78fc0a09b2fd4217504b900236225e8cf7512de2f4252fc9f117aa330c821502b9ed6371c8158c3c97fb3dcc4d2903aa057309c80e8f8f13363e445f6896f19f22a1c7d988d1022e19a44b48ea91986410c81e8ff91d5a34bc5f88adb15ca3e248158c9519f632bc1178a9a9f9328d453e8fc899e71f0c2668db919e636a267dcbcf174e0ac40068c391b71262e65d896f1315342e1bf8ca2a0af1bec4338d40a06b1ca46c04f7f8d9636e2829c96f1529279e63c830309a6279a756c9a115c634ba828cf6b1a02290c51f82df0ea22a5460489a115c63b5c807cbdd0b6e34627d4c22319812a7e62b8be913de27ac54f8a53048a2e942d58a0e935327c45ea8cc31351360e2ca8d82a03b40747d48fc718ae2fa4552838717fe407475181bd201e3ea4609905114e63ab48298cbb18f233247bf8c4310da408481a814b144e415c6a98d6d0946314a828d01d1f523f1c80e8fa91efe403c62b8be9154a0e1c5ff8ea3037a3ab45968cfd001234d465d8bff1aa6314c21383551d493e5e3c68db099972ac46f54fa9a03a3ea462b900f1efe304c6658a73204209145188a2d02963e5c6208b69056231e46648c4310da2fa4552838714a640dc6558db912be376c2bc859520a2314c61184a30f8a35b2828cdc5037a14cc7ba8f73112e37ac55c8aa89f2f2fa4552838717fe28bc5188ea3197606f42998c4d1eea2fb47b98f91112e314c806c579201940de5188a2d14a61fb4624c2450d72316c5fb8ec70df236e2665d01d1f523dfc8078c5717d22a941c38b2d19fa00245e58d7d17d2) (ReplayFast.packedGroup 6 0x28cc516898b1ffe26740a385ff11e601347638e2f1d2218dc4938b9315462dfc7b7901717e62da43dd8e2516fa2b4455e8ac5159a2ac44e38d951c2e33a458b8d8b19c206d40708b491e1536ce5048409195638527cbca2f146215447cb4bb597fa28247bb901d150e27c40cd822b01b6414c7b68bb501e628246858db2976b343c6098fdf18862fb45298bd51fca3e747b78e171a762ed4004863717963dfc70a4b7392de3f42685ca53001218dc62d8bcb08aa36e46da86cb081238526d9cf77028e3b1a5feca091eee40745178a311316051c06d8ec71eda00242a88d350af236c24b8d01d14122f447b989f11f5e2fb44aa8bd5091e28cc516897111e6013476f8b7f1d223dbc80b8bf31726198c6c449719f5e2fb452f4f0b9af22f1280bcb670caa073c80b8c9c9f9340746248a0917a23dcc334899d14be2fb44b989751ab2254c0f084f51aa1284e5098c7092eb25d47e84f65a0b23d9281dc6691ee6267481d4fffa03a31245048bd11ee6262c4ce89571ab131267b58dc7187a31247ff8fc91e1531267d78bed1f213f2680e8f871ee63ddc7d98a87171227c47e48669203a3e1c7b98f9117da3f7c6878c4912e240747c38f7301b62ff451a8a3717c636d46e2851d1a6a36ca5fecbed203a25c453e8cdd1b8a06f42998c4c989340dc4ce80eb12be36827e4cea9183a2fb47ef8d0f12de25547e48c49033608ac7ce90531c2e2cac805c729189d31265298f77146228b46248c40a06f40dc7bb4fff9ed6371c7ff8c3c9ffb2ca47fe4fff9f222fb47d7866920813c2e80e8f871ee62a1c5c489f11316255c7858d0f18263f7c6218bed0cd23ffc60e4f0b9ed6371c61e8f0b0cd240744c585d3070e3ecc5438b8913e225a47f28ea9183a330c805905317fa28d451b8be31a1637125fecbed12de407453e8cdd1b8a06f42998c4c9e173ebc5f68f909fe3203c6af4f879f663e1c6614d0b9a16308a5cacacb159237d2820cfb312d241048214f77a03a3ddc4c58b951fe22fb47c885ab14a62e925cad01d1fe22fb47c88a0913e22f546618b951eee262c5178a311ee63c2c44b8f6d0aa2294c2bc8db110622fdc6dc4f0b93e23fc45f68bd519863dcc4aa8f0b172a25bc80e8f8f13362ff45b985ff0cbe027472b8fa718cd3c2e7f88bed1f2228244f88bd519862e547b58dc7187a40747bb898b1f1e174c1c38a2f14620c0c269841b14ee3f1c78586691ee62ff46be889703963db45ce900c9fe32e544b78f6b1b8e30f480e8f8f13363ebc7f888d11db63b645678acd01a63e047fc4b9592de40747c78f77133634045f08a8713e22e545048fd117a229f45f68cdd17aa37140de85331c7e3fa480e8b9514122f447bb898b1f6e2e5480e896f1fa2282471f8c11091e25544f88bed17aa3dac6e38c3d1eee262c7c7899b150e34045188a2d14a6414476d810b08a63b7c62090070d722e8c5b38bf70cc63fac6548db91b6a385c6228b7116d613ec15b80d31a9a34542e28c9c9f6f2e647b94fe99a1e304c6218c790cd2234460c8fed1db63b645398e1715ae2b6c5718b5301a62f146048b810e9603741178d9d047a30d46578f731fd22ff2608c955203a3e3c4cd866911a23b6441f8da093af2b2c06980e119d227746334e3fa03a2e545048bd11c7e3dcc4eb8c111c7e275c80e8b9514122f447b9896f14fa3ddc7f48c429823304c687895512de40745048a7d19ba37140de853313e23f445f68bd51ed6371c61e8f7713163e3c6808be1150e28c45168c11091e41447db84531dbe310480386b916ce2fdc6548feb188a385c0aa8e969f6f123c4cd8d2f1dfe3b446228bc516a6296421d8ca904a62df40e58e490046037464e4e97856e32727f5c955203a3e3c4cd8fea9dbf40745b484c51c4a269e55c8f6e982340747bb898b14a625544b78a0914fa33746e281bd0a663f447c7899b1a022f845188a2d11a23f2462082450b861ae45d18e4d17ee198c6548db91b6a3d9437c87c30af228546088f6d162e2c4414a8d2b20a62f144d38efe9c7f40747bb8fc71315275e80e8b9514122f444b78f8f13362bbc5fe8f730cd217fc32f88f312aa123c72b89d712de40747e88f6b1b8e30f47c790511a01275e6978ed118ce03844eb89d919d22b447124b95a03a3e445f68fdf1a1e40747bb898b1ed6371c61e8f9117da3ebc7d989691d52330c5ca8a31145a25bc7b989551f9231045d186630d722fdc2e18e3f200e36d420c8a5319523d7c76f4b95a03a3ddc7e3898a9f772b8c76d4ded8ea232c280acbcb2029356e51a8a371b69262e2e9838717fe3a8c5f1898a9fa71d2c7224f77a03a3e3c7b58dc7187a3ddc7e9848f1e023ebc53b8bed1f2222cc5048d5b077a414c4ae89f117da2f547b58dc7187a40745438a33145a266c6f682c708a6399474c8e2515a62af455c8ab120663dbc70b8b7d16861fcc7dd8b951b29356e45989f11ed6371c61e8faf17da2f5453b8f01091e37b450488b312ba40745438a33145a114c72b8e651c4a169c5698abd15722ac46ad8d5d1ede385c5b5829f16ce345416c903315422df42cf8b43172636526a1cd4300f941465738ae3193a06946044b7397fa3dcc4d28c3e9bdb25744cd8edb1db22b3c56680d31a8637b46339033938e380261fc65f11e6395c61f8e249fa723447bb8f6b1b8e30f480e8f8f1a02))) (q (q (ReplayFast.packedGroup 6 0x30744c280db18a630b426b903b181132f662b8be9154a0e1c609901d197a0e9c71e4cbd97fe40745438b89197a34044f88bed183a103464f81bd17f2135c81d8c0895a31a0478f500398a63b7e38e8d4e9a173ecc7b98cc312d23aa281dcc43022e2dbc1aa8ed715d629ca69bc5b716053d962bc8c529e570adc7954fff90ce133c6b04d5d8e323f6e4e28ef498ef073c5f9505ba0b629ca821ca87171227c45ea8c1d19863dcc4ab899d130931264ce895718ae304c6218669150e2e244f88ac1138a261460e8bed1c7a2bbc7b45037856637aa5c6c5ab1652179c5d08b8d1b513dde4c481171bea06d476a4d518b56322c5c68daaa03b40746a88f7716e640da7bbcd511eee312480e898b028e16ac4fd8dab03262e6c53c5037950e35444f88bed12ba40dc4598bd512ee4074680904318ee385c5588e2502221aa43368fdb150e35444f888b312ba2f5463b8e1715623894354841f189216ac7bb8147077a220c6ae8d7119a60c9c5b58ffe9fb7414c26b8c0913322ba47ed8d071daa36b4480816512c531de2478d51189216ac7bb901d148628fc6458009196e3a0c6d58da90ea20b7c8298c7716ee34b2821d037150e35444f88bed11662f545048c491eee40747f28f9d1ede385c80b904320a540de81b901d1f9e354281bd037203a34044f88bed17aa25747b290531a6e3544504901d150e27c45f690371fca3dbc7b2905317aa3ddc62490172076385a69bcc431826343c26b8c091eee35446248a871332051c2d58ec70012316c65b84551b520b7c70b8b6f0bee2ac469c8d8902222da4712501785be25c281bd03718913d966a88a091eee31247b58dc7187a40744ae8f651886304c68790171a6e31d43b2843b1d8e3efc6858c5b098a3b7c79c84551ede0bbc6c6886716de2d9c0d78d60a02f3d946218c131a1e3ddc7b58dc7091e2a1c6a889f117da25745ad8bd51412312461e901d028e16ac7638009196e2f2c73c8dab1b52289c6dc825318ea274480b8e1715fe2ac40d28c9d15da0eac6b988430d5239545bf8e251ede2da480150179eee31246a881471d8e00245e585ab196e36ac5138db90f86094c62d8455124e30047398d2715463a0c5218a3f165632546828d2d1b1a2cec27d8a151a06362c62a8b0f1a553d9654389f117da2f54821903b1c2d2e0e6098b8514a62e0a81dcd511f3a2da47d28a09203a3f947b78117189216ac801cd51141240744b78a7d19ba37140de8533189228cc516900318262e145a1903aa007343c80180090c6e0c9c62d8cb7172611546d58bf31b6a289c21d8f64a0873544504901d1fca3dbc5ad8f771892290c51f85ab1916002431b8cb71d062e4c6d48bb90ea234b24b8cb2b1916321463d4fff9692391281dcc43022e3544504901d12de29f466e8dc5037a14cc528900318b63bc2641c9c51e6931de4598f771aa231244fd8c8b0c6e382c5c9895f16da28247b58dc7187a407464e8bb91ede351443384cf157240fc6f98b7d190631da4d3cf6b148628fc7dec5b71e4535466248d51206f40744c589fb206d2eae69d82df175535467b58dc7187a35447d78bed1f2133c67b58a43147e34fc7508be69b6734ac7744d51989227bc4f58a2d1aa227ec5298db3001218dc73b8cf11c1d36ce6d98f771f662a1c4598f9d1a763e226a8ca871f6636cc08b8c4912d625b44598f831f3a2b3455b8f8903c23ddc5958cf91f2232545f8899902ca3b52675c5b719d53ea65908fa8a0073ddc8018d009b6740747c88bed1fbe36cc6874a5f95d23b526d9cf9119f2045c7bb89ef13d62f4431b8c5b08aa356c7074bd197da3b1c67e822316522a6c6838bf09f432a1c68084d705be30247c28e16a0832bac3558ed6989340747c38f77189241047b988971e723e840a3855117a13e866249041203a3e1c7b98b6d12de3e447d08bed037a14cc6264bd19eee28bc51885791b62052c62d8ec69f0f27c46618f8717aa25bc7e88beca08340748208a0917a23dcc6d98a5f0cd223cc7b58dc7187a2554504901d1e0229f466e898b1aa2002473b8bcb1f7a32ac5b48c75134e38926a8cf77028e3b1a52fd01d208228245e88f73133a297c6ac901d17da25cc4ba895303c213d46a849a78b2a269a6c1c0731ae535766458cfd1c2e2b5c55888831ae536ce80e904114122f447b98c491ed6371c61e8f77150e27c44ab8db30cd217fc4798e5f091e3c047d7807d17da2f544598b7f1c4a3dbc5698abd1562385c6ae8d83085e316c6454db39ed6371c61e8db3203a41045048bd1207536ce7d78bed14bd360e5dc8d83193a2df448290329abb2db47b58dc7187a3ddc5198a2d191618dc5c98e0b177232746ae8b6717e636545318ebe9abb30cc6ae890518cd2ed655b84af17fb2abc6f850419ed6371c8208c3c9e73174c1c38f38a0833e445f68faf0cd241027e4c59b108235d2801d00317c131267bb901d146228b46248a0917a23dcc7e48bfd176a051c76380090c6e39dc5e58c4116d236cc6878c13188625546f58ab91ede16546558e149f9340746248a0917a23dcc7b58dc7187a3ddc5188a2d1f92310c6098d0f12aa3ffc4b89043028e23cc7638edf001239dc6204fff9892282480e8f6b1b8e3f247808a7d19ba37140de853317a23dcc54389f1187a3ebc5f6895513562f546218c131a1e123c7bb8d0117c2) (ReplayFast.packedGroup 6 0x310c6098f17187a1a0472f8abd15722c7c6898b3f168632744828b7c9cb3396468b8f131442287450f8c8b18b611540048e7b1796249c31b8147165628ac4aa899d14fa2adc6398b2b145634846f28b1f0656344c5a18e1514a63222639c48f1886304c61e8c73156e25543408f5511e6388c712832b013a344c5be8b0716862c7a639ce3f1e2d39665e48f571e26396450e8a1f052a31ac2a88c729cb3328433485ff0cbe123c6218e5918263c5c61e81a5193a166c5708d9915ea38e2628c96f152a322c62d8455124e349c0048e7b186a18dc0a38b2b176e26745f18a7d1a2e2efc4a18fb315fa287c50e8e9517a635e453d8f1d1a0e395432f8fc91e2e1ca46288e1514ff10ec6c64fc992aa1a046d08d59168a212c7e44d7991b63c12638cb07039e35fa6a5c32b1c4531ce2bc85429eaf3d5c6358295101e32842ff804d1c6a38dc7498c731aca352c5b38d8c9eaf03cc2a88d8d158b069c6e94e3f9c7e17fc4798e351c6e388c639832b1a96344c0e78d8c9c7f26745298f5f18d6410e38e90429eab36846ac8b4510963f262a1857918d5397e68b8f1312aa2674757848f1886304c78b8c3d0ed635642ff88f31cbe389403e89d90fc606946338fc9193938be4aa896b133a25bc7d98cc51eb20e9c7178cc5074e25544b5899d12da2efc7aa899d1eb2331461d8bb717c225b45df8a7b1c7e3cf45c48c8112de345c7898b2f074e25544b5899d12da3abc61e8ac5047a3a545e98fe9058e37b46638f569c7f250c49e4e2f952a267461d896d177e3d545db899d12de345c53d8b2f11b638bc5448333179e30d463e84550ec23a545e98fe911a2403c3948e3f18e138be5db8be112da2efc4a18c8117123cf449e4f559eaa2f2427a81651b4238bc7a94f55933a3d5441f80871b4238b4717cce500993ede27a8da09d2b0bd46314ac5891e2f2c0d28ca9193a3c2e0aa8c449d5f25544b5899d0cd23abc7abcf571b41403e7898c4318263c5c53b8c3c9fd32b6c77f4ded956e25544ce82c708a6331c5578e211c4a356419589d90ed626b2757cab7157e25544d5899d0cd237ac6f28da11ab22764195863b0e221dac17d89ad1bea3abc1a34c63944228746314f5592a62b8c4ce8ed1058e3a646638f549c7f28546c64d05973e36e2690cabd160e37941958d129a9729f45b580f309f631ac68a871d052a07fc6a5500d9d5230ec7b58bb717c2370c6be8c3b176e2f844b68bbf1286403461d8bb717c23ecc4fd85ab1b5624b454689fb176e34845228a410b5627ec6d5800d1ce22d3c5f18d05204540368068fb313f630ec5f18e3f0b5627ec50e8ded1e6e25bc68b8f1314fa2b8c7f485ab13f628746f68f3715c626644b78d17201e083c5628f0a9fd32a5416f8dab0c7e003463e8aa3130a3fa4468810b058e114c39a848f18863a546098f17187a29dc7db8e2f12de2d243a582d917a634544298d7914fe2b1c42a8c67136602744e18e269f6f33bc5b38aad0b96327457b8d99054a26ca7f4c5ab13f636ac31f8c7d130a003455182df143a37b479b8ae3133225bc68b8f0b1da6083c78b8c131fd2172c7bf4fe99886045c4cc8cef0e962f4c4298b6f19b538fe6a88cc4a01b32045c48f3d127935f65498e171e0e32027d3cc4304ca317457b8a729eff304c63c8a731e2a05545c04f0b8b5627ec50e8ded1e6e2b8c4cc8ed1130a08f465b8daaa01f29145208f171826310c08b900f1dad2b1608582c71d323f6476b4985944228745a9835f17a61d2c5928d2aa04716ac4fd8dab172e11547fa90231b1137b65978deca007192c7694fd98b6e38e2568ce110c6d3cf679e8bbc9d5330ec5554f6b977e250c4b58ced1279333679e8ccc9f67174c1c38bff19763a8c66e8be312de29f2685cc3b176d351601f8b1d160e35147784cbd997a342c80e8fb3150e3dac80e8fb3150e27bc4f58c5717d23e447c48dcd17da2e6c4b48ea919863dcc1d38ad09ed73e1c7b98f911f1233e45f68fdf12fa1a041d38d0f1f1e2cac5f68f6b1b8e30f47d78117133a262c5188a2d14a6322469d80091cee2f2c6208db908122dbc2bc8f390e3a3f647b58dc7187a3ebc33490429fb3414c26b83551fb1410e14a8d4e95a334ec71e4c4998ae40ec6094cbda03a3ecc4b48ea9198636c62cb8f72a04f1bec8134f3380163cca7eccbf11fb2312a685cd0b203a165c7d98f73198625a47544d0b9f662a1c7c48d0b1b62414c7c38f73203a32f47ef8c4913e22a1c5c48ad1183a27bc4f584d70e52410c7c78b2b189e33f451a8e0f0c6d31263408d0e997b2fb47c850439ed6371c61e8faf1fbe33e45f88ae315de26744ab8f6b148628fc7bb8ea1138a2f9a568cfdf203a27bc4f586f1081a343c7c78729165634ec6278b9b146a37326d8cd0b1f0e3dcc115899d12ae3dac6e38a2f14623e445f68c3d1f5e19a46a78b450e3a3ce42bc8db10296316c56883a720392b4669d8f8e9a173ecc5438f891a162b446858c571826310c334901d0456410c65e8c5717da313429981bd1b8a255c6098c430cd226741158be9154a0e1c6248b2b19fa316c8249002989308ac5218a3f18922f745ef4cbd8d023c7a568d01d15a226744ab8c5717d22a941c38c13188619a465e8b2b19fa316c8248985189a14cc0de8dc518a6036c38e8d4e930b255c6218669150e2e2468089f117da)) (q (ReplayFast.packedGroup 6 0x34ac78b8c7d071e36da809cf3f1e0e3e2433489e9127a2a744f68a6f202627a449e89ed1e7e29bc7838f890b2e26cc0048a1d0ba60e1c760899d19821be42098a2b1b8a286c50f8333174e2e745298dd512be368438e8e2e9d833b047aa8b011cd236fa809cc9f15ca14f44aa90129bdb2c8c5948bc5193e0d7c4cd8dec93b7316c22a8d5a9c5f34746294e9d94b6297463a811713322ba45b78ed69bdb22045d44f599b8a33744b78a7c9ebb286c50f8b3514ae3842637ca21143a287c5f58c7d1eb62a5c5088c6e937b27ec50e89bc98232d9c4418c111e2e104c7ae4e1b852e340a690cfa91a5234aa4d9ca1d186a3d544d950079ae621cc6d64ac795d23b5c75089bb17cd400e1af90031dfd338e4cc835f1a0e338c76950298ba60e1c5ff896f14fa282c506893d1e7a314460185329e7b3cf44a08bbc98a32e244b78969189a29f45f68a0918393dae4cc8ed692b32664820496394aa01943264f5d93f62d7c7ae8daa9c67266c2ff865f1c66395c77f8962a027266c33488d120252646574899915662afc49d893703da045c6d68d731dae341c4398963101a19b472e8efd1cb626ec71489911bc9415682a8c8c9a9b25bc53e8bbb150530465b388831e2e323462d84551b1131ce4ce895301d6131c6d0500da01a31cc50e8c3b15562edc6be896f156225b44b589ab17c62efc7d98c11198a2b94440899b1a9a3044662899b201a22046398a1d18762aac5db8d7d17c625bc53e8ab11f6625647b58959133622045728ab118a240a456390071a423d227b5ca7b1ed63314440899b15ca24dc70d8959157e25bc68b89ab1eb236846ac883f0e3a1c445d488d1058e37b48078e9d132a2db47174f6b9ed616ac7f58f4916ce276c7f482c708a62abc7128b5716d21e6c6898d491c562a524edc96f17a6276c5918b8f152935365e48d4d13362204572896f1a2e2ac45f18e591fc6045c72a8ce51ed6210c39a8f491db62d9c811900e9a9b29ec6a6899b110213d44aa8cb50cbe3ee44794d4d9ed616ac4fd8d4d13360c941af8eea9a9b2f4c5918b8f1a9a210c3548feb1cae26346978edb139e3be44ea8e289a9b0bd45728a1b143a287c7a48dad16ce21cc5a48d151eb608f41e78e4d1cf639fc34685431a9a2914535878d14ce3b2c6c24d4d9c2a2cd452b8e849a9327ec2f38b8f1a922c5458b892d1726364a7f5d0070d51276e49b888115ca2ac44b48f491b5a21cc37d888312c6276c3364b8f93f6179c5c78d48a00f22047dc88429a4322044ac8937133625a443989631f722032563c99b15ca3bac6d680871086395476a4c11a01a31cc61d8aab176e35f44b6896b177e3ecc0a38c11187635f40a38fb3158e16ac4fd8d211b552b1e7d9900d18e62b1c61d8d7d200e2ca40a38a1d1eaa2e9c4938cc0a00f2ca40a38b4b136600246604c119792304461d8d7d028e40345558fb31fc63dac2d589fb1a4236aa608ca7b182216ac4fd8d211b5530465948c3b1afa051c50e8b4b18223d544d98009198130460a38ba7124e3302713cadf064a36b27f1ce591caa197c4cc8fe29367287461a8e791e0b2c047824ac7987635f40a38aab1e6e38fc7b585ab13f636ac690c19317363b1a639cc3b176e2f846408b8912da2efc79e8943127933a60708ce89c572ac44cd888112b23fa41638453155e18ec715502993320444229902893b7256455f896b1356388471289ad13b62af677c8e289cbf0d3468a4c219886304a70dc65f1eae395c7f44e3f933a165c4ac8abf156226ac5748e3f1a0e044472a8e1b1c4a388c32f88431b42352c6b987110f3630846744e3f95d226742cb8959126e2ac44b48f571b421a9c76a88031caa38cc4218de8984326fc6104f57956225a42ff804d1c663a446f44e5993322ba47a54de394e63c9406e8d271bc53d561568f049eb7288450e8f5a9bf70ab476049bd9652179c6534ad5944228741118b211f52249c7358d271ddb2a5c695808d1dd9396e76b89b91c5537a66b98dad10e6258a733cae915662afc7338de91cb62b544de8dfa9dd72b947758ed09513045c76b500da01a30ec6be4c5195c626646838ce31dfd35f64b48d7d176e3c1c5f08eab171127764fd89389e8b2df40118c9c9fb32b8c4cd810b058e3a647ec8ed69d5f0e9c468866912aa25b44ce8eaf1e89352e4aa899d1b423564388876b156e2afc4d58e211c4a352c67489dd135935f64b48c3b1af92b0e55d8d4a990b321467a4f1b998630ec78d4d7b958635ea717c0150a493c665c48f19190135f65dd8b78a01b3aa461d900d176e2f846e18d7d187638bc6288b5b1c5e322c4938d271546002473d8e791796051c595895512d626745a38be3187625bc53e8d1712da2efc4a18fb315122d3c57e8cd7143e287474a8bd31e3a341c0888e550cbe3d544bd86811e2e31c46898d4b1792328414a8c6b14a63d7a544ce2f1916316c22a89271a4e002473d8c351736051c5958c3b176e25544b58be312de29f468b896d177e250c7d98a7b16162bf45448e9517a62dbc72c8b2b191600245b78c5b08aa2f2c5cd8927028e28ac4aa896b17c629f45df8f571916002462d8455179625545f18a7d156e38fc55b8a451482255468b8bbf1cbe1a0478b8c131886379431d8bdd1a313d5e5e48f571a2e3c4c5108b0b157a25543348ca1052a3f9c6354abd891e) (ReplayFast.packedGroup 6 0x3cc5578b2b1456288450d8b07098a073c6c384550cc6316c7298c9316012abe689800b1bce2abc71885891c562df42048df11a752e3e5c78cc49c5b38b453e895b1442286c50e8a1f14562cac64580090c6e39ec5828e851f9219a47998edf1a2631ac5838cad1602384a7e4cc8b18b611540048e7b173618dc59581471456267453e895b1a2e288450d8a1d143e308455b8abb1dbe3f246358f170aa232b40798e151ba629845328d8f0616384a716ccc51c5a256c1d38ab71e3538b6577899d074e2adc7168ab71a2e30844ad8a1d11e637547128e2315c62da445984af1e6e3c5c7a88a949c5b38b46088f3709ae2a526f7c9a512b62adc1d38f1a98ff2cac5108a1d0e9615346958c7f1b1537c65d88db496032d0c70a4abb965628ac4ad8d17143a23cc55d8e231a2612bc5838a95160238ce6bc8f36926f28ac5108a1b1686165449b4bbb9c2e2eec6e14ded987635f278dcf591bc92f6e5ed8542926f394c7784d79965635e446d8c350ec231ea580cf13184230f42478a2114362914520865f11e6395455d8cfd1a2618dc7098b3f193a2bac7918ed6932b40a468b8f13153a14cc4f4893d13da3ecc4ca8dc519ba29f45048a5b14ba30f463a8c4d17da1c1c79f8b0114dd26564ca8ab316963ecc4ad89372052345c78989e9127a27b450f8be3187629f478d89771d5229bc4ce8b011bda165c2478f37187a38cc0a38b29136600246604e33998a2b947198df11dbe36845be8c6b107e37bc5b48b1a9e3740a44f4893d13da3c6c8148c3b1e0e2acc5c48fb3145231cc7558bb717c126567d990291a2e3c4c54e853313d224f44f689951b8a337453e8a0914b6297461e8c4d18ea2fb43838f3f19be29ba4cad02913d224f44f68ea9132a165c5374dbf9b7e3c5a78dcf1b14dd265681489e9127a27b47d98ea914de26745fe500395b6400a6f8c99b15de256c55f89c70ae237bc6f880e11329396e4cd8e5aa047094c7638c871b712e3e1d38bfc9faf3ea45908fd69c570f846de4be599de2f946c34df39b1a3a3e0198ebc990b051c6308b2b190928a64ad85ff11e628a47114e3395ca013474890071c6636b26f7cdef1da1348655b895b095e34846f34e5b95c62adc4d5895b1102396c7478ead1da237cc043857114be319c4014dbf80e222cc6f94d33968e1ca46994df795c22f4a716c95b133a368438886a7157e2b8c6fb8e2ca05340a466e8dc512862efc49e8dbf1e7930464ad8c109a93266c7f44c11845635626f4cf3d12793e565a78ae31f293a3e6728e911d1e24dc5748de89ddb28ec51b8eec9eaf3cf449e4e699566256c7344e5b858e3a646838e5a957b293c7734e5b95662afc49d82c708a63a6472d8abc9bab2adc4ae896f11e637542b88e2497fb2adc4ae8bfd1ab223cc71186f31c4937b64ce8ab7157e25744d5859715d237b457489370cbe3d5c72a8d069bdb368435387111daa37de6fb8e2302212ff655b895d033624845fe4a29868238e26f4cd071bd12d7e3948d869a4333ac71c4dd58bfe197c72b8d2f18cd33ae257895b138a33aa55dc95b00162aec7114edf933a036c76f4dbf98763c62734c4af155d37de4ce8d591b420c843538df719ca3b524decc3b1e313d66334895d1eb12c063348ab712ba165c4ce8de51eb337ac3c58d58940730ec56e8ae317a633142a68c609b27365c5018d9299bf2acc4ad85971bca1bcc6f54c9b9652326a806c62b18253ece7d9900d1b8a337466f8d4d1eb22c0450f8a1d13d2286c4f68a9d1e2624f42998c3d137a282451a8a3b14b629745418c75189a045c5f687071e7e39a46e289bd1b7e26745048a9d0a6633746268bed0e0e3cfc52d8cdf1e263ed461e8a5d18ea19a44bc89ed1a9a135c54a8e2f1e2e37547578c9e9b7f2a7429989bd189a2a0c6048a9d0a66371466e89bd14b6337c7898fb5187a297463a88d1022e19a45418be112f228ec51b8a351436287c6a685d3070e341c5e28b251b7e26745718d211ea536fe64f8a2b178e36fc08b8d07133a19a466e8cdf153a14cc50d8a1f14562f1c5af8f1714a628a44af8ded182136fe54a8a5314523b244af800920862f2c7f38c529cd329bc4fd8a530a0228a41228a2b179e327c657899b18122b8c5b78ed6960340346e2902919b938be3b5868112aa35626eacb2f13b7276c67e4e9d9d3a36e2791c2a51e453b065e38b5e99b72b7466d4d21810e0e9c7684c119a9e0bcc6d04b5f8e5232345d88b5e937b371466e896f14f93bfe0b28fbd1dc532b62a88caca027102464c4ded933a045c3538b6f1dc53a766438ec899b7214c66d4eed8af23472821c99d20853d668068fb31eb240346e2902919b928a651485009c7738ec63e8eec9eb3371466e8cdf1e2630f454e85331e0e35347ac8a0914b629745418c7517c231344688bed0e0e3e2474e8c091bda2a742998f59189a2a0c6e28cdd1a9a3c1c66f8f131f6a30f45048bed0e0e3e2474e8c0914b6297463a88d103da2f8451d8a37146a288450e90131dfe28247838a9d0a6631345f687071f12296c66e8cdf1f6a29745418be112f228dc51a89bd152a30440388f1713b633f2608cf07153a14cc6268bed0e0e3e247898c3d18ea07b45108a1d18222ac46698d7316922b7c5e28bc71a413bfe64f8ae513362ac44408f491b5a3bfc5d48fed16ce2d245e28b531efa))))) (q (q (q (ReplayFast.packedGroup 6 0x25b45da8e250cc21aa47138bd318de0c9c64d8cc5034a3f02711c4af1c460bbc6b04daf948a03cc6d790551b1a02245ac4d43956225741de88831166350c61949db93b637bc5048995158e0ac46548dda9f832eec2478b7d1e8a32745db89c715e62f847b0895d156215c47e04dbf835e203c6b24ac7972e16ac4fd8daa93b740a46f7899513f63d7449685ab1b5532364fd84091b56285c6da494d877a220c669894d1ac92b565948f5d0c6e33f24d5c4d7207137be6f78bed0e0e40a47838f89132a40e48148d171e262a747d98fad135630ec6e28cdd1f6a29f452d8a5d187a2b547898c3d14ba296c54e8dad191a327a56aca951b5a327c5948ad500e2276c78b4ad59faa35e47db8be103da2a742998ad5178a2ac471349aba0523edc5db8be0991b28747aa8ba7124e2ca42f38c8d082632ca6d6cae511a2266c4408fa51a5e3dea754c8af051e380a81cd03920523aa45048a7d19ba371461d8f371e0e2eec08b8ae913322dbc76b5039a0523aa45048a7d19ba371461d8f371e0e2eec5748d17132a3ecc6108bb717c22574558903920523c1c7548a0914fa33746e28c3b17762edc5f08ab11f66257468b8f13187a3cdc574896b12da25dc4ca8b5b1b5a2ac44ae89ab1a2e3c4c6108c3d12d625b47ac8a27158e398c6728459128e36fa6d6ccc513423d847f58dad200e35cc52f895d1006044472a8ce51ef22dfc1bd87351d22369252fca5f1296396c3305039952a40e40a385ab14f2002465b8e7915fe36a281cccc513423d847f590071ae634545b388831e2e13ec6c6851d196e39e457f85ab1b51251e2d58147091e2ba45048a7d204631d46228a790012316c65b84551b522dbc2fb83551b1a362464e84fb0f763454689876f0b8a399e57b8d68958f26645228a4114be396468381b50cc22b1c6f38efb1ccd3d662d581471b56064c5cd8a789f6f3c1c7db8b889f6337bc6048f3715063ec461d4ab39f7a3b5a6becc3b1af93aa66f78bed0e0e40a468b8f071f663aa46e28cdd1f6a29f45418fad1f122acc6044ea9987635f271dce3b03952ace08b8a451482266472c8d7912b62acc5638de495a3286c50f8cfd14a62b42553cadb154d3ede4b48eaa932b25bc81489e9127a27b47d989951f6e282453e8cdd1b8a30ec754896d14de25ac3308f59128e26548148fb7141229f466e8dc512da25ac33089e9127a27b47548a6f20723edc81489e9127a27b45048a7d19ba37147548a6f133a3edc8148a0914fa33746e28c3b12d625b44a389950cc23ecc4f4893d13da3aa45378bc32052345c3348c21141229f466e8dc5187623cc7d9895716fe1a0478b86c115723c4c61e8e1f091e2874509865f1caa30ec5958d071e962f4c501854d1a52318a509cf3714262a5469881a519392f0e5048a7d1a262c1c68b8f130cd2308461e865f091e331c5958a2b1442286c50e8a1f1786344c583865f1caa19a46108a451482341c77f8bd3155a31fa5e1cf3717862c1c68b8f13184230f42478b2b1456288450d8a1f14a633f449b80090c6e316c63a8b7d1d0a384c22a8765138e15c40d2837515b237fc64e8e9d120a3b0c78b4bc3828e322c0048637124e39ec5828e13154606947088ad9168609f464e899716fa150c5e18a11120a362c0e78f16a0732cac8148a0914fa33746e28c3b1f66255c68b8a1d1dbe3284635883304562a5481c811718c22f4c6838f371bf62e9c4938d3aa0732cac6108f1701e61ca481c8cfc9eb333144d2895709ea3d641d38da09eb3269468b8f130cd217fc32f848f1caa395c7ac8c3d074e3cdc74881a519393a465738d2f1db6008c6334c61965615346318c7d064e31826f6cadd1bd9284e5958dfb11b62e9c61a89270ec2284c6304947932a40a47db8a0914fa33746e28c3b12da25ac3308fb313d224f44f68ea914de255c7838bbb128e40a44ca8fb7141229f466e8dc5187627a449e89ed1d5229bc7488f07177625b44b58661133a13d465a4947998a269429e89470cbe3ee447949479b42251c5728ab11fd636b2748cf07177625b432f804d1caa3a445db896b0b2e2ac43308e2717a62c842a68ec5001226cc72c8a7a9f6f37bc5f68707132a40a44f4893d153a27b47d98fad1e7e19a453789571af23edc7608c3b1b8a38b466e8a7d1f6a28d44ab900b194138b664f89a5074e13d46d04ec19a9a33746e28d7ca0172cac68b883304563c5c8058a949f6f40a44ca8def17da1c1c4f4893d13da3cfc5378f071f1226747d686691f66255c814896b12da3eda6bcc96b12da19827acc9a515c63d2a6f7d029153a14cc6264fb78b2e3edc3304fada052345c7898c3d1f5a29f466e8dc5187635f26f6c7811da926568148d171e262a7429989e9127a3c1c4f68fb3132a37b46e28cdd1a9a29f45048a5b14ba30f463a8c4d17da1c1c79f8f8914de37bc5958dc519ba2a742998a7d189a174c1c38d171e263ed461e8a5b14ba31d47998c23022e2a0c5f08a37146a256c50e8bff133a2adc6f28c6d1eb22fe43408d791e2e30246838ec09bdf37bc64f4deda0523c1c4ca8c3b1bda2eec4f4893d13da3aa45378be31f662674716899d17c640a461d8fb3171e29f44ad8a1d156e2ff408b8f3318da344c54a8aad160e31fc5e98d071c652ff668b8f1314fa26745fe8681156e256c2478c211e2e30f455d8edf18d6) (q (ReplayFast.packedGroup 6 0x29646098ad106aa3dfa4aec95d156e31b25bfc9fb1eba24b42d58daa986310ec6c64c63964a23d46314ad195c623446678b8118f12a0e8148d4d141229f466e8dc5187640e44ca8d171f662a0c54a8ad10b5630c45bf899b0b563c4c6108c3d091e25ac4b68a1d143e2b8c7de8fd91006044472a8e63201e38d470e80471a4219847568c7516fa013c129843b2066150c7a28beb1e552dfe79b8b2f0ea232ca618c9951a9a2b442d58a83152a3ecc8148a0914fa33746e28c3b176e257468b8f13184230f4247897720722d2c5a38a45143a287c5208cc514562cac0a38c8b001218dc4938c5b186a39ec7418d27195e150c74a8a7b17a6341c0888e55087e011c129857918ea3cbc5288c3116da0b8c5bf8d2d1a261eec81f4c319e2630f45108a1b1e2e35147098b431676344c64e86ab1ffd3ab6571895d14b231147568ccf12fe3c2c15b8c310f762dbc68988671aae3cbc0799015175d355e40e8d57101e26c2568ca83152a40a46a68a0914fa33746e28c3b2072265468b8a1d1f6627ec5688ca713f63c4c6108c3d091e286c50f8ae313423ef47318ce50e6a294c58c89fb1e26308461e8a591eba311449686631d5a323465c4b1998ea2df4807843b20663d1459982b71b1a14740f28bcb1d0a30046dc8b1914ce340a568d0291a9a282453e8cdd1b8a3314515899513f640e45958ad0994f3cdc5978751194d40ce2b88ae32066338c5798bd3193a3de65928f46a01f30848078f17041e3b6a65cc20f1e2d2a0e8148d4d141229f466e8dc5187640e44ca8fb305be16ac54185ab05be322c0048cb71b512a0e6628a830b560b7c68b8f13187a287450f8cb90b560b7c6d4800d172e2a8c22a8f790e5240427bccae31336257468b8f13184230f42478a451482403c78b8ccf041e114c7bc8b7f1dc2344c7918c7b1666327265ccc45009e094c65c8da895073cdc5978cb2997332e42a14c319e1630c46c44d4da07240a44ca8a9d1a9a30ec6e28cdd1f6a29f451a8a3714b629745418fad1356327c7ca9029153a35344d58c9f1876371466e8fad022e345c7da9039132a2874559899513f640a454e8d4d1356327c61d8dc519ba29f47d68d171f6a40e450e82df1f620b7c4fd88d11e2630f45418a5d14b63df478b8b5f0a3a32dc49c4fb19f622cbc6534ab3952a2acc7d88caf0ea22e9c00689dc9f2b3e5446881171a2e3c4c61e8f7d15663c5c54a872905be361c28e8cb7179624e46d48a27050636e27cacfb1165e3252559ca4514822b8c4d08ab29efb2a742998f7d041e3e525afca37146a2d7a4d5d0291a9a30ec6e28fad022e40e44ca8a1d1f662cac4d58cdd14fa3ed468b8a45148226646bc899916562a0c5f08a9d0a660b7c5d58a2716de336c5e28bc71f52002465b8da905063a726bccd79152926ae7d88caf0ea22e9c00689271982104c6d44d4d9a9a33746e28d7c9f3f271c7cf4fbd948a290457189a11f7a3b5a6bcceff1af23a846758be69e17123c7a28c9d14b23c2a6f7caf9206540e68148d171e263ecc81c8def141229f466e8dc5187626ac54a89db16522c8c5988cc5133630f47f588d11fd23d846858be09fd73c1c5dd848f193a2edc1d58be11ec225745588feb1e913fa64cd8fe917a537ce6f98db493b740a468b90391bde3c1c5048a7d19ba371461d8bbb1356276c5da8d4312d625b47d98a951faa198436b80b1132a397c4a685ab148a27a450e8a1f1482051c5d0800918b639ec73f8e811a6a11542a18ebb16de2dc47948dae929b33147b08d0b17c1397e8148d171a86282453e8cdd1b8a30ec4b5896d1f662a547ea86610dae02c446881ed132a288450e8e5f0b5627a450e8a1f028e2e840048c5b1cf639fc7408d3508aa150c75d8b6f16e225346d74e5f998a266c7f48ba916a62f4c72f8ab11f3a34ac7c18f4916d231f478b8b67071e3622794c8831a7e3ca26d7cf171b5e31ac797880f114a36fc6af8b6716d636326a1d029141229f466e8dc51f6626542d58a1d143e304c6a19029141229f466e8dc5182625ac4b68fb3152a3f5433080b1132a16ac50e8a1f201a220466281471742002473d8543034a326a806ca592052282453e8cdd1b8a30ec558900d12d625b47d98fd50cc223440f68a21143a3f947138d1317a62d0c17a8e5f1a5631f4193817d17423314572899b1e92401c6978b67075634545c08e1b1939350e6a18881198a051c5d080090c6e39ec70a82530a85350e7d28b8499372dbc2bc8c6b1b7e0eac5394e5f94122d242788e5f19a52ed64ca8def0b5626ac54a90291e0e282453e8cdd1b8a30ec5dd90391a2e3c4c50e8a1f187a2ed48148f071bde282453e8cdd1b8a30ec5dd8bb717c22ac47d9895d1a2e3c4c6108c3d091e276c4d58a9512d625b481c899514b2311464d8ab112ba3c4c61e85ab13d2287450f81471742002462d8e7b1cfe3a0469a84550a863aec5b78b711a8601c478b8daf18d63cbc0d28c9d15da0eac71186611b7e203c452875f070638dc7308d5f1b362dac5a490549a872e840048b6f0b56051c62d84551a6a39fc5588f13187a350c78b8daf18d6069464e8aed075635cc2ad8e9b1cd236fc3304c9b998a266c7b08feb1e920eac0d28c9c976b31d40278bb5110233145d080091cf6094c2a14bb5a05230ec7838fb3091e2df42b88c75009e2eec558895d12d6) (ReplayFast.packedGroup 6 0x3c2477a901d17d2282465e8a87146e28d44fd8cd1048a2f3c6578f8900e23efc6874d5b9a2e3c245048ef5203a2fa462b8a8714860d2c6ad84cd14123bd465e8cb707ea36a26adc0090a3a356c5fd8071041e3e247c78b2f19813ff67fe8db494e329c406d82951a4929c65388bf904563a8a564ca39146a2c1c59f81011b213bd65f4899515923bd27fecffd08a92ec65d88d809deb33e477a8bf1141a3adc49f8a0b177a24f2627cb2b189d3bd66e38c3d14ba296c77a89451416283449e8f3d1d6e2fb4626853317d2311c7068663167224ec4d18995182a19a42a08a37146a291c68d8e2f1b1e3a7a77acc4b13323bd44ca4abf84463b224dfc9bb137e2afa73ac99919b5291e5068a0b17d2311c6e485610c3a291a4a2cdc7187a297452d8945189639d45428f091672265460a866917d215045048ae920722fb462685331bea3e2415b85cb1d3e346c49d89a31c5d37d65068a0b127e2ef449e5039941a282c75b893f177a24f2542ccf917e2283475b893f14162ef449e4e759cea2a1460a811713323b5a542ccf9141a282c5f88eb7127e2ef449e4e7599f239d46e38a5d14b62fa44ca8c3d128a312c2a08a851d3e111c81c8d1b0a6631345f68df49ceb2fc46fa4a85967224ec6fa8dc719f2297452d8be9132a30f44a28c4b141a282c5f68bf1189a14cc6018bff150a16dc68d85090b9617cc6178c071cea3c2460a81ed14121a047c48ab5200d39d649f8bbd127924ee49d8a0d141629bc49e4df5941a3adc49f8a0b177a24f24a2ccf91672265449d8a0d141624f479e8a6f1d6e2fc44d18ef595d6305408b8be91dae0a9454250378d0240da59cca0d14162ce45f68eb7127e2ef449e4abf93322afa564cc65046e3a8255fcabf022e3b5c7718acf159206d477a89451be92ce66e38c4d0a662ce45f48995187a311c2a08a5d14b628345058e7501323bb45298fbd14763a7c68f86551fb6312a68fc99517d23bb44fd8a0b188e283473a809914a63ef468f82d51c1a24b459c8a85136a2cdc09d89389477371c7848cf914162fa46238a0d1cea02647768a531f7a2d5c4fd8a3b146a140449e8f3d1d6e38344968c4d0a66300c59c8b67132a30f460a833504ca297452d8a091fc226544a08c649fc3312c5f58fdb185e2bdc7f08acd156a36647c48c0b150a0a943a88bf09fb72d5c59c8be9132a1504032811f17be3f6c68d4eed9b8e3c245058a0d127a3cf45f48c471c1a1a7c626853318062ffc59c8b67132a30f460a886d0a82297452d8a091a223bb45388f1717d2282c5068c471c1a198c51b8a351b693c5e74f8f1709ce35d462585090b9617cc6178f89180e111403887b71ae13c5e6e38be9189a14cc68d8c03141a282c6238e0d0d3e3bb45388d111672265461e8c6514ba296c78b8c1514ba296c5f58fab16fa2e041de8b67182a21b437688b31add3c5e4a08c4a9aeb3c242738b67182a21b452e8a5b14122fac7d58b7d17021bb46ba8d6f00e211147c487f3185d3bb603f8eec92832fa41e48ea096732fa46238a3b146a28345058b39128231342998d1113f6294c2808e4f048925065068a0b17da3adc49f8bbd12792ce66e38b3917d2265461e8c65182a2f8c52e8a5b150a3a844e28b6f0d5e0f246258af51dea2b444948c2f17f12fae60a8a5d14b621047d58f7a9fc32bdc3e28fe0949f293c6814b399b8e2ce45f4899518ca2fac7508941187a311c52e8a5b147228d45068a0b127a2bf473a8f3d0fba026475b8bf317da2d5c62685331a363f6c1e48c4a9fb727ec60a8a3b146a2bd438c8fdb14a6140259ccbeb136a25045f48c47147228d45068a0b15fa347c3ee82d516713b4631d8117133216dc76b8acf159a261677a89931bc92ce659c8bf295a305d47ed4beb97d22a144ca4fd9825a3fb27deca3b146a27ec392494197d2311c51c8a35141a282c57e8dc90fba2fcc43a86af148d3ade5c48be9188e28247c64c159b8e297452d8c75187936065968cfc92e329446dc4adb953a14cc7838adb15ca2f1470b8be11b8533367368c3718522fca686cd0d19993db65c48fb317c232027bacf751ee53cbe60d8c130a812f6e5948bdb1d91305e78f8d0f1fbe2fb47c88cf7182e2a547da8f871652051c6608009196e2f2c69a8f2f1f6a33745f4822b052a32ec7f38f6c9e5f3dcc2d58dab13f6354c7974c179f6a33746e281bd0a6627c47ef8bed17aa308419a8be919ee3e1c80e8d0117c2304c5438a2f145a2ca47c88147171a33047b980090b2e30d460b8e171eaa236c4b8822f1b023dbc5e28b6f0f962d9c4758a731a2a2bdc57086bb1ad12f9e68b8c65132a28fc5f34dc79a2e371c4ca8c1518c924ee5048f091e7d324648b8f098e0e2fb47848cf91921345e4b78d169f0f3e1c4ca493f927e24ec4a08eb69507304c623c9f1188e26526a6ca530af23a7281cc5b715093ece5db8c03193d40a651e8bdc932b25bc4ca90291f6640e46a68a0914fa33746e28c3b1506045c2d58fbd143a2cac6458009124e30d46938caf1d2a3cdc6838bd29f7b33147de899b022e25ac4b68d171fb2287450f82df17d60b7c571899b0b56234408b8ad11b5218fc63e89851da2083c5b78f1719b63c4c6994beb8b5628246d4863f17d631a47234fd9952a3d4c0b28d210cc13ef679b8b2f0ea232ca634c04f18d13c4e5928bd295a3))) (q (ReplayFast.packedGroup 6 0x32246968c752032326271ac96905c526264ad8c3d1f5e2fb44b5896d1e0229f42479053134e26247c78ae31dae200c0888ce51cc638d470f8e1d0e6a0e0c7568e3112b630f47d78bed203a2a1c5c489f1192e37bc61e89d118ea3ebc5f68f01203a29dc4ec8d0f1f2210ec4bd8fbf098a3dbc4338dbc9bdf3b4c4c38c1d12fe083c6f78d0f1ede073c6ee4c979e02123c61e8b7d18ce333c7858a771676325c6874ead9d5a3e3c4ad8c3d1f5e2fb44e889c718ea339c7858a771a1e0adc7fa8f909d5b2df46338ccf14ee343c7c88ead1a4207827fac2531fea10ec5138d051b19339e672873502222bbc6738ce91da528265048f8b1e5d3bfe5048f2e9a2f3bfc68b4f3f9e123cfa5fdcbfb1a2d3dbe5048f6e9f133c247c44c059412174c6028f671d3d29d65048a749a33346468b4f019e02371a70ccc911c31283e5048a0e9b9728246e54cf999f22fc26ecca091bb1376e5048dda9c8f28247234e15941238526e6ca091b9934565048d149c1f28247074c1b9412306a61ecc3d1b8d29f65048a7c954b2824552503b9332304c4d381171dae2b3c5218ea117ce2b447e3898a9fdf25ac4b681171fde256c0b2895d03c13fbe5b78ee292b73f1c4c54c6d92b631b24a7cae313423b5a54fca09154a0e1c5ff8a9f1d453b96575859b1dca253c6b24a7994f23fba7b8ca871c2e27c47b84a7980e240725f4ccf914122fa462b8c131a0229e46048a8713e22fc45ea8e1712c238f45158c4d0a6606f46e28c21066a07b480e89ef148640ec0048637124e2e6c65b8bcb1cf239cc4008aff144a28245c98a8713e2258471e8c79154a0e1c80e8b89146628b458a8b1715ae2cb45908a731536399c2429023144e17dc7ac8d95183a308c4c18ab51371399e5048b93154a0e1c5198a2d170222bc5b785f71b2a308c1428e66944b28946448a271b5616ac7c84a259c2a25c43e182830df20d542fb8dab144a3e440388f1f1b1a362427d8a1514c61eec7738fd71d6a3dda81dc9611c7a3b1c0a38f909eef35ec70949b9850a366a53ccbe918ae308408b8c13148628fc53c899913723ddc5f48c571826266473c903b15fd3dde0048cfd15ae2cb476b8a73136f2f741528bde937328244cc8989150e27c462b8c21022e2a941c38bff148628fc4dc899918ae308408b8ae916de3b5a4dcce1717aa2fb46268e3d0a662bbc5718f53037a3b5c0b28bdd1d462f7c4dc89b712a23dda4b0c881203925464a8895b03c225844b28df894f32fa462b8c21022e29e47848be9150e390c7638f9915d2315c6098c7919fa3b1c58b8b2d164229cc60a8c4d153614cc0de8dc5170612145c04f99828e3e2253cca7915d23e6478f8b991c7a26845b78ed697332fb45cc8f9094f3315c54389f11842045c70b8bd517da38f457189a116de3b5a7ccc0712039390e50489fb13de27ac0048327196e390c2d58daa9707282462b8c1313f631e46108335154a0e1c4e488af170a2e0c64b8c231e3e0a1457b8cc91acd30567638bed028e3e425f4ca8713e23f3c5f48c211f6a33746e281bd0a6631345f68bd51c2e045c5b78f8497d32fa47c88c15150e27c45f48bd51c2e40740388b991a1d3f3e67c8d0118122fc47e78f90982b371c54389f117d22f5470b896f187a40744c58c151f9e16ac4b5896d00e222047cc8d0f1f1e051c53c8009196e39e46d58aff144e2dbc7d08e99100a251a60acf9117d328245f6896f14fa33746e281bd0a663132504ccf91e1228245f48c15022e3bd45438cbd18ae3e445e8898b14a62e942668d2517e22dbc4cc8d3919a23e225e8cb6f19f23bd45048f9117a22fc46ad8a0c97a33c2477a8be918ae40745438c15022e28245e88d171ffa2fa477a8c57141232f480e8a431b5a2fec10784e71f1e3ce469d8bd91aa52f467c480711a1e34e44d08bd11f1d36b677a8be918ae2f446d68f8e99a32fa477a8c57182a045c66882451dae316c5718d3b1f1d3ff667c8ef514123e447fe8bf116de266468b8f091b8e2fa477a8c57150e40745048a43205e2fec1078f8f00e23e242e98387187a30545f18dc514ba296c69d863712f22e4c5f58c4b1592308c6418ea117cd25e667c8d171e12371c5f48ef514122a1c80e8a43205e2fec0388f891f223ff45f88c570ba60e1c5f68c3d182a2f8c6e289790c6e2e4c51c8c231f3e3fe467c8d1717d23bd4521902f17f628247c88ffd17e211147848927183e002469a8a091dea2a1c80e80711f123e445f68be918ae174c65e8c1510da045c5f18dc519ba28dc6a98cdb1e722a6c3768d6f16ce20ec75380391541320e4948c829473371c77a8c3d145a305419a8a5d14b628e451a8bb9160e2fcc6cb8c4b16ce2b645758d9899a3282477a8cbd146a27ec668502f9dea2fa462b902f19f2282477a8f911ffa36b45f8502f9f1e2f4667c8ef514123e4460a8117146e28d46da845518b62f426d6cdc71e122b8c4d08be91dea282465e8c3d18ae2a1c60a811712f2297452d8dad1f1240bc16f8a951dad40be5048ef5197a28dc51a8db50a3a32dc5e5902f12712a564d38a949ffb356c506cd171e12282477a8cbd17d2407462b8a871486283477a8be918ae28dc51a8ffd1b8e3c245048ef5197a349461e8a87182a297452d8dad1f122cbc64a4ffd9ffa3e3a506cbfb00e2083c7c48f8f195e30d40048d3a9a4b) (q (ReplayFast.packedGroup 6 0x3c7c62b8c21022e2d6c5178e35197a2a941c38a43147e266469b8cdb129e2a6c71e82f5164a330400489271cf22a8c66b8c7118462f746418bde9fff33e47ff4b47a03a27c45ea8cc3074e3dca7ffcbd5198625f47b9822b20b732844ae8fee9dcb315c6108117145e38d465e8f7119f234dc4a78e3d028e2cac66086371726353469b83bd18ae3084058811718262a941c38ee51ffe416a6a6d01d12f631b46a6500998ae30845178e35197a2a941c38a43147e051c5958cc10012249c73c8aa319ae31c46118c8317ba2f7a517ca8713e238d465e8aa5070e2ffc80e8d01145e28c48048b6f1c6a34545a35009981233e47e78bd51ee2315c6618c4d12fa3c7c6108f730a6619a42cb83a7037a385c71e8dc51d4640840a58c3117f2410c8048c529863115459587291b8230c26a6c96b12da078268ad01d12f625f462b8c21022e26645218a3f1dc605945ee8fef17be26fc6f24b47968e32f480e8f8720a63dcc68a8f871ee62d1c829898b150e27c465e8f19203a27bc4d38cf718423ed47e8866919ba2fb46e28bd5037a25f42cb8eaf193e410c70b81471e722cac6a64d159a2a262c4cc901d184219a408b894f1dae3e3c56b897d028e410c6a68f389a2b345461e8f87133227bc5218a3f1f5e25d44b981171a2e3a845e48ed117cd34565f68d15074e3e3a68acf871ee632f480e8a8713e22f544b78f7112fa165c6878e1719162e6c40080091a6a39dc62d898b146228b462084091bb610ec7cb8d8d1e722d9c17582952086345402681ff1d2635925a3ccbd168e395462b8c3d1f0e3dcc6248e5518ae3e1c7b98c3d133232f480e8a431ee211c440d8bed1c7a2fa47d7814719162cac08b8927064e349c5518e7316de336c54d874b2076172c39188eb190a2c3c6958b51099a39147734c499a1e2dbc80e8c49203a2a1c4f88d39022e3ebc5f68bd50b2e385c3948b2b191637045cd8c75100229fa69cc147133234045f08a8713e22dcc5f68bd512de29f469c8cdd1c2e37145958c8b037a249c2998d2715463382624c3a71f1d39165348e449cab39546244d51924e34666938aa320753dc680e89f117aa330c7b8503b8e9640ea5f4d01d1c323dc63408f7299eb304c63c8c21066a290c51f8aeb19922ab66cc8bdd15ea2f7a72accf70a6606f46e28cdd14fa39546108117182626641aa8a7315d63b5a618cc311bb539566098e5506aa29ca624ccbd203a3dd41d38c49150e27c46268bed17aa40742cb8e170d02308408b89991a022f840a38b2b1916249c6938aa3155a308408b8d0117c22dbc6704aad9e3e3ed45b78cdb178a1d2c81d8c21066a304c5ad8b670e46172c5568cf514e62c3c5758af716a22dd46b44c499f1e2664624503ba076362a5a3ca8713e232f478c8aa5070e2ffc80e8d0117c2262c7518c57037a308429981171eea31345f68bd50d02165c1d38f1f1c2e327c5958c8b028e249c6938aa316de3386394899919b62f143a58ce120772c3c81d8d2a9c6b38d45a38fcf1ee238d45a38fcf13422b8c5f48d1913422b8c6a889a115c630f47d7811716de3b5a6a8cbed1aa23ab40068c25206a343c5b78c21022e3b8268cd05315122fb46a88d1916aa40b46054b559342414c5aa898b1a423fbc0b28f53022e30844c44f7192c22fb47b88c3d1f5e045c4d08b6f1a713dc64b78a7d19ba37140de85331ee1258654389f117aa258470b4a89a0a63f7c61e89a715123eba68cca43147e343c61081171dae16dc5ee8d18968f38d45a38c571842045c5b7894e968f38d45aa8be9150e27c45218a3f19f22d1c5ea89611e3e385c8168b6d1d5a3a340068c25206a34b2605cbe9148628fc4fd8c0b172200347388d2ca05b2ccc15b902d1f2138d65f48d011c6a2a1c4f88fc717d22ee27e3cf8f18ae304c78c8c9f037a3f1c5398aa5070e2ffc1aa895b17f138d66048bb91c793f1e4cc8c571842045c5758e551dc12ee65b68b9b177236a42098ec696db27bc4f581931b5216ac6e64bb993de27ac65b8ec7028e372a756cda90b563e425a3cd011812354471e4be997d20b7c552838717fe34045a38c091f9e315c6108c13189a02c429981bd1b8a2fe47568bb918ae30840588a43147e166c8128b6d1a7e2c0a5dcca731aa238f469d863717262ee46118fc716de40627e3caa5070e2ffc7e38ea29d5b2a941c38bff17d20b7c6808b4718123f3c62b8c4d0a6606f45fc8c131842290c51f8ead168e2dbc55283871a0230247e78c57189a14cc0de8dc517d233e478f8e35184630845218a3f153e320c5ee8bde9d5b29cc8128bdd17be2bd45688a9ea0330ef47ff4d51841e40725b6caa5070e2ffc7e38ea2a04b290c51f9024981f303c5504a9f989a14cc54f81bc9c6b0adc5998b07177210bc5c98bf50cc6362c6c68a151f212d1e5218a3f168e315c71a8bdd17bd39565218a3f054a2c0a71acc2116de045c4cc8ed71dc62b3c56681651fde26164df89849a6f290c51f8d3692b7315c6108117148628fc4cc8bdd17be16dc7688ee302ca3fbe4b6896b03c140ee5a68ee2968f2fa416f905316962d1c80e903b05be414c62189991fdd40ee6098c3d133240ec4b6896b12b626245aa8e35148628fc0e4843f1caa345c71c8ceb03c138d671a8b6d184e2fa469d86371c162e4c0048e8316563ebc5f682df148628fc7c88d51144e) (ReplayFast.packedGroup 6 0x315c552838717fe3a8c0de8533189a2fb454389f11e3230843348cbb19d640744be9021146216ac4f8898b154a0e1c5ff8ea3037a14cc6268bed17aa2a1c78c8ba514f2258470b8f1f193e2e345178ea5001232dc7eb8a31145e2e6c0a38ceb1652262c62b901d154a0e1c5ff8ea3037a14cc4bd8c2103da304c65d8cdd1a022f846448c8f1d3a39cc3e181a514e60eac5768abca0433dd47b88b471e3e327c26b90211d4a41246a0d04318a53f5e5138daa957b366c5a48dd309f62af47538fd7124a2f125d2ca3119d62cbc64a4a319462294c6138ba49e6725b4799826510ce35044b381e1016239742338d629cbb099464188671a8226bc5b08e5d02f532fe552838717fe2fe465f504f954a0e1c611904e99c32ab478f8ce0955b290c5564bada03a27bc7fd8bac946332f46758a31145a3f3c5f68a5317d23fcc5978d3d197a33ac7e78bed17d23fcc6668f9305b213ec1758aa1181a0e3c5444f9389ae30f47c98c1318ae414c7e88fcc9a7b38f46458c89001218dc70a8e770812309c6204ccd834a33aa7e8cc571fa2315c61e8faf154a28b46268533037a371466e8ea7199a00741328a431a7a3a845f34ccd9ede13140e78ccd03ca27344e58d8d1b1210ec2048f7a9f2733ac26b8f931b76409416c84fb05d6303c5444dbb834a33aa544c4fb05d636327f9cbe91f9e2fb465e901d13de2eb47f98a5319d62ca45178c890c6e249c5cd8c5b09ae385473788011512102482c8db5207e10646dd4ff39c7a3fee1d388811c3229ba812caa5070e2ffc62b8c4d0a6606f45fc8c1314e640945738dc519ba30f47d783351d4e00747fd8ff315153fee61e8faf066a2a941c38bff18ae304c6268c7914e614cc5c081bd02aa37145fc8cdd204a3fea7f9c0231fe52fa67e78bed14862fa47e78bed187a3ebc19a8ceb197a2a941c38bff165e335c7ef8c571e3e304c6268d4d18f214cc62c81bd1916051c5fc89271a4e33227efcfcf17da33ac66b8a53187a3ebc0588669197a40745188a2d1f0e3f7c8298f731a1e11c471e8c8b001239dc5e58f5f16de069479c8fcd0b3633c43f6895f20852fa667a8aad97f63c7c7ef4cc996de0694539859b19922dec5ba8aad17d22a6a556c59b148628fc5564fcfa03a27c45218bd51ee2330c4be8f731f9e27c45ea8cc31ee6407465e8a8712fe25f44bd8ceb1b622d1c78c8aa5070e2ffc8268db1197a322c0048e770c6e33ac5978a31145a294c6448e150812309c620504d9f1e327c62b81bd1842304c6e2866904ca135c5fc904d154a0e1c5188a2d1f6a140c0e58ba317262e748048a33145a131463b5009984634c462090430812314c7cb8e149f6b294c55283871ebe410c629504d834a29ca7e7cbfb1e3e30847e7866900122f2c67584d720a6294c7af90431e7133865f68ce0945f33ac594814719812e964fd89ef13d628c451687ed174a09142d58a0e99c325847c74be9845e1d2c6ce4cf599ea2fa25c6cb8d19d529e654389f114f138d65738ed29f9f3f7c5f68cbd168e36c46458f8e99ef255c76f8f38a027385452b901299af135c6754aad95c22ab25b9caf515a13f367868c4d14fa3f32675cceb16e62fb2675cceb19ae33dc62b90531f9e38d465e8d0117c225bc7b88b471b6229f46878f8f19ba1ca45958dc51a7606f45b78927173614cc6938aa31002363450c8ce096e733dc62b8e3516e632f2675ccf718ae38d47c38f73187a045c7d78bed197a36c45a38f8f1656335c8298f711a1e1ca4672804d19d628bc67e8c5b1512413476f8f3899ef335c71a8cbd1a022f8467b8c211826045c5b78fb51c6a402478f8f7119f2266471a90091e3e353465e8f7117da38f45b78cf919ea2fa469d8927154a0e1c5ff8cd7189a14cc0de8cdb17f13ed67c38fcf20a63ed47e88f7319ba2fb44d18dc5168e36c40de8f8f0a663b5c5758add178a15345958a730b9634644938ec499eb01c480e4cdb9842045c6098cdb1536153468c8b670b9633d45395009a012308433489f11c6a340468a8c0919f231345ea8b471b6214cc6618e3d037a3dcc6e28ceb145e38d465e8aa5070e34ec62d8c31209a269e76f8c529a332c9468c4d1596de3452544c4551b1a362421d84091bb540265b78cd7150e27c471a8f19154a0e1c5ff8bf9185a06f42998c4d17da2d1c6d89009193d3536107901c99d725f480e4cd7945e38d466b8f871ee6255c1158ceb184219a46508d4c99d7407471a897b19ae3f3c7c38f73134628bc4ab8ceb145e335c7e78e351f0e3dcc65e8a8917da269c772848f1ee2343c4b78a7d19ba37140de8533168e3e3c6d889a30456255c8208ce5009a3282820cc3d134e2cac6808be1208237b464e8bc5178e322c15b8d5099d73fbc67584af1c72379a772c9a30456255c33481171dca3532544ccd71f9e38d47c38f73134628bc115895716b632f4544897512e630f47ef8acd1f5e269c6368669022e3b8c0f089491a9d335e66b8c4d1f96315c61081170cd228bc71a8fff1b6233e469b8c711c6a315c6108fff1b6233e469b81171f0a3862638cf7312ae08ac4d18d4f1dc625246a64cd798ae308408b8669145e38d480e8d0113e22fb46048bd51a6e330c4be8d4d1ee608ac4d18ee59a9e25247714db1a03a2a1c4f88bd5198636c470b4fff98ae30843348a2f1c6a40744f88fff1dca)))) (q (q (ReplayFast.packedGroup 6 0x2ddc6608d071e8e2f846f18bc49e8f265467a8c47184219a45c38f07153a27b46e18cc314de25546d08597074e1a0470b8f211e8e0adc78e8d8d1762327a660ccf5188e30843348a9d0a6631345c389ed181233046e18cc314de0e9c4aa8da0936f26544db8a8314e6311c61088d1022e31e454e8533189a2e1c4f6899b1e2a2b9c60c8ed3010e3b546048dc3074e330c4b58cec936f2a0c5398c471842045c5228a4119822bac4db8ed699eb2a742998c4d170e27b44cc899d181229bc6e18cc2998333ac6238c210cd2317c1c38bff153a14cc6268b8713da3cdc6048c3b193e370c6e28cc11986314c0048a6f1796255476f8cab1d453c766238f1d17a536c615b843b1b1927c615b843b0a3a363253ac955013a1a046f54e419c82391c59d8ee69f1b3e345c449ff93fe28046955029983640a453a4cbd983615045c28c1296f325a46268c0916f129e662a8d0298cb31944cac99519d733ac53c8cbd13e236c467a8bad17da38f45568b29145e051c31b8927064e2e6c73588011e0a29e465e89f11b622fb45d68e3d145e25c40044f059c2a094c21d8e491e0a08bc26690551d9a0f146c64f0594f232f44f88db117da2eb471e8a2f001239e461a8ceb165237ec78249f193e22fb453c8cbd150e2ab46a68e3d145e00244b88ceb034a2dbc4f88bed1ee232fc53c8cbd14622a1c5568d4d1c7a28bc4938e731a4e18dc7058b93064e051c7d780b11d7e38541298fd304a633ac0d28f7114f232f44f88bed150e2ab46a68e3d145e249c7378e731546316c5cd8147165e285c6448a2317b60fd41178b8b1bc13f4e7248fd319d62cbc4c58a43146628b450884cd2032413c5838bf31b2e04e45888db29ee3135c67549f1950e3ebc53c8ceb13e22f547b88b4719863c7c7c78f73182e407426b9052a03b40744be866920b6262a7d7cc3d14f2290c6108faf17f62fb47b84a8799d606945188a79150e315c7c38f731316255c67584d720a608ac80e8e5713a633dc33485ff11e63c046338e1d138e25fc1d481751c71395e67b8ceb09ae2a1c62b905314f232f461e898b203a19a432f88f3091e311463a8e571c3e32744f7897b12fe3e3c69881471ede1eec5a18b6299ef262c53c8a8718ae3e1c7b98cbd19ee03cc2bc8cd51a6a2c2a7e9cfd3009e249c1938b9b1ce629a47244a87982631e461088d10cd233ac26b8a8713e229e465e8f1913162a941c38bff1b7629cc6778ceb182636ec63c8b2f14f232f45218971170a27245c082530876013c6bb8b07039e3634796845503ca2fd473990469aef29e46758a3109ae30846098dbb14e625c45c28cbd1aee28bc63c89c91702094c69a8f9716de307c65e804f087623647058d470cc62b2c6c64c1f9d7a33ac5188c13179631e44b88b8513922e041298db914462dbc69a8a79197a3e5c027843b1aee28bc73d8c351b7629cc61080b109ae2a946da81e5100239cc60f8d4715962a441fa8f751316255c3348aa5070e3b7c6298aa9185a0f8420a8f329eeb150c7ba8a110a662a8479881bc952333ac5218a9117ca08bc8224cef801228bc6778a5917022c2c07989ef18b2327c7ba81bd12ae37146a08bf893df2b9c0aa8cce961729e465e8cef14a22cd428e8ceb165e2c2c4f78d8d1b6a298c6bd8cbd19d628c458582b10a062fdc5e78eb91c22124c2ac8301158a2a426bdcdb90f860a0c37c8dcf0e96069c1858a911bae35ec3234cef8a3a17945188cef1bb12b2e5ba8af31316271c5788335150e27c478c8a3116ce2dec6b480231596316464f8f75037a255c5388f6892e328c453c8b05179633ac5858b3514a225c430a8e849aef2e6c40086371c1628c470a8cef887636346da81cf1d7929e66758a79165e28c464a4de194d2378450a85bf1aee33ba5c5cceb200a002461a8a910f86249c739863713de2e2c6bd8c5b028e28ac5978b0b14862c1c6428b1f142a0b645a18ee91bc23852534ca4314d241146e94a7994f22fb44f58aad19d6135c65f8a7d18ae304c61e8faf016206945398b6f0b36262c5218a3f1a7e2c0a53cc9eb131633ac54389f117aa29e470b8f1f1a1e33846108c1309ae4014058905300123f5469a8fef1aa63ce44c58ceb16de06946df83ab14e529f64b78a7d19ba37140de8533189927ae4f58ceb154a0e1c5ff8a8713e22dbc26b81a518a22fe465f81bd17da258464f8f1898a32a1c4f88f1918a225bc7c88a7c98a333746e281bd0a66327c4b08c4d17d927ae4f58533037a371466e8aa5070e2ffc67584d717f22dbc0d28f9112de29f27c8c98b148628fc62b8c21182629cc5b98bdd17bd27ae67590050c6e27bc4f58e0f19d6135c7c89053200a002469a8d531e722e6c4008cb718b62ca454389f10b56051c6288dab144e257c6448e9d1bb62dc45b789d120b2344c8138c4d17d9409e4c581af203a2a1c4f88bd512de385c4bd897f0df6409c711875f05de3fbc7188e371c3e22944078c6720ae357c43d8b60a0b31eec82c8d889f2333ac80e9005001232dc26b8b2913162a1c4f88c571842304c62681ed01622fb45ea8e171f2216ac0a38dab12f6289c6448e9d0f8606945398c9b15da051c6759005173620044938e731a022f845528abd154a2d9c0d08d8d09f63a9a64dccdd185a3f5464d8fee931728c4552838717fe3a8c0de8533189a2fb47c88a311316) (q (ReplayFast.packedGroup 6 0x277a560c96f1836319457d8ac116ca263c19a826503da26ec7888a0119fe2bb455a8f0313b225ac6b48af11ad626bc6fc4f358f2a1c6479a49af935e05ec77e85931b353e9e55a824b1f4d2e7e5cf8db49d9f317c5f68de8940325bc60d8bdd1dfe31e45c08c6515f6263c19a8c5f13be2bb45758de9046e33e2788cc5f0f2a346c7888de8953325ec7504db799522e7c6db4a3d931e40a46ae8c649d2315844bd8ea0987b3134731811717c2302473a8bc49a93398c4688d489cc7398c61e4c9d963e249a61ec48f188630f464e8a83131e0e1c5ff8c030a6631347488c43046e3a82748ce91188626dc51e8f8d131e0e1c5ff8a99133228047678bf894032804575894f1aaa04447704d1d9d7634724e2cc5b20b135564e28d5493bf36644ef8d68961b2d0c3dd8ef69aab2bd40ba8d549afb33ac6be4fb399d63eca4decceb1379367e6758d9e9a2333ac6884f219e422652601cceb18053a1e6758e869b9333ac6e44f8d97be265257ecceb15f9346e6758d1a9c1b33ac7064f0b99d630ea622cceb19893d0652b8ef69edb051c7634ecf98861abc7504ae38f8a359a633cc6715c63b5a4a7cceb131e0e1c5ff8c431506253c7678fb31eda2f8463acce51e853b3e61e8ecf18ea12144c7838717fe2a647518ec700122f2c6544ecf99d626545b78ecf1e82263c1c38bff15323a8c6218a83180614cc62689b7188a295c7858e9115d23e344fd8b0d1d3220145e48ceb132a310c541898f070e2ffc6018533189a3b3c7a08b6f1e163a445868e99100a2ba462289b7187a123c5968c9d1d3e33ac58b8b13131e0e1c5ff8a991d463b3c6218a83180614cc6268f0b1d223e344fd8a57145610247778cb71d0a0c046d54e9f9d3e01cc4208efa97932f2474f84091b8233f400486371cfa2bbc77b8a4d104a2ada5e4cc3d091e2f2471f8e63193938fe039884115ea3662586cae913323b5a5e0cb0d17813e366758f41131e0e1c5ff8c431506300c2998c4d17da25ac5ea8cc312da3e3471f8fe31a113c2e62182371d4128061528bc8978318dc5e089fd1402384a767cecf1a752ade0fa8b3695df39dc3264ecf9532263c1c38bff00122f2c7518c431d42294c1f38db8991733ac6cf86371915253e675898f070e2ffc6218a83180614cc626894f1d9e3a427a0cceb18862a0c4c7838717fe300c2998c4d17da2f547a08e1719c9253e6338b6f129d3b3e4c7838717fe2a647678bf9188605647504cc7846e3a82767c96b1d9e3e344cd8c3d12aa0e9c6638aef156e23cc6d0883f1db2398c7854aef99d6310c4c7838717fe300c2998ecf1f1a0e9c5418c4d17da25ac4cd8cc712aa2f54661896d1a1213d46d08a6f15dd2ade55b83a712aa30f47108ac31a96389457789d914ee26b2577c8f30bfe266c5778f011db63b644eb8c3e998f33ac1638cc708a625546218a83131e0e1c5ff8c030a6631345f68bd5198625b46a58da109ea3422537cc3d1cc63c2a7c6cceb18862a0c4c7838717fe300c2998c4d17da2f546618d0d1f1a259449eca0714de24f2767cceb131e0e1c5ff8a991d4627ec5ad8c030a66310c61e8a83091e294c76782b10a062f2c5cb8e051c0e2e8c7058a8d20a22d044fc8a991d9e0ac45cb85031c0e2e8c4c7838717fe3a8c52989fb1e4e263c1c38bff15323a8c5be84c51d9e140c7028b5b147a2cda793c7ed1e4e2d724fcc9f916ba1fb428084631db92df66758995188630f454c8b5b1d9e2f2c1588b971506140c7028e071746123c546898f070e2ffc601853320a22d0463a8b7d0a3a3a8c52989fb136e19342808b5716ba1f9c6db8b671fba258c32a8bdf193a3c2c57a89c30e3239946cc4fdd947a2cda732cd550ccd2d064ca898f070e2ffc7518a5313f6310c4db8c451682263c1c38bff1d46294c4fd8dc5187a29dc1078ccf1cca01f44fc8c531fba2d743768bcd0a012d0674f84091dde19345a08b43166d27e64fd8f269d9f3b3c54c4efb9b322bd45e44a9999d6310c5418943177e26f47ab4ecf9886263c1c38bff1d46294c6dc83e71d41393e6758a07140a393a627c4c5189d40a6814899515323b3a5e4c995188628f44db8bde931f310c7808efe9e771d947634de997aa385c5498de91e7538066758c029c532c1450f8a1b1d093e366868f8d1e7e2e1a6c0cd8908aa316c6c04b8793da29bc5c3497b97ba2a6460d4965940a2fbe5f78f8c9d2330245bc8c81140e28145c48f5699cb281c5028f5698cf045c2478c3d18ce339439a89ef1cc63272633cc67022e398e62183c91d41319e4cd81171e02200c6338c3d19ca1cd42478e6302222bbc7858c9d154e2b9c5798e9112ca25ec4bf8e29131e3802786cb3b16660adc5274a3d988628f47504de9940e28146f44ecf936e3b3c7504c4594b2311461e4f4f80e23e0a632cc651e9e29cc7868efe98bb1b0455c8c5c992b2cbc64a4d5d95ea05d46ae503792aa40da801c99b200534266848bc892cb259477d4ebb93f23aea5aec9f916b926be4d78b609d4331946098ea0936f304c2a05051989a414282cc45520b131be17a8c6ea06f2ae481b4edf92ae3b7a74acb251d293c965938f24954f266c5534f7f9efe311a7a1cfb71e85285e4ca8c471842045c5228a4115d62f745ef82a51dc133d650f8a1d0a8616ac67a8a17195a2d146238c21022e2a742998a83136e) (ReplayFast.packedGroup 6 0x3c2c7bf8c5f070e2ffc7d98a7318ea294454e8533189a310c5228a1d14823a8c5fa8bc5162e30248038bf91aba2f747c64ab99b862a0c5eb8bb71e1637147bf8c5f070e2ffc7d98a7318f231d452c8b8110823c845288c4304ca3d0c6838637161a308c55c8ad509ae37045fc8d311d452b565418a7318be0e1c5eb8bb71e16371463c8c7514b22e044208f2114a23dfc5ff8fb31a0e18dc5868c2315ee287c50d8b3500123a147418bcb196e310c19a8a9d0a663c1c5228a411b722b545b78d2d08123acc5fa8c39178a0b7c5708edf1c2d341e6838cfc95ab2a0c5398c7918ea29645c088411e42294462183351e0e291452080090c6e2e6c7418ef710022b646c48b6f1a5a2d9c39489df15da385a6e0cc75150629cc63c8a591702210479084091efe317c1c38bff17ae3ecc5288c43066a2a742998b29200a370456a80090c6e2d9c4fd89b31dee318456c8b6f195a2f125ebca8314e631e463a8a59170221047908a5114822f845eb8d6508123d0c6208a8314e62f846e18cc318ea2efc5bf8b86988329ec26b9005001218dc5cd8e771cfa3a045868801166e36d40798b5d184e31026b2cd651e162f5c5f08a8314e631e463a8a59170221047908a51166a3c1c5c48a1b143e2fd45e98ae1162e29ec4b48eab1eda2714004863717363a144008eb3192a3ad45948a8314e631e463a8a59170221047908b3518860cd45108a1b16de384c56c8a63163a277a5dfcaeb1506310c08b8a451482268c5df8ed6963b2d9c6c44b179506310c08b8f571ce92fd663a8a5114b22c846478d271ce63b9a6b2cbd7150629cc63a8a511886045c62f838717fe28746b28c5f070e2ffc7518a8314e6310c5228a411aba2f747c64d6597f2401c53d8aeb1eae266477049c5938a3db2803cb291eaa2e9c6474bd7950629cc7bf8c5f070e2ffc6218a45148231145eb8ea316de401c26b8bf91aba2f747c650079506310c08b8a7b19b226647704ca19506310c3348ca112ba19825ebcbe11b86330c5418a7318f231d452c8b8110823c842048f4317ae27ec5c38f7f1e0e2a0c6228dc514e631e463a8a59170221047908a51188607b462f8387200e2dbc7bf8a9d193e3c1c5418c451b8a31e463a8a59170229445398c43066a317c57b8d6508aa198c7268bf51dee2c5c58e8c7d150629cc7838aed15c22eec74a8bd298fb277c5b38285092a2eec69182d91b15401e6118b0d0cc636d46c48d6509f6073c5678ad31a46385c2cb900697af3dfc7a18a8318ea29cc63c8a59170221047908409153a327c5288b3518860cd45108a1b143a287c5eb8e8518fa14747778ad9162e2dbc6da8d89142a28645b38d2b1bee277a698c6c11a6132b657089de9acb2dbc7bf8c451b8a2a0c5398c7918ea29645c088411e42310c19a80b118be0e1c5ff8db51b1203cc27d8b6718a6348c4ef8cd909ae2fe414a81ff1ac93b7e14289de98eb2dbc63a4ccb8b2e332a63aca83170a31d453989051e4237cc5418b8518ea309c63c89c91702094c53989051e423dfc62f838717fe2a746228fb3193e37145f08aab1e8610ec76f804f1556317c1c38a1d143e39ec656854318a616ac7254edf8bca147476f8a8318f227245c0843b143a287c656855108f23a2470388311a393b7e6298edf170e3fd47478db49e773cec21d8df09be7309c5418a73142e2a0c63c8b8513922e0454e8533189a2a3c6048f431eda10ec31b8b9b1c1620046f94a8f890a094c4f68a4513d22ca45478e9d001218dc49383271736289c7078e7318de20047ac843b13663924774ca891dd1392e5c38edf9506310c3348ede98eb2a0c5398a17120a3c8463c89c917022bcc7bf8c5f070e2ffc1298c751c96317c1c38bff176e3ecc7858b291f46321c5474e4b97c2392c6e18cc3150631e44e48b8104a6310c3348c5f070e2ffc50e8a1f090a2ca45ed8a8f001230d45e58e7b1eaa32a47d18ea5197635f42d58cad170e28146294e4b988a3a8c7d182b11796392c28e8c451b8a2a7464f8dc319862a0c621833518be0e1c7838a1d143e3d0c21d804f1bbe150c5ba85ab170e36346da895516ce3f146b48597177633ac4ca8ae115d63edc4aa843b188e2b5c6108c5f070e2ffc54e8533148a28745208cc5192631840048bc517a630d45e58a7b187637ec7d18b6f17f22dcc5ee8bde998b33ac5708ae7188e30843348c5f070e2ffc54e8c9f198a2f4c6e288f51d163edc631823d179632a2745cc630e963a8c7458dd30aa2269a502c955208531d61298c5f070e2ffc53d8f371f663c2c2428ea31f46294c1588e9d18b6341a50bc999142d3b9e5108a45143a088c54b8d2b011a3b9a683cf6d16522c845418a9d0a66313462181171e862f846048d0717893d5e5228a41177f0a945df49bd964e2cc478e4bbf97ba3e324abc957106635624a1c943177e26f47ab498789ae2fe2769cedb130e3b4a640cc81171231d2524ca49178132864ab822b194140065f08e63022e31348004a07940e281457e4afb890a3b1a4c7cbff070e2d9c175875b042e30bc4b78c1b131e319457d87191e6a28044e18f0295f72ffc1c38b6705d61d6c10b8c2f12de306c77f8c7908fa317c68d8533189a2fb457d8bff070e2d9c175875b042e30bc4b78eff08fa2b0468d8533189a3e9c7674afb9e062e046f48c6515f6263c19a8aed16de))) (q (q (ReplayFast.packedGroup 6 0x10646918b67157229cc62183350b8a2dbc5bd4a6d97023cec5368ec71c1e18da71aca8314e6310c4688c791c6a27bc5c04e3595063b4c55c8a9d0a66310c4688e35150629645c28a731da62edc7858ab91886317c1c38bff142e3dfc7514e35954e2f1250bca8314e62b9c55c8a9d0a66313462188d11336285c71a8edb16a6283c5928b2318123d82507ca811e42294c5418a59170a3b4c5db8f0b1b8a2ae45398c4318be0e1c5108a1d141e3e6c7cf8b69184639347618db51b1236e421d81cf1c75283e7698bb71e16317c1c38bff13da27a47d182b1039631bc5074e4d9442287428e8455179639346dc8a67152d2a065418ed314e6310c4688c5f070e2ffc5408a831da62edc7858c5f070e2ffc6678ea314e62a742998c4d1fce333c7698bb71e16317c1c38bff1d462bec0048bcb19553f9e7f390051d8e051c5e38f43162e3022540ca811f653f9e5418c7917023b4c5db8f0b1b8a2ae45398c4318be0e1c54e85330012249c5e58fe718a61bb40838ee71d522f12773ce731a4e2c847734ccf9da6317c1c38bff1506333c7d98d6d14e62a742998c4d1e0e3eac5948b2b16422f1458b8c091b8601c470b4fab9506310c5398fab170a29447698c5f070e2ffc6678fb31dee3d8c63c8a5917022edc7858dc515722a7429989ed13d2287450f8cfd001218dc4938e7b1c1e349c73985ab028e3b9c2a18bc516e215e4457828f1fee380a7b1cb3513da27a47148009203e3d8a77bca831da6317c1c38bff199e3ecc63c8c4314e63eac5c28a59170229445db8f0b1b8a2ae419a8a9d0a663bdc67e8b1516862b5c5908c23178a22bc5714b43966a286c50f8b430b2a3bc47798e511cda30dc46f8d9295c72bdc5714ef7943e2a0c6218a731f562e145288a1b166a002474286371da62edc7858dc518be0e1c5228a4106ea3bdc5a18b6f1846320c5eb4ccf9506310c5398fab170a2a0c5398ae71572310c4688c7914b2333c5c04d6d9506310c5398fab170a317c1c38ed3176e3c2c6e28d6d0f8a308c5a1807318f229645c08b3511a22ffc5108a1b13de3ecc5698a831da6317c1c38bff18f2310c5398fab170a29645c088d113de3ecc5db8f0b1b8a35b43e28c2300e63c1c7c48a1d15063b4c62f838717fe31e46218a731f562e1452c8b8111a227bc7d98a51176e3c2c6b6859b17f2401c6e287c5184601cc54e8533189a045c78390171c2e3e0c6e18acd181226647ab8ee09f133e245a18a51166a288450d8b0716562c7c6474ad395a62c1c5958c9d1a75269657389a51db52b4e70c8957170d35b65418c79188629cc7d58b8514b22e0455c833510da22cc7c18d6d15a62b344f28d669da72f847698af31d023c8473e8a8314e6310c08b8aeb1eae3daa73eca7b1cfa30d450e8f551cf6370c6618a8314e6310c0f68f071e86360c5418c430cd2317c1c38a1d143e26744aa86811b4235640a38b450e3a1dac2a18f651859360e5c38caf1c2e2bb45588d829cfb00248024d8380e2360a740ca831da62bcc5f08d0700123a0473e8bcb186a39dc62d83270c6e28ac6e18cc314e6286c50e8a1f14822efc7698af31e0e2e245f089691d56051c5418d07001239ec65b8c5b064e249c31b8a2b1b862ae45398c43066a045c62f83871442286c50e8a1f1eb216ac51385431b52094c5b78e4720b22c247418c35148a28745208caf05be34b2584ce1716122bb467f8c231ed629ec59490071c2630b456c8c74977f2e1c5df8a7b151e3d547238a5120b22ebc7428b3716ba3acc613901a9da72f846e18cc315722a0c5398c4311a23c1c5c4899b15ce3b6c76983a71d563d845c38a1714f62cbc3a885ab19652bce5f08dc319862a0c5398c5f070e2ffc63c8f07148a31145798b8719423a8c4c38f211e862efc4aa8a7b1f8a165c70b8b2f1ea210245c289c91702094c21d804f19521fbc0e58bcb1ce631bc724851d1dd13d465418dc5188619a462f838717fe28747a88bf92086314c0798b9f1fcd3f165f08dc319862bcc5c38a831942311462f838717fe3a8c4c38f2112aa3d0c4ce8dc5188619a47e28da10e3a314c0798fe7179614746da4987988a2f846e18cc315e62e1c5418a73177e25543408a7b133a2a0c621866918be0e1c5ff8d590ed6261a650caf312da31145418be11b86330c5c38a7318be0e1c5ff896b177e328453d84d717f1255e4ce8a83188619a4340895695e731145f08a8314e62bcc6228be1150629cc621811718be0e1c5ff8f0717123d7475189691d5633645b78a8314e6310c62f838717fe29145208bf50bce2fe46ae8bd697eb16ac6e18f0717ea29446e28ab9150629cc621833518be0e1c5588cff1e9e308c7908b430f763bdc4968da897eb385c5978cb299b3336453d89991eae3b82579cb85142e29ec4b48a8318f227245c0825314e62bcc6e18ab918860cd462f838717fe3c1c5c48a1d143e3aac2d5804f0a861d5c26b8ba717f232bc70b8b6f15da31d61d58d9897af2f747c64f5d92d227ec7ae892d1e0e2e2475585ab1b553dfe2b88f9b95e63e6a55ccab91efe317c1c38bff15062f5c7d98a7318f231d452c8b8110823c845288a9d0a663134621833517ea102456a8f7f18be0e1c5ff8bd71f6627b44f48dc11c1e18dc8024ad598122bac683863717363bdc4008ad91b122dbc5b389de97eb2ae45418bd7176e) (ReplayFast.packedGroup 6 0x317c1c38bff1e0e2eec7ec8cb70b5627ec6d54bbb9d463c2c4b6896b177601c472c81a51da5396679b8e591b15257e4af8aab1e163a8c76290011b86330c70b8ab1170e29d44aa8b851996295c5b48c98a06f2ccc5158fd918be0e1c5ff8a1b143e40dc5c98f0b1d4627ec5298e8497273b4c5968cfd124e349c31b8b931fb230d450e8caf1e3940de7698b2d19fa249c6938637172627b45cd89e91b9a257c81b8dc319862e1c4d98ed3165a2ccc67e8c5f070e2ffc6e28e091d4526ce7858f1c92bf06947694a219da62cb45998cfd1736249c693863718be0e1c5ff89ed13d228844af8ea31e1637344bb8aab1726069478e4aab92d62edc5f08aab170e3f644d98f37188e308408b8f071b86385c4b685971cb22644330495f94a628847698b2d19fa2e6c31b8a2b1fb227b450d89e9143e3a144af8b051b9a404c76289b32002332c5b48f3a960b287c50d8a2b1fb23a145108b0499972a0c6218f071b86330c70b8ccb170d28867698b2d166633f44938d27173618dc5158fd91cf630d462f838717fe28844f68a1b13d2287450f8e0b144e3b4c5968cfd0c6e27b44f48f591c1d382e74289fb1b9a3a8c0a385ab1e16150c79d8e0b16762c347098eb5195e2e4c78e4b339da62cb44f689e919fa18dc7078b331ce639e2705cb9b100218dc7058ed31c2a3af453586551b193cee7698c991e76385273cced31fb2069473c8cb70b5636a41aa8afe9ce73b4c5968b3319fa2e6c4008927180239cc6938c5b0c6e28ac7ec8e7b1442286c5228a1d143e35145998a2b1fb2286c50f89fb14a63a126a2c1470b562e4c2a182531c2a2cec5288e131a8a0adc5448a7896673b4c5968cfd1fb22ccc4d98a2b1cf6309c79281471c5234ac1298cf49a5718dc5288e149e4b3b4c5968cfd0c6e27b44f48e0ea0032a7429990009d8b3b4c5968a2b1442286c5228a1d0a9a3b1431b8927064e349c7928d2b152e38542788e411c263d042ca8eb496672ccc7a18b331b86330c5c38c271da62cb467e8b9b100218dc5158fd91c52255c79082b71b6238545328d8096673b4c5968cfd0c6e249c6938b93034a40de54e853320012e4e4f689e91d2a383a704ced315062cb46218c5f070e18dc4938e0917262a8c80990371e41404e5cd88010c6e3b4c15b8d8d0876404a7ecced300123f645998cfd1b2a311453d89991a0e3c8454e8b531f76327c78e4fbb9506310c46889e7041e3eea622cd9517c2370c6618c5f070e2ffc5a98c451b2a2f846e18cc314da2e1c7ec87511da62ccc4f689e91b9616ac6594c45988a37147518c231da63f6459989ed13d228743a889fb196216ac6e54c23970e3b4c7ec8b331a0e3c843ee826f0ec22a0c6218c5f070e27b44f48dcb206f40dc6118b3f02022c1a622cd071e422a0c62188d11e1631148018bd294db341c5364b539fb208f44f689e91d2a372a6cacd071e422a742998a831886234462f838717fe3ecc8018bc51fb208f44f689e91d2a372a7eccd071e4208f462f838717fe3f646ca8fb3041e2d4a7ecc0091da63f645968cfc9fb33c1c5f08dc31c2e3f6454e8b31188a327c6e28d9115be2f4c7838dc31c2e341c790823d1506310c0f68f071712317c4b480711d563d6c5a484f11a4624046694d919fb231146c88a831886045c72c8d0718523c826c8ca7b1a0e3c847698c5f070e2ffc6c888830f962fe26c8ca8318862ac403881ed1ae536560048ed3165a33f27eccd071e422a0c62188d113ce3f62598cd071e423b4c5418c43022e2cc453d8e59185325ac4b4896d00e2362e4c88660960f2c1c6c582d9185236542318d909a0f00247698d07165a33f2683ced30c8a183c28e823d148a341c6ec8a591676363c5998e95056e340c5448c549b1f3b4c6ec8b3b14b22cd468386450c1e147411e8a21143629146c78a8318f2376452c8b811da62cec59a8c4311a22a742998a211436327c4cd80d3137a2ea47b08a511dde1eec7588dd7164e2cc480049bd9da6376459d8a9d1e0e385c6e18b350a66288450d89bd0f763ac46eb8b2716622dbc61e49bd9da6376459d8a511ddd363e6c789bd1da5363e6eb8eb10caa1eec6818d8f09f628547ad8c549bb3341c7698a83047a158c62f838717fe310c54e89ed170a376421d89f118ba2d9c32a84470eb63fa46e28af917f2308c71a804f1d9a373c2a885ab18a6281464f8adb1c222a0c62181ed156a22046524e119c323aba502ca83188619a45558a05170d3fa67858fe9188931766838dd9087614746c64eaf9d5e2e1a7f4ca83176e2f8462188d11ec238d47f44af99506310c1328c5f070e2ffc6e28bf91846219c57c8c5c95732cec52b84091ddd341e4f689e91b952d4e7698a831886234463c8a9d0a6635244cd89e7178a3b645a980d31e4a2e02536c9571e4138d676986011e492a065908abe9da73b4c5db8f0b18be0e1c5ff8a1b143e2a047908e351f6628ac5368d07001218dc5e58ab914a610247088e1506ea3e8a55cca8315023c847698c5f070e2ffc71a8fb31a0e249c31b8bb71e16371455c8a7318860cd463c8a9d0a663a8c6f98a5914a22c345c08ee718462f1457b8ae1115e3d32536ced318be0e1c5ff8e351f6629b422a8c5b1a0d29b67698c5f070e2ffc5418e351f662a047908c7913da27a45368c5f15063b4c5db8f0b1b8a2a047908d891b6a)) (q (ReplayFast.packedGroup 6 0x5940da896d178e254c7649043172a002454c899717963d7a4dfc953137e379261ecc3d19012ffe5ff8fb317c1250e5ff894298072ffc6014a99953237125fccbff17f125b64b6896b1a112f165e28be0978f2f1c5f04c4d97fe32046018533189a30226d3cc8117fe300c2998da717fe300c2998b2d1b3e2de45f68847178240126d3ca73189a331c6044bc1936a3a1a5f6c84712122f747c64e879d0e00225eacbff180614cc5f68bd494ab29545e04bed989a2fb2636cc6d159a369a5ffcbff15332a641c34fed91023fb26cfcd9f0c6e33f254cca9918be319459e82370d5e346c29990291da52ede5db8be0a0532bac4cc9029054a3b825eacbd51c2e2a4c4b48ce518392cf659e8c5f18c925660b28ee2967b40a454c8237167a256471e89ef13362bd45bb896f1dfe306c52c89b7138626046fe4959990225646044a4994962922661ccc317aa28f45f68e3d1e7e367c31b8f6c947b28f479f896f1db23b6c5ff83871dfe3dfc6328a07197a27447d28a0913e2386265ecf3f140e191476d8bff070e3b644b78eff1efe31944cd8c1b147a32f44db8ae51c323c345ee4fa591023e92572cae5110234ba76dcedb19853b666618ed91a92220470c8a3d1e7e330c4b78eff18362f545f68c4d0a6634445c089d314122e145288409193212cc7868bdc970331e45c08e4f056232a276cc38717fe2f545f68c4d180614ca76dcc030a6631345f68bd49a9328f479f8cc312de352476d8ed917fe0e1c77f8a5917aa31e45f68c4d153614cc17a8d111c92344477f8a5913a628245038ab89c932e0421d80dd1952094c72481ca9db3330c5ea8bed189a300c2994edb933628f479f8cc312de3fb476d8ed91c322b9c0698deb070e2ffc5ea8bed189a38042994deb9dfe319463c8b81140e27c251ec96f147a37ac1c38eff1836301410789e713362b3a6f5ccc317aa2fb4626853317fe300a567cedb1db22b3c56680d3136e02746f589931bf928f66618a3d1c7a31342998c0317fe0e1c6028a831d223cfc6458e1915da2ac403880731ae53a467488c6495072a0c68d4a3d97da2f525f0cbe119012a0e5418b3da0522cf462f8a3c967b2cf467c896f1dfe31e460d8c81181231342998c0317fe344476b8ad7165a2c845958c65153637a438c8af5075636646b489df0d7626dc5c08c07138624146178f351cc530be6028c2f131e070c2628db69daf320459e8c09189a14cc6888c0319f23b5c5b38c5f18ca0eac2cd84151bd230146278c2e9daf3b5c6408b3d181231342998d1114a633e44b78eff12f60f9c63c871915ea32245708aed153637a43088abf0446322c0048637124e39ec69389f713fe383a644c9df19122e0276bcc5f18c92cf659e8aeb18be319259ed0290b6e3daa5e0cb3d1781317e1e48a98950708dc54c4a5998ca2e140118a58934b2a0c4d24a0798be281a6d3cda71dad3dae6d38f6a93bf310c4ef4b7998be2de2553ca83154d259662f89649917317c6454e4f98be393a4f7ca8313dd37a662f8de89da33b4473149bf937e398a73acda71ce925666d3895898db31b4731504395fa410a5cacb951cc5367e62f8d9e9fdb2a0c7f64fa59f4a398a6f2cde51cc537ae6f58e629a5f2a0c69749439d46250a743cc5f1d0d372662f8dc89b8b314c6e24bf997f2250a706cc5f1c19307662f8c1c97ab317c5ea4dfd9bfa398a771cda71dc53b866d38ee09db72a0c76d4ed995063b624facda71dad36666218d989ae727d46b94d69988635a24c0ca831cc626044bf8ed91db603845ca4f7f9cc62ddc5c28a5900463dfa6e2cdc5128526de4db8c791fb329645c04bef98be2fba54bc70b152d3b4e6408c4d1811310e19a8e62950723447314da7822e398a4fac1ed1cc52bf63348e629903317c6404d7f965633f24a1cc5f128526961d389a493fb32dc4fe8d7e996f317c65b8afd13e727cc4fa8da6970b398c4688c7914e627bc5c04a5994b22e1262fcc5f15060e1c6218c7917fe1b5c7698fd9179626144f68a9d034a309c79b896b1e1637147518a45170a29645d78b8118a627844f181af12da257433088a51fe129165228a4113da317c1c38bff130a2a0c7698a9d034a3cdc7858ea31886309c4ea8b6f15a22f747c64a9d930a2a742998a83189a3b4c0d28c091b86330c5d98b87184e2d6c53d8c4311a2288462f838717fe3ecc5538bc51e0e2d2c70b89ed1e6e3c2c0588b8912d23e047558f211d2a1d2c2d582f51ef20f3c6938dd11c2a40fc07984fb0f762dbc7984bb3984e27b462f838717fe26145418ed3034a3cdc7858ea3144229ec7d98c430cd208ac5d94c2798be0e1c5ff89851da6069479b8f0b06aa2fe24f6c98514423b4c62f838717fe27b47d981a514f527b64c28fd917963b4c54e85331506313462f838717fe31e462189ed184e06945298ca906aa302479b8b811b863c2c4e48cc317f22e1459a8a1b1d5d3e064cd8a831886234463c820f1db63b645678acd01a62e0452c8f8117092d2e5418c4311a22d2c7b08fec930b2dbc541896b12da26646218117148a290476b8ee317ba2b3c56681651f1a26143304a1b9fb2286c50f89fb1d0928865108f211da62a0c5968b3319fa2e6c31b8c5f070e2ffc6218f0713da27a46e68977206e257c81b8b3313da3b4c5418b2d19fa2e6c4f48dcd12ee28847908c43022e) (ReplayFast.packedGroup 4 0xbdd1a1a2bac5b78f6a97bb34345ee89a518f2331c62649a5989a26946018bdc934b31346868bdd134a31e466349a597ba26946614c798046055463c4c03980614cc5538bc5164608bc7f68caf17a926964d28d0c97bb2f746268bff136a2ca467e82371d0d31e67ec8c7897bb3134184823717ba3e32686cd0d180628ac5db8c9f13422dbc6334caf995e1d4461a8ba718561d8400689f31e1e3722686cc4d1a1a29cc6634d0d834a3132661ccc3180614cc6868bef12ca24f2515cb6f145629cc7508c030a66369c5a78e75187a2f1c5408b210c22002431b89271cf6349c4ff8e0d07ce27da515cda716de330c5158bf91b3e2cb45748bd497f32fe4768896d13322562515cd9f198628ac6bf8bf9133231b44ac896c9aff367c5968ae917a92cb65968d7f05be172c0048927154627f2515cc030a662cb45158943133239d45748bd51afe00244938a551a4e30047c68bc7178a3b8c5ee8b4d0e162a5c4ff8d9d162232dc0d38a4e95d32ba47b54d9f9986300c2998b2d1b3e2fbc68689a31dc627d45668953137e05944b649539986300c2998b2d1b3e2fbc6868953180614cc5968d9f17de34344d189f515ba28ac5e38ec9149215845ee8f8c92a72fe44d189f515ba3b8c5968c030a66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10006060000010000040180011000004000040440000000040400800420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10006060000010000040180011000004000040440000000040400800420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20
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
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
    exact eq.mpr (j8.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b104 : plus l z d 104 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b116 : plus l z d 116 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 116 = true ↔ _s 51 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 51 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j20.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
  exact peel_all [8,29,34,47,58,66,102,106,114,134,156,160,175,176,186,208,233,234,241,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b87,b88,b93,b104,b116,b117,b120,b121,b128]) rfl
