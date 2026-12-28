import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 99517816152117)) (leaf 5014110)) (.fork (leaf 4325683) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4489629) (leaf 4243781)) (leaf 473443525411)) (.fork (leaf 130303739076653) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 67626072694811)) (leaf 136905775440087)) (.fork (leaf 1168683104938148213610415063128) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 87421711769627)) (leaf 4301323)) (.fork (leaf 138003407855771) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 35736342749209)) (leaf 54876693)) (.fork (leaf 469013799703) (leaf 4555265))) (.fork (.fork (.fork (leaf 4292893) (leaf 4440525)) (leaf 136901614280857)) (.fork (leaf 136901614297269) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53331750395921)) (leaf 1158785629363639204299945443412)) (.fork (leaf 56187573) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4407779)) (leaf 1242968575382764907674482425974)) (.fork (leaf 69826572574767) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1049828770395719859609753681960)) (leaf 645)) (.fork (leaf 58384665) (leaf 681))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4366867)) (leaf 4596271)) (.fork (leaf 76425118900227) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 114912724066501)) (leaf 4530727)) (.fork (leaf 70926889607261) (leaf 442032743119))) (.fork (.fork (.fork (leaf 53926305) (leaf 106115288703129)) (leaf 122606218076311)) (.fork (leaf 4555253) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 62127843434573)) (leaf 4522397)) (.fork (leaf 100617059377319) (leaf 4440517))) (.fork (.fork (.fork (leaf 42145980485) (leaf 141304224768237)) (leaf 53582199)) (.fork (leaf 46734143692805) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4563499)) (leaf 114912858317001)) (.fork (leaf 122609976598687) (leaf 4243757))) (.fork (.fork (leaf 44964896879) (leaf 4522419)) (.fork (leaf 4522421) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 466060649233)) (leaf 135804250415255)) (.fork (leaf 4374801) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 57219891)) (leaf 42336097181701)) (.fork (leaf 437334549187) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4538849)) (leaf 1084509830362490931464203714614)) (.fork (leaf 990414902064898750246514917392) (leaf 4407751))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 127005338427527)) (leaf 4506085)) (.fork (leaf 1163737994057491022556762914902) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 70926621089889)) (leaf 134705812644067)) (.fork (leaf 461496689413) (leaf 4358465))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 464584073995)) (leaf 4440493)) (.fork (leaf 583) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 649)) (leaf 469282267927)) (.fork (leaf 4489725) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 57056031) (leaf 55827081)) (.fork (leaf 72019286728707) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 124807791796355)) (leaf 99509627953173)) (.fork (leaf 453979579121) (leaf 4211015))) (.fork (.fork (.fork (leaf 4325665) (leaf 4260223)) (leaf 18144022437905)) (.fork (leaf 100617059360903) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 822053844696854088489839919116)) (leaf 4407743)) (.fork (leaf 53330676293663) (leaf 466194883345))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4243805)) (leaf 56351433)) (.fork (leaf 35737953558581) (leaf 57596769))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 118209782145159)) (leaf 56171187)) (.fork (leaf 4522423) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4325659) (leaf 4292941)) (leaf 1129071441495734758279361364040)) (.fork (leaf 140204713140347) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 1247920940039705221737177874552)) (leaf 70927023743073)) (.fork (leaf 4456905) (leaf 55417431))) (.fork (.fork (leaf 118208171532423) (leaf 127008828055651)) (.fork (leaf 822053845287203943693542785036) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 708149458509379421723259224078)) (leaf 53331750395977)) (.fork (leaf 817101480593356629586108497930) (leaf 5021748))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 5021876)) (leaf 131407143362735)) (.fork (leaf 52212482138) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4243741)) (leaf 4440573)) (.fork (leaf 464852542219) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 54499815)) (leaf 119311307415701)) (.fork (leaf 37934560485379) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4243717)) (leaf 98)) (.fork (leaf 4210971) (leaf 4473289))) (.fork (.fork (.fork (leaf 4227393) (leaf 99509896421429)) (leaf 53331750412365)) (.fork (leaf 4211023) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 96211495673871)) (leaf 629)) (.fork (leaf 44535523123217) (leaf 470624609051))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4555257)) (leaf 141304358985919)) (.fork (leaf 792339658304644129070137081888) (leaf 141303956283609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 139105067032699)) (leaf 827006209981051255601953816590)) (.fork (leaf 4276503) (leaf 475322802985))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 58039191)) (leaf 103915996749877)) (.fork (leaf 105015642808479) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 625)) (leaf 4325661)) (.fork (leaf 1079557465668652625655670014100) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4538779) (leaf 4587999)) (leaf 119311441764553)) (.fork (leaf 52883652708) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 61027123585067)) (leaf 66526426865737)) (.fork (leaf 96214716899367) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 118207768879239)) (leaf 1267728283084220674327277207680)) (.fork (leaf 4424105) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 1109271653573455062323789299776)) (leaf 105015105904687)) (.fork (leaf 4522497) (leaf 51272843340))) (.fork (.fork (leaf 4587973) (leaf 52228882915351)) (.fork (leaf 4571527) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 451026428647)) (leaf 54494462076)) (.fork (leaf 4489697) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 128107668906183)) (leaf 250)) (.fork (leaf 4407711) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 58384671)) (leaf 439079592649)) (.fork (leaf 44) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 70926889590881)) (leaf 1178595087991454503742496538716)) (.fork (leaf 101716973658265) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 35738356146207)) (leaf 139103322218701)) (.fork (leaf 113811198697607) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 51809779796) (leaf 54843921)) (leaf 455590388467)) (.fork (leaf 59928820162629) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 69826975031351)) (leaf 4473241)) (.fork (leaf 53823291506) (leaf 4456929))) (.fork (.fork (leaf 70926889525313) (leaf 85221614641283)) (.fork (leaf 4309317) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53332690001999)) (leaf 1015176725534081272640691126410)) (.fork (leaf 53330676293661) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 643)) (leaf 70926889394241)) (.fork (leaf 70927023611969) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4424089)) (leaf 4276521)) (.fork (leaf 66526426865689) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 62129722695761)) (leaf 113811198828687)) (.fork (leaf 1267728283084202655529647472768) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 140202833862863)) (leaf 443509318355)) (.fork (leaf 57662313) (leaf 4227345))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 89619258433539)) (leaf 792339655980340863884071403552)) (.fork (leaf 4506001) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 4587987)) (leaf 653)) (.fork (leaf 4325697) (leaf 41743278143))) (.fork (.fork (leaf 4227361) (leaf 172)) (.fork (leaf 68726792233005) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 762606125262424593148619816980)) (leaf 54303183)) (.fork (leaf 703197093815532109814848192524) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4276485) (leaf 117110136348821)) (leaf 99513654485013)) (.fork (leaf 1158785629363652716749034520660) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4374835)) (leaf 4555181)) (.fork (leaf 1134023806189555049689116655690) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4260113)) (leaf 4407803)) (.fork (leaf 121506572230797) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 4440477)) (leaf 1247920940039705215139034103928)) (.fork (leaf 141304224751841) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 56679153) (leaf 53332555702301)) (leaf 671)) (.fork (leaf 112711552868493) (leaf 1168690358751333830316596068440)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 53332287348821)) (leaf 131407277777123)) (.fork (leaf 69823216672815) (leaf 4391245))) (.fork (.fork (.fork (leaf 4538769) (leaf 140204577906811)) (leaf 476799378221)) (.fork (leaf 56531679) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 26)) (leaf 29140078370853)) (.fork (leaf 1252872095844639916863203786938) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 443777786579)) (leaf 4571537)) (.fork (leaf 4538777) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 454113813233)) (leaf 4456961)) (.fork (leaf 50601672770) (leaf 57826173))) (.fork (.fork (.fork (leaf 4440523) (leaf 657)) (leaf 1064700371882249584611865968782)) (.fork (leaf 1059748007188411278803332268172) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 4489645)) (leaf 4309253)) (.fork (leaf 4334095) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 70927023824991)) (leaf 470758843163)) (.fork (leaf 935920755438411884356153589818) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4522395)) (leaf 4407799)) (.fork (leaf 57613155) (leaf 4260119))) (.fork (.fork (leaf 96210421899303) (leaf 38655893521)) (.fork (leaf 767577834835439090877182820374) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1109252612881106658073752371264)) (leaf 127008023044231)) (.fork (leaf 876496006111077417330701516834) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4473303)) (leaf 55056939)) (.fork (leaf 68727597867061) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 123709085556937)) (leaf 35737953542169)) (.fork (leaf 1049843277800734667185862017064) (leaf 55990941))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 53332287348761)) (leaf 24740957888517)) (.fork (leaf 4506055) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 136904835670185)) (leaf 53332690001951)) (.fork (leaf 106115691372719) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 4489723) (leaf 4309347)) (leaf 4473301)) (.fork (leaf 4522457) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 30239724216359)) (leaf 141304224555201)) (.fork (leaf 693292364427837485998026178580) (leaf 463107498759))) (.fork (.fork (leaf 66526426882073) (leaf 43488321625)) (.fork (leaf 4210967) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4588003)) (leaf 52229017165851)) (.fork (leaf 623) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4276597) (leaf 118211393151111)) (leaf 4227333)) (.fork (leaf 96218744217647) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4292891)) (leaf 4260161)) (.fork (leaf 57105189) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4571561) (leaf 4227381)) (leaf 5218911)) (.fork (leaf 68727329169461) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1084509830141125496230477217846)) (leaf 45501833335)) (.fork (leaf 4587981) (leaf 4571545))) (.fork (.fork (.fork (leaf 56367819) (leaf 99517815234611)) (leaf 87421577486363)) (.fork (leaf 4555201) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 58384737)) (leaf 55958169)) (.fork (leaf 29138736029701) (leaf 4555189))) (.fork (.fork (leaf 31339772813353) (leaf 55024167)) (.fork (leaf 141304358772929) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 51132727140421)) (leaf 99517413531813)) (.fork (leaf 120407060602907) (leaf 4473223))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4505991)) (leaf 30238650343447)) (.fork (leaf 135801968418967) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 87421577420827)) (leaf 693292364427837485998026178568)) (.fork (leaf 48051224604) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 123709085573321)) (leaf 4325655)) (.fork (leaf 48934106505241) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4522495)) (leaf 70926889607285)) (.fork (leaf 4473321) (leaf 4276579))) (.fork (.fork (.fork (leaf 54696447) (leaf 18144022454287)) (leaf 473980461859)) (.fork (leaf 99517816021045) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 136904835915945)) (leaf 53330676293649)) (.fork (leaf 58022805) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4407791) (leaf 4325657)) (.fork (leaf 54532587) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4358523)) (leaf 4407731)) (.fork (leaf 47834058006599) (leaf 4235779))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4211031)) (leaf 123709890928845)) (.fork (leaf 62127843385361) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 1178586625400023222798062420060)) (leaf 120407194820635)) (.fork (leaf 139103322218653) (leaf 4587979))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 473711993635)) (leaf 812149115899509319876720771140)) (.fork (leaf 455456154355) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 127007486189767)) (leaf 57730333810761)) (.fork (leaf 4473239) (leaf 470356140827))) (.fork (.fork (.fork (leaf 4407727) (leaf 437468783299)) (leaf 136903762026697)) (.fork (leaf 130) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 990414902064898750246649167888)) (leaf 140204578889919)) (.fork (leaf 136904298930329) (leaf 4440549))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 1109271653573446052925511303232)) (.fork (leaf 114912724033613) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 51133264076869)) (leaf 457066963705)) (.fork (leaf 732911281978543932467369525284) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 475054334761) (leaf 1010224360840251973481320742936)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4227417) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4358445)) (leaf 1138976170883411369896697167948)) (.fork (leaf 95115071037453) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4407775) (leaf 136904835899561)) (leaf 35736342700049)) (.fork (leaf 665) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 443375084243)) (leaf 35736342749201)) (.fork (leaf 44535388905489) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 55450203) (leaf 836910939368709853920291733522)) (leaf 31339772813337)) (.fork (leaf 4424129) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 577)) (leaf 140200686117039)) (.fork (leaf 641) (leaf 58384657))) (.fork (.fork (leaf 136901614280873) (leaf 827006209390692394298373619726)) (.fork (leaf 55401045) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 139103322218709)) (leaf 46732801122309)) (.fork (leaf 822053845287203943693542834188) (leaf 4424141))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 140202699514015)) (leaf 119309428007063)) (.fork (leaf 119307280507029) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 673482905652448238364382052364)) (leaf 58384685)) (.fork (leaf 4407767) (leaf 4456873))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832447000599)) (leaf 4506063)) (.fork (leaf 123709622493385) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1138976170440675999679115264076)) (leaf 70926621139049)) (.fork (leaf 68725718556701) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4587983) (leaf 1129071441495734758279226654792)) (leaf 54680061)) (.fork (leaf 4325725) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 48934106112023)) (leaf 53942691)) (.fork (leaf 123709085556881) (leaf 53188935))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 742796666782183246296282071052)) (.fork (leaf 1010224360840251973481320841240) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 39058595863)) (leaf 96217938911367)) (.fork (leaf 123709622493337) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 467537224469) (leaf 134705544192197)) (leaf 103915996995637)) (.fork (leaf 4588027) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 1267728283084220674327277469824)) (leaf 58006419)) (.fork (leaf 4530727) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 56515293)) (leaf 58384669)) (.fork (leaf 1223161534459014884902752075886) (leaf 119311039013063))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 911196409186092210183895384112)) (leaf 48934106603603)) (.fork (leaf 851768033450251791294590943256) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 57629541)) (leaf 871577492225609516479488393296)) (.fork (leaf 655) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 58219437)) (leaf 51944013910)) (.fork (leaf 45636067449) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 4506083) (leaf 4456849)) (leaf 96218610196615)) (.fork (leaf 86322065793051) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 58384753)) (leaf 53778831)) (.fork (leaf 130303739125805) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 46173003905)) (leaf 4555235)) (.fork (leaf 4260169) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4555237)) (leaf 53332555767885)) (.fork (leaf 117111747322053) (leaf 4440565))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 871577492225609516479219892256)) (leaf 57269049)) (.fork (leaf 473846227747) (leaf 1005271996146404661023355322390))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 57990033)) (leaf 57088803)) (.fork (leaf 58203051) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1158785629363652716749034913876)) (leaf 1138976170883411369896696709196)) (.fork (leaf 55073325) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4407755)) (leaf 62128917192777)) (.fork (leaf 123709890896077) (leaf 4227453))) (.fork (.fork (leaf 35738356211743) (leaf 68725718491165)) (.fork (leaf 615) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 29 8 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 47830836387863)) (leaf 4227353)) (.fork (leaf 1104319288916514748262704726078) (leaf 467805692693))) (.fork (.fork (.fork (leaf 460020114175) (leaf 53332287234073)) (leaf 990414901474535384244131266576)) (.fork (leaf 121509793800269) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4227369)) (leaf 639)) (.fork (leaf 137997233119323) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 7129)) (leaf 55433817)) (.fork (leaf 70926889525345) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 57730333745221)) (leaf 98416693764227)) (.fork (leaf 673482905652448238364382035976) (leaf 4374825))) (.fork (.fork (.fork (leaf 58384681) (leaf 29139004465157)) (leaf 139105067180253)) (.fork (leaf 101716972740661) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 85221748859011)) (leaf 4456879)) (.fork (leaf 96214716899371) (leaf 139104127590573))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4555191)) (.fork (leaf 940910596906454227163330347068) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 50064736314)) (leaf 4497955)) (.fork (leaf 42334217707533) (leaf 55777923))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 693292363247137775041065943048)) (leaf 911196409186092209084383756336)) (.fork (leaf 58399683) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 469148033815)) (leaf 46843117578)) (.fork (leaf 4571549) (leaf 4456897))) (.fork (.fork (.fork (leaf 122) (leaf 585)) (leaf 673482905652448238364382052360)) (.fork (leaf 123710025162959) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 55630449)) (leaf 4260193)) (.fork (leaf 647) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4456857) (leaf 4489631)) (leaf 139104127393965)) (.fork (leaf 4587985) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 1049843277800703140339202981928)) (leaf 85214231765019)) (.fork (leaf 464449839883) (leaf 24740957921293))) (.fork (.fork (leaf 42682916941) (leaf 990414902064898750246649135120)) (.fork (leaf 66526426767385) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4506059)) (leaf 135805189939383)) (.fork (leaf 130307497500845) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 121510330736797)) (leaf 56892171)) (.fork (leaf 128108608643271) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4211019)) (leaf 4587989)) (.fork (leaf 99515801968661) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 732911281978543932467369508872)) (leaf 4268551)) (.fork (leaf 105015105871919) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 131403384938543)) (leaf 4440531)) (.fork (leaf 812149115309177476872504115208) (leaf 56711925))) (.fork (.fork (.fork (leaf 4563499) (leaf 4465183)) (leaf 140204444672231)) (.fork (leaf 473577759523) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4342041)) (leaf 4210999)) (.fork (leaf 136905775308983) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4473257)) (leaf 70927023808625)) (.fork (leaf 4424161) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 119311441764563)) (leaf 57645927)) (.fork (leaf 51407077454) (leaf 4522493))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4268551)) (leaf 599)) (.fork (leaf 1188499817268455153417153937504) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 767577834835439091427274276902)) (leaf 4292939)) (.fork (leaf 53332689936415) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 48453926946) (leaf 53975463)) (leaf 4243739)) (.fork (leaf 100615985488007) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4522453)) (leaf 128106595147973)) (.fork (leaf 4276505) (leaf 4243789))) (.fork (.fork (.fork (leaf 57285435) (leaf 633)) (leaf 4358451)) (.fork (leaf 58384761) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 46734412161093)) (leaf 66526426882133)) (.fork (leaf 99509359501333) (leaf 4342085))) (.fork (.fork (leaf 53017886822) (leaf 56859399)) (.fork (leaf 35736342732817) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 1148880900271092483464258715728)) (leaf 4407703)) (.fork (leaf 54663675) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 812149115899509319876720754696)) (leaf 841863303177095435342177665044)) (.fork (leaf 4506031) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4440571)) (leaf 4342049)) (.fork (leaf 140204578660475) (leaf 44025258081))) (.fork (.fork (.fork (leaf 43756789853) (leaf 85218258296859)) (leaf 435857973953)) (.fork (leaf 871577492225609516479488393248) (leaf 122610110881991))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 123710025179345)) (leaf 965653078595662189055595044870)) (.fork (leaf 444985893593) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4588005) (leaf 137997098901595)) (leaf 1084509830362490931463398277174)) (.fork (leaf 56908557) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 139104664461493)) (leaf 461765157637)) (.fork (leaf 4473319) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 57729796874309) (leaf 440690401997)) (.fork (leaf 4424165) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 40266702889)) (leaf 464718308107)) (.fork (leaf 4358513) (leaf 53746059))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 66524279119897)) (leaf 85218258313243)) (.fork (leaf 70926621089897) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 461630923525)) (leaf 114912724066449)) (.fork (leaf 141304358969569) (leaf 4522489))) (.fork (.fork (.fork (leaf 4292987) (leaf 56924943)) (leaf 54335955)) (.fork (leaf 4243763) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 438945358537)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4473267) (leaf 133))) (.fork (.fork (.fork (leaf 54352341) (leaf 51129505521691)) (leaf 4522465)) (.fork (leaf 101716973494325) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 68727732084829)) (leaf 111610833232003)) (.fork (leaf 4358441) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4325717)) (.fork (leaf 812149115899509316028228730888) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4473305)) (leaf 4407759)) (.fork (leaf 1129066605497276867736515969096) (leaf 452771472107))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4440501)) (leaf 4596271)) (.fork (leaf 70927023825015) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 119311307448473)) (leaf 846815667870933741150711365654)) (.fork (leaf 4440475) (leaf 478410187567))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 1188490447982663666200514658400)) (leaf 4309293)) (.fork (leaf 57039645) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 57072417)) (leaf 58384717)) (.fork (leaf 123709622509781) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4588033)) (leaf 1143928535577245169356555534414)) (.fork (leaf 53959077) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 140204578889967)) (leaf 87421443301511)) (.fork (leaf 443643552467) (leaf 4571551))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 841863304062557166928214392852)) (leaf 96218744414255)) (.fork (leaf 4309265) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 841863304062557166928214507588)) (leaf 4506061)) (.fork (leaf 4292909) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53331750412305)) (leaf 452368769771)) (.fork (leaf 53331750035473) (leaf 4342087)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 42334217674757)) (leaf 136904298930377)) (.fork (leaf 99516339658901) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 33538661785629)) (leaf 141304224751809)) (.fork (leaf 4424149) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 1257824460501553204927940493436)) (leaf 105015105675311)) (.fork (leaf 141304358985951) (leaf 42414448713))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 135805726941411)) (leaf 67626341195803)) (.fork (leaf 4497955) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 56875785)) (leaf 58383297)) (.fork (leaf 53332555767837) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4440533) (leaf 99513654550581)) (.fork (leaf 139103053652125) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 990405230067978467210733617168)) (leaf 62129453998121)) (.fork (leaf 792339658304644129070137147440) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 86322064891931)) (leaf 4456953)) (.fork (leaf 4227405) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 70926084087889)) (leaf 140202833862815)) (.fork (leaf 58384725) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 1262776220732490710621275799678)) (leaf 41877512257)) (.fork (leaf 48933703852101) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 56154801)) (leaf 40669405231)) (.fork (leaf 70927023349823) (leaf 58384695))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 47380054034)) (leaf 118211393167559)) (.fork (leaf 4210975) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 131405666967751)) (leaf 123709622509769)) (.fork (leaf 127007083520135) (leaf 4342033))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1183547452611514839356069757022)) (.fork (leaf 1119166712108040132263515553860) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 85222151577731)) (leaf 4587977)) (.fork (leaf 1178595087991454503741959667804) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 470893077275) (leaf 66528037642313)) (leaf 53332287332425)) (.fork (leaf 53332287348809) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 128107668906181)) (leaf 4588001)) (.fork (leaf 4374789) (leaf 4424081))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 138003542139035)) (leaf 141302345441489)) (.fork (leaf 4538783) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 66524279136309)) (leaf 87420906365063)) (.fork (leaf 136905641205941) (leaf 56498907))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 119311441666201)) (leaf 463241732871)) (.fork (leaf 4473315) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 72018481422339)) (leaf 101717107974313)) (.fork (leaf 4243811) (leaf 69825364353055))) (.fork (.fork (leaf 53565813) (leaf 1247920940039705221737177612408)) (.fork (leaf 4538839) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 140203773255855)) (leaf 58186665)) (.fork (leaf 56548065) (leaf 53002939))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 35736342732825)) (leaf 1109271653573455062324326301760)) (.fork (leaf 631) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 14844950634499)) (leaf 4407783)) (.fork (leaf 127008828317795) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4374809) (leaf 4555255)) (leaf 1119161876109595754168954421316)) (.fork (leaf 4432411) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 1163730740281207899548793618518)) (leaf 124808194449539)) (.fork (leaf 1010214688548219814063071363096) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4260137) (leaf 4506057)) (leaf 74225826193411)) (.fork (leaf 861672762837928402911926845516) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4571575)) (leaf 822024830477183337389646970892)) (.fork (leaf 4235779) (leaf 62129856700463))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 136904835915977)) (.fork (leaf 114912858284177) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(monoC true 21 8 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 688339999733990172990103502854)) (leaf 68725718556749)) (.fork (leaf 4473317) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 135804250415303)) (leaf 91819355463811)) (.fork (leaf 4473335) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 53328528744465)) (leaf 45631544647683)) (.fork (leaf 4456839) (leaf 70926084186217))) (.fork (.fork (.fork (leaf 450892194535) (leaf 103916265447477)) (leaf 4506089)) (.fork (leaf 635) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 53286355050)) (leaf 1208304440598833875861399470184)) (.fork (leaf 457201197817) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 66528305913909)) (leaf 4227357)) (.fork (leaf 4555177) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 55040553)) (leaf 96214716899343)) (.fork (leaf 4432411) (leaf 4440469))) (.fork (.fork (leaf 135805190037703) (leaf 48185458718)) (.fork (leaf 4309361) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4473337)) (leaf 70925010313305)) (.fork (leaf 123709085573265) (leaf 4342113))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 106115557138605)) (leaf 4325755)) (.fork (leaf 123709622509721) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4342039)) (leaf 4325749)) (.fork (leaf 4522451) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 458677773053)) (leaf 4391281)) (.fork (leaf 35738356211759) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1143928535577249675704961974350)) (leaf 911196408632676376074215096368)) (.fork (leaf 1242966761957119472988094644342) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 58384705)) (leaf 123710025162911)) (.fork (leaf 48856629288) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 99509359386645)) (leaf 1188499817268446144018875940960)) (.fork (leaf 31339638497305) (leaf 95119232573485))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 136905641074869)) (.fork (leaf 24740152582149) (leaf 2698708711537573147103288501221146424141955106))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 109411541508227)) (leaf 4391267)) (.fork (leaf 105014032031895) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 53762445)) (leaf 56138415)) (.fork (leaf 458543538941) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 445120127705)) (leaf 4522491)) (.fork (leaf 68727060930605) (leaf 58384765))) (.fork (.fork (.fork (leaf 4571585) (leaf 4489665)) (leaf 62128917192781)) (.fork (leaf 1129071441495703231432567619656) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4243829)) (leaf 53331750412361)) (.fork (leaf 575) (leaf 54483429))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4309321)) (leaf 732911280207620468745741565960)) (.fork (leaf 4276533) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 125908377215173)) (leaf 134705544077493)) (.fork (leaf 58384693) (leaf 53328528777233))) (.fork (.fork (leaf 67626206978075) (leaf 18144022437911)) (.fork (leaf 139100905971885) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fcc42e81a116052fce52381aa97e3106416c8ae917df0b341d14bed97ce1c925f5c263059a0e8c215856510dd2fa624185c508312f9e4c9868695d32ba40c24aeb95d602a25f2c7fd16052c060618b0095ff21ec57f4be38142248a5f0c62105852f7e3c3847497bb15140f04bdb873a00ba5ecc9a50d352f5e1a187f897ab13e40cd4bd391a217525e8c2730e592f3e21080c0979b24e431a4bcb85ba1eaa5e4c49302552f1e1d78042978b25ac3334bc3861e1f4a5e0c4c902c12efe4548596977b08d437c4bbb87c602125dcc0f110752ede29581c8976b26cc3544bb386a2200a5d8c8dd0bc92ebe13f8740975b13fc5794bab83462bca5d4c8db15e52e9e2ef8af2974b09dc5794ba38e762bca5d0c67b0b1d2e7e33d86e6973b19ec1eb4b9b95e60ffc2fc4b9995e602742fc4a9395262bca5cbc54115e52e560ee8af297270e645794b9180562bca5c7c9a115e52e3634b8af297170d045794b898fee2bca5c3c4f715e52e160cb8af297070aa45794b8195e61d9c57a4b7f95e603bc57a4b7d95e614a457a4b7b95e6071c57a4b7995e60dec57a4b7795e6004c57a4b7595e626bc57a4b7395e61a9c57a4b7195e60d3457a4b6f95e6200457a4b6d95e6140c57a4b6b95e61c642fc4b6995e610342fc4b678cf601fa5b2c90515e52d8e3028af296c30a9c5794b5f876a2bd25aec96f15e92d6e18a8af496b32bd401882989427284c57a4b5795ea1a7414c4b5592762bd25a9c63715e92d4616f8af4969f1eb457a4b4d892a2bd25a5c12d15e92d2643b8af4968f157457a4b4583ea2bd25a1c3b115e92d0657986ab15e92cfe579835315e92cf64028af496772bd42828af296732bd446f8af2966f2bd42f38af2966b2bd43a18af296672bcc2188af496632bd40658af2965f2bd44a48af2965b2bd43218af296572bd41758af296532bd44ba8af2964f2bd439982989413282457a4b2595ea0a2c5794b23887a2bd2590c0d115e92c7e4a98af4963b0bd457a4b1b8f762bd258cc67b03a52c5e31984f50a7e1c34128885702b21fd4443841d00f52c563d282a496270044587c36709b12bb6576854d05b12bde3c08af514262bda588c86f0c96142c584856508562c445768aa7160e0c2421d82d906b615342318279026e2c3a588c2cd07460b62587c4d103d52c264238aa716112c365548b0b908e2c2645981ea960f2ba44c98a29144e098c0c2868715dd2c1646e85e505212c0e31d8b0183ee2bfe4e889cf1486291425989570c1e0c4437e4afd859a0e8c2154af9908e168c459877715f12bee2f789e705192be61d48aa503d52bde11c805e95e724245794af58c122bce387840095e31064512872495df1064564872495db24a4575c8c315d3264c1994ae78d161462572c7ef0a312b8e276851895c3062428c4adf918e146256ec5c90a312b6e133851895b31c7428c4ad78aa6146256ac03b0a312b4e4b0851895a3196c28c4acf844a1462566c519053606ca565c519105206ca564c51906e206ca563c5730bf12b1610585f895871b4c2fc4ac183de1d5255fc0410ea92af64b387549577198c3aa4ab986161d5255bc7cf0ea92ad626287549567240c3aa4ab18c061d52557c7610ea92ab6228875495571ad43aa4aa98eaa17c42244aa78eaa0a3c2244aa58eaa1f042244aa38a32072c0704aa18a320e040704a9f8a32005c0704a9d8a3226dc0704a9b8eaa1d741b64a998eaa113c1b64a978eaa039c1b64a958eaa20c41b64a93923e17e2548c3a50bf12a3e2fc803905312a362fc865905312a2e2fc830105312a262fc822305312a1e2fc86df05312a162fc806d05312a0e1b680a70ea92a062d080e094ff08fc0704a7d870a038253dc01d01c129e621c80e094ef0384256882494eb0384446882494e703842ba882494e30384106882494df03841e1882494db038402b882494d703844c0882494d303843b1836c94cf0384229836c94cb0384075836c94c7038441b836c94c31a7c2fc4a5f868a17e252ec7fb0bf1296e1b684fb01c129661b6819f01c1295e1b688d301c129561b685d901c1294e07a836c94a320fc1b64a4f8a5e0db2526c01906d9292e1b6813f000129261b680530001291e1b68979000129161b686730001290e1b683210001290601e81b2947f25940d94a3d8cbe06ca51dc307036528e603a81b2946f23ec0d94a35854206ca519c75b036528c622681b2945f06cc4e28518945b06cc35c851894570d940d94a2983660a4c28c4a278366256c28c4a2583661f1c28c4a2387f20a62510c6190531287e15f8298943b08542244a1b836604e44124a19836622044124a178366159c4124a15836607fc4124a13934e0a62508c29900e217e2507c5fd0531283614c829d0bf1282e14c80d90bf128262128298940f17a44124a058e8e2092501c43510492806066882493ff253441249fd8c8e20924fdc97b104927e6412870901c127de412809501c127d6412891701c127ce30b882493e3209408680e093df209429d80e093db209401280e093d720944cd80e093d320943f980e093cf209427980e093cb2094257800093c72094447800093c3057c14c49df914e0a624eec5950531276e119829893b31bcc14c49d787be0a624eac3890001274e000854f06d9274600083d106d9273e000806b06d9273600088f706d9) (q (ReplayFast.packedGroup 6 0x2da45d88bfb102d2c363038362961728a45138b0a9a2b27444e78679059e09244f94aa9977622aa580cb0105192f965da824e95f72d5c08a82169857292415285590de22ed45238c2b03552c0e52381ab14ee29c423c8b0317ca2bea674cce907dd292e52582a51552049c5138a290e5234545858b0c9a2b345434a4c3d81da30f2534cbcd105629a2697c9f5040934b63858b79123934ae50d8a15144214442674d2992da166a693c92b0dc2283a692c5810971348e25c85810f7d34863e883fc9a3f1ee44c14d1d8e1a215a68dca0904392bae57582d89a331234599862e9a2f2ee460d4b098b46118c1ad80cf041e05d416080290ba221cc3d28729054a1a545848d1588e2142c2d8864b07892c2e5f58cbf95fa2fb2554ca4b155232fc152835b024e1ca434a84710b620f14325843b0a160c2454d8b0a9a271c041e34aef8ab208c2583c483142a28645138a29160e2bbc3148297016a2d740db4c5198a216ea688cbc512f9343e50f839301f52f9e5498bbf10292fbe5838bef05b12bc65498bbf11d12ba65668acb04c62ba45f38af09a1b2ec4094876f0fb531260768c489a1730fc4194d0989420de25fdcbfb1041341e02e880f0b4934162228b7b11e134065df8b571a01340e3cf85ff024134064208b4d0af133fe5b4882117f62c12620cc41080d305e1ba8c17160933f6452875e99f7098c3144cf9832a1fa44794cf7952617b40a3881499eb225465a4cf385de27045554cf197661e8a677c17b12492c465df8a93102931861b3881e962b0c24633820f02ea0b0401485d110e62c543948b1118c12bf6564841915fa0b62676c9cf18f133ae1e38ce98e020be2673c38f0631339663987d899c705e46604ce188f22f942f74cdf849e337658789be99b7009c300897c996b2efc54984d508b232d266cc179198226fc21989cb0b86306a654c19519512a6e4378565153610aa634c44118d20d7a66bc38f01792a6e5668a9a99ab2d8c443861c95372a6c512872505b22f9c669c3a304c60b32668cb5f138d333e241840f0b8a1fac5784ccd978e0822665c7b3123933263648240998f1c340894af995f2142a662c2cf001228aa661c8470a1533065498bbf102930de3008c36997f2aa42318c4303d532f65e789c69977141c0df4cb997be1c5a65bc5b10f0a08aa637cc6f10dd32d626f8c1d0bd932ce41987650a2932c605a841915d218a261bcba50d2630da657c6f5170532b62d884710d2a09bc03d80b9133e1ba43fa8857117631640ac8555054610cc0628ca0995718045518a9f112a32844a0894b0db2261a654c2d700a9329e2418725194b1fac2074ca389ce098c16683a305b1323e2318c8f0b45322e5f585a308c60d6c325843b0a160c244238c8b0e09328624e8a8f026530fe2938c3e987b06bc61e4c6598ca007a5f9c25b17e5319e633828895db2bb43094c4398861342577c4e715dd321e6438862993f250c4d682d8993b0a942ac86f099370d9c2aa4c99972618744108c978fb232562508002992702e43fa88570e1a260c3dc88e703a2023c5658c8b08320b6443787050b8a013442382e50a1620441a5864b007e1e541e280b50b62129c2388c5a9923101c1c783ca991f0b6443783a318dd32365f1856899172b2c20c82d910de17143648483135a250a644c7f50839321e3928c858fd61c6a641c14b06dd32065e68a6898ff115c2da81f298fb0d9c3244c7b89062bbe20785c50fd62bba61bcb6b186d31e65e386d098ef0d9c48a4beb97d60b6263ac2c70d412a6e54d82d89847136c2384c5b8d2a316a615cbf318562bfc611874a98e70a0c4a74c718d921c12637c42b0ac9308661088ee98db2e6c4334c239836308c1af4c1b96d2306a635c38f057931a60a68063117d2bd65dd8af495e725444c14af587ca1bec57a813b15e5319e4dd8c65856a2bb60b58c4398862bb413c4c5981721fd462c885698c71a543944c5398a616ea630c695078a317e2d8847098bb2c2c408803e98b709bc03d4aeb87462bac05a4c598b6222ec23881590d2a315413782a300f5315e283867498ab258c5c0865c98a7018c419814d0eca14542204c51888205340314c4f871e05b254dcacb08322bf64378ae915fa1592534ca6915362a840dc4c4d8206239a625cb0f043131264778c478e26035c2be8988988b1ddc2854c43826e21ba620c38f06b930de03e897d186e1bb261fc5f5187b256410d867f080a2fca61dc15900f622ec20e88570fe930e628381b4986f1e5c1784c3596d206c2619c255186320cc0e08765103130be51683d2985b275c5d8832d13ff05dc4ff8252985724fc27e847918531c4c419898901da15f447780d698132efc54989c306f2252c141855100163022613ca43096530962b087310519308e12d89890afa035c4778c2181da20ca5fdcbfb1395307e5e782a3110e2d8c0ab4c1d86ea052c4484c1b97262082607cbbf181d30662e18820982f23840e24c1594be2b1c22c82fd0f5d304e1b389ca98231e5c4a04c0f82f22052606c1cf108a252c36c84de98170e3c2034c09902a13a45484c0791c20dd2602c5070a49300e3cb81e69803079c3cb851697ff1b64448894b11c221141ba81cf16f217b25fec64917f70d9c0084bf986f212840054bf793960d9c4df4bf5927e1582581cb0109fa11e452381aa97e7) (ReplayFast.packedGroup 6 0x322603d8c891a7d33264378cc903d531c6638886e9df321bc026808e9def22cc0f54c43988607aa77ac03f08c61ac2779c03f108e204250ec70112aa2872507c7010b0e283a58cc70108ca2c62778c70107b13bbe38083ee9ddb1c040244eeb8e0225fa774c7010f893b9e2c0864d14392cf62c0837f16793b962c0810516313b8e2c0826a9dc316041144acf82961f2c5674aab8296148c5554caf829632ba548c14b090a2a4276fc14b0c813b760a589c89db7052c4c74ed98296174a76bc4a103862aaa6d9c4a1121a36ca76ac4a101fd3b4e25085ae9da312844054ecf89420e52766c4a106353b2e25084269d930d9c16d81249d8f0d9c1bb8aaa97070d9c0408b829d8b0d9c3068db29d870d9c1974ec186ce093275fc367100d3af61b387589d770d9c1364eb981aa0adc58c4eb781aa194a75ac0d5031d3ace06a8210945724844168a2a9d6324840698a1c9d5f248444e8a0e9d5b248411d4eab92421942754c92105f537a629086c71bd13a9e29083e91b653a9629088ce9ad70e3c0108d6a9d470e3c2c28ace9d430e3c24781249d3f0e3c18c8de89d3b0e3c3b68db29d370e3c2724e99871e073274bc38f03393a561c780e29d270e3c4714e91871e1a42747c38f09613a361c7841a9d1718b43de8a1c9aff18b41ab8d7e93e718b412489f29d1318b44964e878c5a0d22742c62d11153a0e31686309d0318b41ea4e7f8c5a1d3a73ec62d099539ee2c582f7143939e62c58015167939de2c585ab13e534be2c588891a5d39d62c58849163139ce2c589b09ce3162c3ab4e6f8b1619aa736c58b120139ae3a58423093134a63a5893f15fd309e4ab864f1a52309a734c79711362b3a733c797001e2aaa732c797120e2e0a731c7970aa22a4253cc797050e29e2730c7970fa9397e3cb844a9cbb1e5c0d24e5b8f2e19826bcc9311af130be3718c2e9cb31afc6174e5781ca28aa72ac1bb1455394e28f8a2a9ca310fc50e4e4f936a2cf2726c2ff1679392e1138a0e9c9312f45074e47913235fa722c1411a5d390e2548d2e9c831ed46974e3f8ade34ba71ec5831a5d38ee45a89f29c7305c44f94e378ef22c6271ac535163138ce0348b189c6321346b54e2f82aa2b3a716c303159d38ae25f8ace9c5302dc0924e27906a2aaa712c3e11705388e4328a909c430edc6f44e1f92e637a270ec04b1bd1386e0d48a789c33239453c4e17811236ca70ac2af1b65384e0e888e69c231fd405c4bf393122fca707cbed17d5338e5d88649086600442894cf597b233d265acbd91969324e6498c4899b72f1466d4ccb976a332a66fcbb517022dec66f8ce2986f2f145628c369a072ed468149ff976227fa706cbd9130d33565da8cd499a32f3c6684e0b97a2121a704cbcf0009381e5e987449c0b2f640304e0397b20caa700cbc908f537fe5e4878e9bfb2f2442f4dfb976a24ca6fccbd3050137de5ed846e9beb2ec42894df3976223b26f8cbb10be537be5d888169bdb2f6c30d4deb97a6090a6f4c9f70fad379e5d887da9bcb2eec43a4de39776156a6f0cbb50f3d377e5e784c09bbb2e640e74ddb97c21d426eccbcf0f99375e5e781569bab2f3c1824dd397b219f26e8cbd90fc1373e5da83fc9b9b2ed404c4dcb97b2137a6e4cbd9130d371e5e8884e9b8b2f441c84dc397a204226e0cbd103ad36fe5e283be9b7b2f144be4dbb978a081a6dccbc500a936de5da861c9b6b2f142b84db393a6116a541ca83018d36c65dd81629b5f2f842fb4dad97c203726d5cbd9134536a65da81209b4f2ed416a4da597b2077a6d1cbd90a8536865ec839a9b3f2f3c0db4d9d97c21a0a6cdcbc5012d36665e283fa9b2f2f1448d4d95978a092a6c9cb410ffd36465e484289b1f2f8c1dc4d8d97c6013a6c5cbe3110536265ec86989b0f2f640164d859762094a6c1cbc50b5936065d888bc9aff27dc4044d7d976216ca6bdcbb102ed35e6517879c9aef2f2c40d4d75979217726b9cbc90e7135c65b5807c9adf2f143664d6d976206b26b5ca2f132d355e5ab8d569ad32a745ea88ac99cf27dc2638b8f080605e467187d719ce0d7269aca931a69359e54f8bd70e5d2bee5df8afa9a5f284c6974b07979e2c1a68dcbb91a3533065c78cc099ef2efc67b4c1b9772306a57bcbbf15ed31565e78c549a0b2f846824d65976a34b25b3ca6316cd2c665938b18985f2d646174d19976a346259dcbcf104e2cec28d4c0f9526303a6b1cb8f19c535865e78a1514320d84591851a9abf2a4c5c78d349abb056445d88569ab712842de4d59944223ac38a83f09aaf2efc02f82570af135565dd87a89a7b2eec2484c4998921bc42ac8d3c98332da45dc8c189aa726fc6a8c3670e55353e42c8d009a9b1dac6504d458986215c36a870c95d32f2408b4c278c1e273c6134cef8e9a1f0c1e68cee991f083c633cc67019e0d6c64782cd15d2118c6a285a2987f30fc4194d4b86b610ea624c83318922c0a6a0cd410cda21ba6a0c9111a81352633b8d4781362c5629f8b0989ea342e3198d3f9a7e0f746854d4382ba350c5848b0b1629351658583089a872a6c5844d41870e17ac0a28677013614fc27a86331a7a20cc61f83ad07b934fe1d68a49054934f652482a49a772eec16288aa9a73173413287c51a6f2ee450488d5168a15fa69acbbf0bd934ce5e485469a631e2c2e18bfb9772))) (q (ReplayFast.packedGroup 6 0x3f92807cac91e61403631e8c0b1bfd402e60886d894573aac4f58b1b169a34bc7978d57146a28aa804cdcd170236b2803c4f1072621447b950058d9e03ea801c5e31636278471e5001944639627fdcffb17e13ffe63a89e71f393ff66588cfb1ff728945f64ff993c2251471e4ff790b23cb27facbed17d13fce51086cf08bd3fc664187349fdf00347c54fed963a3f927f5cf05196631427f4c2ab0d9e36427f3c1291b013f962888e329eb32ca47ac4fe39ea2270c6f74aa79c262a9c6644fe19bf63f7e77187be9c0b14b43f18e049fbb2a946224fdb9616168a7ecc6dd1c921e646bd4fd78c4a37ba7eac4dd1e453f4e4f589ef18ea2c027e8c39f1e4d3f3e53b8ea295072ca41b3827b15053f365f98b931a613f2e5238f0319c234a4535890f160132fe3f881d9197d3f266448d1d0c962bcc1e28c4918be316a6f5ccbd1c1237ac221831d1cfe27926f5ccbd1c12110c6f54fc7961e3d0a7e2cc7516013f0e2968895054636ec62a87a1190130ee7818ce114d62c0269fcd3f001a144461d4b17962e34fa7e0cab702a224bc79d4fbd8cca060c5c98fb906523ef27dfcc9d187e291c7df8c21188d3efe78189d71f7e3ddc4eb8b2716ae0fac58f8fc10dae26147558d2f1e5a045408f8eaf147228aa7e0c3eb13ae379c4648f2d1d1605227dfcb0114d6338422e885902523cb417c8d131bcd3ef660d8b7106d23eee66b8d549f73170c5c98f1b192e2f927bccf051ef13ede5a58f289f4b3e9460d4fb5993e31c27d9cd1d198e048c6444fb19a263ebe794871f1bcd3eb66898de69f571ecc1018d5d19113ea65a68da89f4f30ac2638fa59d3a0da27d1cde70e3e3e865a58f289f3f29847a84f9d9e0a30927cdca211c913e6662f8e111df63e547c58d5c9f2f257c0a98b4b1e4e02b47944f9598be384477d800d1ab93e367828f8c9f272e5478c4f9199c23c0c4f38b009f1b2bfc7c68d289f1f2e5460c4f8d93ce31d26a4cd1f1a9234747088c489f17277c5918e329ad735ac1e58dd0999f139c6674f8998863bd27c3cc21188d3e163d08dc69f0731c47c0cf61193d3dfe5238f0513de27ac7bc4f7d975a01e42968dd69ef7286c50a8f671df53de66948aff14d631d27bbc9ef1eee27ac5358b01148e3c0a7bbca4719c129965248c9c94c72d846db4f019492291c7334f719ee22fc252bc9eb160227bc5248a4718c631d42c98c529edb27bc6948c75149231446318f6c9edf3dbc4f789eb13f21af46098c9500221f646f88b0514ae29743128f0114f22bfc5318a6517c93dd65148a271ee733ec6588f7195922fb27b1cf6318e9309e5228c269edf350c3c68cef18a2292e5258f6d8b2632ca7b5c477098e37bc5898be49ed32e3478d4f6782d228344584f65971a098412a8bf79e362fdc5f34f639e0a29ac6124f619452289c2738c7a93e327bc4f88c2717ea291c63a4c0d93ea2e646064cab953a32aa64ccbb916d232625ffcbbf15262ffa680c59d1762340467587da99ff2ee467f4cd997722e3466c4d21976a2e246904f5f96ae2efc1cf857899532f146544d9382960e846c94f5d9652035444286709eb72ca4490856b0ce137764fa8521056637727acc38f085a2a0a7abcb290b160eec3384c6d945a1e5c2448c6c9eab1e5c3518d929ea71e5c39e8a829ea327d43cb88451bb93d3e59482010ce13d3651682d118d93d2e51680ab18d93d26516862b18d93d1e2f08a829e8b27d43ba8ddc9e8727d40808ddc9e8327d42308ddc9a5b2ed42638d2c9a571c544ef8d2a99f32da45dc8cf899e329946784f3f97be170279ecbdf04bd3cee5ef8180952f2f0c54b81909e7328245dc86da9e6f2f040744c79943631e2666ca1b19993cd650a8bd5069d3cce5e181ec9e632f5454e859893c72ecc4f1882e9e5f2d5c5df805e9e5b2d5c5df83c89e5728245dc898a9e5328245dc857e9e4f2d5c5df82169e4b2d5c5df8578979b2f34550851c9e472efc549850e9e432efc54988e89e3f2ef41094bdd97ba0e0a78ecbd7153e175a78dcb691772208261acbb918693c665dc8b6905293c5e5dc8b6905293c565ea8a9d046d2f1e5ea8a9d02c92a6654c8bc715461d225cfca99178e2a8c14249e5979a27944ae4b67964a1e5c3778b66952b2f0454a8b9e97432f0454a8ba0973b2f0454a8b9c99db286c6764f139682160409a81fc9e232d042c5887f03f93c3e5a0849f03f935c60a588a31ae13c3625085911ae13c2e1b3822f1ae13c263cb86ed1ae13c1e1ed8d70961b056c6b84c3d906630f40e04d439066350c5864bf386be2fcc06b857c98eb06ac63a85ee99c333840d54cef99de06aa782c1ab058e0d1a781c1ab08f213f26a0c28d0e96176c24c4aff851a1d2c3988afe990b0b6420c80b50e4a32146a0811d0a0135063d88d4099a7334c16c4aef85b20d2c1724d4b875200fc3bb881095db0ea41848aed1a952c261d4803f15da1ac2622cc450751313662683a89a8f0c242618d4712a20162632c309007e319421d4c238612118c6a54af395e60c226a4cd4905e60c2258acb1504a20562647c159191e308a663c22b198e2c2261fc2a50ebe2bbc61f4c63854a318c0934f01806a17ba77fc419016a17143ca4c87990e1062652c0b50e4a32943ca4cfb99f602d2633cc670aee130a77ec6d509853bee374899f0171342e685833f0dd1) (q (ReplayFast.packedGroup 6 0x42b27e6cc292159403e5fa90899f0e3c0a66fc5c318353b4e6148ce0a17b30845f950c19646434e1b08e32a187327486190d31842311c8608c9d217a3b4c85e8c9d1a16337c6b189bf161e2e3c4ec8c4921362bcc4e784c7163e42241988c3d17ca34dc5b1814f21962c52844d08902f2358c84d8af313b22e3c1ae86b31cbe300c4df8b0f1aa2339c58f900f098e3f345f2500f9946131c65d900f15b60cb486386d7130a3aa473a8d3717820d8461e8b15218a2d8c5b98dcf1f9e05bc30590cea18f27646a48d850dfe431a807cb1f098e276484d8af3201e1b5c4c28ea91cea34dc1b08c3d162a43146f18b7315c23f3c56390cca01f27646a4832d1b0a1bfc8634cdfa17a32746108cd917e53b4e84d8fc91ac632ec1ae8e97137e354458786b31cc2002c7698d5b1da231cc7658c0702f22e3c61089d918922bcc6a48a6b1486342c263840319ce33645938b1f1996337c6b28be5210e2f5c5f98bd3162e25dc3228b7f16e2431461e8d3702a6053c7548ca31cea1b5c30f8bc1201e171c425899114a631bc86a8be31b4242fa86aca9318de168c86a8a93179635bc6f680a3198d43564ec8a131af636143d387990dfe331c6938d4b09c237b45088f0aa01f385c091878315323c748078ca0a1a729ac8569099188d368637f82e71b4137b649e8e011bda2b147e78e6301f23d2a868cb63040636da867cc811bbd43363058f4aa1970d8473a50c798de42fa84ac7a7212942f664e89d91892426c5798d0b187e0fac85e8c3f07d627647d18fbf187e32746108bf307d6431c8648fbd187942f67e48c9d1f46291c6108bf3098e100c2e18fa705ae3ecc85e87a7187a379c67590c89f473e8c46480ad1bce3edc692805aa1932d0c7af50c7963e276417c84b51a262c647398d2f1b0a0d8451a87e51e6943161988d54a113312457989d719ce04bc66387a7059235ec33c8e851d0e333484450b7882e3caa85cc1531c663cac5e08bdb1b793e8e4eb8b4b1e4a0be47748d131f453cc64438783021e2a6443e8ca1158e3cc285ecc1b192a1f641b48cd70d7a2e4c1948d5516e62dc46e68e671232043c5628f089f9b2c945b18e3306c22c5264bc4c70b86325c6b250b1964642c25fccdd105c6374a844caf317ae04bc2af8cc71a8e1e9c164822d1ae9430e64e909f2186308462390c1193a30846858a5f0c4a312484d8af31a92422464e8c211a16297c3128c4921362bcc17e8df317f23f340088c3f16962c3c6968b1f13ba1ecc1018fc9162a0d8473a814f082e3caa844cb1f13ba131c85090a51bde2fcc35b81c5180e358c61f9089217a18946f78011161e30848528bf3098e277458f909b15e642c458a8b6317ca2e2461e8d371cf6053a85ecfc9162e42f44af8eab217208e41738e40a173328c52f86251bde42e435b50bd969627745098f251e4e08e46a48ef3217a054c6518c6f216e3a744c88ef6a18729ac8569099188d43066948a471e0542fe77985a31dee2a946a550bd969642e46518f2b0d5e282285dcca3052e32f45ae8aeaa1733bcc63790b71d3a264477b50b79de60b5c77b50b59f422edc77b90b385ae3a72844c6251bde1adc66b84c7177a0e7c61e8b89066242247b54f559eaa3992858c3611d1638d2857ca471ef142b65808a471e0542ae5c98bfaa1533c94853c6c11e4d42965c98d30a1472cfc5a58c1918d142866968b131bdd427e64e909d17ea30846238a471e0542764e88c26a13730a47bb4d0b8c960f1462f8d0b1df634746248af31eee311c64e8c20a13332746105097808a2e045b18d691e9542561648d7a9f1700347c54c0d97b21ecc5b08c0ca12732dc848c7a71af5423e2778d7aa11b288c21783f0a1170b9c71e4a099412054c72481e51e512fe63128d6317f237ca844cb711aa9421e5c78d6319ba3352842cc5719a9305e60b8d5ea107104c465906d21033ab407d507f9dd2173283ecb51082e3caa827cb85209d41ee5a88f28a0f302cc795507781761bdc0a18d90a0eb2d4c3918f2aa0e73a1c3678d731a1e1da466250719632390a837cf510d7941b62788393198941ae27883c101f541a64c68dfea0cf3d441784b2f942a286c11e4b3196622cbc7245065953a2a7c7014d738f4e1b3c6b95063892e3a7a830cbd318a9417e7558e40a0bb2d34792505b8e7e2c84697505997da33ea63dc4e703b21fc463d505783b21fc46624c97992e306a7b8ccd3067214e47b850559696355a829c76b14c23032828cb791ea1413e12a8be69ff7334c30a85a71ff5405662f90151c2141366848deea01b4034650504b961e298a824cba318d9411e74f835ca08b37742455043980e3d126c0c7a71b0140fe31f8a23133240fa820c2ab1b2140e681c8cd2a07f2d6c72c503196b640c281ecc05096d40ee1018d5ca0730aec1228ffaa06f4084618501793c2405a59cc9e11426257c2f18a231c7a2ce45998e49023e3c9281acb4b20673e840568f24a0631a3c72c502f9046054c22f82691e712ffe5ff8dcaa05b40b46694d7d9c222f2c3f18cb70f4e35f2816c3f509aa3fea815cf25205323246f3502793b609746c2502598e636ea520ca3f1482391a811cb8d1a69408669b8c68a03f04a46f3501d8f66298a80dcbcb194140665a68f2ea02f2c8439f8e3ca02b32dc23f8c5aa0272c6c7fc4d539aa6378a808cb1d13be) (ReplayFast.packedGroup 6 0x2e1c60c86bd06d2304c66b8e911d3a00448628de3158235b45b686811e022a5c5628bd11cc6282c87187210dca278c6fd4a05993a30846238f0317ea3efc84e90fb1486100c4ee8b1b13d6342c5f98b51140a32746108c471e062fd47df909d21f630845f990331a16297c201904f001634246f75033987a34dc7458892940b30fc48790fd187a0eac1988a051f9239cc86589e912263ea44658ea91d5640ca51bc90f219239ec25a4e73829e12d481949e993ba2c9c4f48a131ce634bc79a8a371eae39e2502ca5f097635b435b89c31d2642cc8638c11153241c45628e66a0e3277443e856317822f5483850b3932242ca897ca5f09761e846f9910397fa36ea7dfcc9d184244345f98fbf169a2d1c61f8f6518793efe64e8c21221a2fcc30889dd164e273487d8a131f7e170c0bc8b8d17ed3efe61f8fbf220e379c6c288c90f32417417c801b141d433e6518c6e96df267478c90ff98722c32883c6d720a23aac864510d8c22277458d8b51221a34dc0a78ea91cda34bc73a86d7119627646d4881d1e6d44365a8861113ba273458d89e720a2379c38f8f2911263aa474088cb223d414658d89e70cf2016c7408ee3223d44b664e8a47225933fe3b58b0519fe41444e1512da25a29ac5808f032132311a896d0c3201e44b4886878b163a342c7c391071f0e1e2c58e8d0b14c22e64624909b15e637bc4e190ff1a1629843c58def002231f458e8c49213612ec5b78ce11842311a87fcfc921fe2dac5628e6309d230846238ce11fbe433c3be8b792205433e530878b1bde1adc66b90cf1fbe2dc43be9102a1ff426c7e4878b163a342c5308af321fe2de47f1890b162a1df47ef8ce11842311a87fd09b1f92342c530878b1bde2c7487f85c7225e1adc008909b108221647f08bb3102633cc76284151a8d44be6708c21188d43fe6858a610f1637bc0088b1d213643fc897838b177a2d3457988411a9e3f840a482f90f7e2ecc5028a0710263a1c7748ee31d8a351c7d08f2b1b522f0c49a826908da4402897cce11842311a883d0bd0b8629845fd8b87187a0e7c8838ce11842311a886cc3f1f0e1e2c6858a61189237bc0088c13221a426c7c38a610f1637bc0e28c07209e30f458e89cf13a234dc44989f314c21e2c6f781c5180e413c61e8d371d52232c5a8909b15e6270c8858b151c12340c89784bb16a229843c58def002231f44e1909b140227f48878b79170a3d4461e88d51a6e224c0a78ea91cfa39fc73888cb1b62340c59689e4a21f27f450084bb16a229843c58def038a301c0088c7d0d6e426c67b8be704aa30f446a8d371126053c7548e7d1cfe39c44658db11a062cb44f28fe316fe30245638ea2a25f1df47e4510da17a170c7b4512da13a44b48868c3f13ae2c746248531203e1b5c4c2805b1d5239d47718b1d222230f48978bc121362d447048f2b1a0637ec61e8bdb10a62f4c47e904f1f92351c00587a1221d44be7b290bca25b33846108c46a25737846cc912997662f0c74e4fc3877a3f0a893cc69224b2e34698512385fa14b42af8d6d207a3722890c5c314be12ec6b68011038a304c88e8c34a23f36a46fd88fd13c544760ca80271555446e5c68bfaa233275c593814f130a3ca4795871f1af63b9c4dc8e4aa2271b0c88981fa9f5b34dc79489e30e3e3eb42c64dc598062e146eb8b73175635547348cd71d4a02941ae87071b8a2b6c791511796a23cac4298d02a22b2f2c2709100a227138454c5111968e14346fd510f98e636fa886c9d71a0233846108c469a0304a442c8d00a21729845b2890b1ea138265a88d370a1a3aa44658dfa93cb2f4c5798bd512162c543f68d4713ca1e847048bc11b7544268828d46a20f21042868fe0a20b12ec3d08d6d1d8a0042881cfe312162c527efcb4d1a9e3f7c68151019b22331a7f0cb4d1fc23c925b7cb4d1082353c17c87bf1dd23b8c7958dfb1b522f6c4098bd31b721e846a350ff94c21e2c6f786b713862e6487f8a610f1637bc35b8cd7163a2dbc8678ce11842311a87fce63158a2b1c627878b19e63a8c4c881a70b49433e5a688411a9e43f43df8c3d1dc60cc46aa8bb31bf5430e86190fb21d2433c5238c9d1a163e1c8078a61213a1e2c8528def217a00445878f8721fe2e2461e8d371d16224a87fcb6117ca199461e8d371d16224a87bd0f71bdd43f65a58d371a463d7a87dca4721b943e652f82fd160943de6848b8f00162f9a87ac4bb16094136826800aa1e719146c550f19532158a876d0ed1ac935c656286011ae143be29e90ed94a236e2875cc6f0b46352a874cc9d148e42268448d28a19f430c8678a4721b9433e8618c9d219e342c6248f8716c2433485e8da1187a34dc7458892a1cf29446dd50e58cca0cc486b8ed91c2d27664ec8de71b0a1e643f290e3963e2c9c5098e731a5e432c69390e194723cd286fcc4f0b4943764f38c9d1da5436e86c8ed51d9a16946d982d717b9436609182591b65435e33290c49bdb2c8c8654da1971e09543328be721ab33745f250cd94c22d845c785c318361af46098c951ea226fc1f38cf71c55433e64e8c3f1f0e2d844eb90cf148e11746708c21188d433e7d190cf217a1b5c5c985c31d56306c8648c95187a1f643328be4a19f275c523901f19c230846234f5396523d4a606ca610ed6225460650c78246096474e4f879f0e)))) (q (q (ReplayFast.packedGroup 6 0x318c2c98b1d2186384468e8d1f1a1631dc57989ef144e28a47bb8cb3188e31446348b51183a2de45c88b85186234dc0a9814f1d523e0c36b88cb1ec642744eb8e75178227944578ef31bd244dc7e98179080644ec8658d5d189a14b489a8bd3071a3df477e8fb1074d44d66f089bd1dfa091c2af8fb1079638324f2c9ef1ec6427458e8e111a3a0f146fd8da9176626f477e89e5226a05e45e98e6d163a384468e8d1f18be316c89a8a6b1f3a42744eb8d85080639d46f38bcb0f4e32dc1708a7321c530761e28c5f18c6164c6598c511eee31a45a88c4718ee2c747088d1d1a3e307488c817909ba119c3bd8c3314ae34dc5368a6102a6224c0a78ea913e23e0c74388cb13ae22bc779876b208e347468f88af1f063bcc50d8a171c260f1444a8e79112a2f4c8848aef1df139e66f089bd1dfa135c3d08e79226632da823cc5b208e432c3598d5d1a6a2d9426a8acf1e8944661e28c5f18c6164c6598c51183a2d4458e8e1117ce1acc88c904714d63e7484e89d7115e3a2436e81531c663ca4795871f03b635ea744c40317ce0d745a88f77188e286450b8b1d1a3a347c1e28f831de63ec477e838d216235742968e8917ce26fc6a88cbb06ba1acc5d989bd1862431459b8b73158e44c2744cde10826232c2e68e891d522c6470581931e5544661e28c5f18c6164c6598c51183a2f9c0058c7316a22c2c50a8a19163a384468e8d1f18b644645358f9d213a22bc7d68e7f1d16104a88ccbe7001631cc3598b51078a317c6318593196631445858a1514322c7468e8d1f14ae29b488589f11aba22bc88c910f1d16104a8a4ccfd169a45245388a77160232cc6288f9d18ea42744eb8d00a2932bcc4f78cb318a23d8c84e859d13ae32a46d48dfb11fa3a046f388c920ba3a2c0a44e818cf21b5c7408eab1ebe278a815c6dd12be40aa654c8cb0b9a3aac689902a99b7336c6548f00a28f2e340bc8be7228b002c2e18c951ed1450e2e18179171a3da460989bf17cd36963f28d851b4a3acc04f514186c2358489fceb900dd44f65638e22a2732e3458e8d1d15e629c453b8b031602311c6598c511f3a31d484e8fbf0a62016c2e18ee3222230cc88d8c131ed144ee7088d1d078a317c62d913b078a317c62d8e111a3a2f4c89c8efd18b207543598f2107ea1354642513b9bc226f477e84d7227307c42af8a72a26f29843b58f511e823d0c7a284d31d963b443b58a6114de35343618a89158a2b1c54c8ec7159e09644c8850909ba16926f4cbcb0fc6424a7b1cf6317e929ce5398fb11bd20f2c47c87071b923e142968bcca26b2f4c7368b1d1a3a347c62f8a5714da27c44eb8d851cea379c5e587a7196e438c530876b07663d4436c8e0ca267028c6b9513189aa3d2a823cc5f14ae29b488589f11aba275c8584fad93ae38cc88c8f371d621baa73fc40317ce26fc6a8835d0d663ddc6238e111a3a347c7c18ef31f623bf462c8de1176626f46188b37218a2b1c26a845916e631b27d8c1f10abe3a7a62ccbd31806397c7088d1d078a3bf464087ed1aba14b462c4b3788060eac74f84971cd144664eb8153052e38cc7948f2b178207945ed8e7b217e446444a8b371a222f4c6cf510f94c22f9c4df8d510d663ddc6238d1f1c263e0c779876b112a3d445b88ef915de44245e984d71bc23bf45d989bd218a30c260ecb511eee311c58e8e11078a317c60e910f02f230cc52b8d371a7229b40a78ea91b5227c436b89e4a21f34744f790331f062d4458e83c5221e29ac7ce909d13ae100c7d88d1f1bf636a45d988fd12263bf473f8ef2a21f27bc8198f8316a22c7462f8a5714da27c44eb910f1f6236a260ece111a3a347c4f790331f062d447bb8c47163a0f1462f8c5b183a05e4233877b1866295c69b8a6d029e3aa44f88e6d0dae232c4eb8d851bf636a46f38e75179626f45e987a71dfa32dc3d08e7921c530765a889ef183a29ac7ce909d13ae100c7d889d716a22c744e68d1d078a37ec6d48bb311fa3bf47d68ea90dae379c3d38cb705c2411a60ecb5113de0f1462f8a5714da27c44eb8fb113ae2d4458e89cd1a3a347c1e28dfb1b522f4c47e8efd1f5a053c7548e6d1cea1b5c6f38d850f4e2f2c65b90e30ed62c441d98c1d1b9127964eb8d85072e39d273fc55f208d443e5308d1d1a3e244c3be8ef31aba44063b58b1116ca410a73cc76b076638347abcc911bf940ce5a88b1d139a08840a98dfb1b5234dc47e89e31d62227a823d04716213ec646585cd1d523ec2871cef3020e3cda884ca611452289c3b58cf517fe0fd46434c77963a384468e83c518be29c453b8a9f15422c0c5808c47196631446348c751f3a2d4484e8fbf13ae14c436b898500b638247548e751dc630c461991171a0637ec5c28c5b17a623f45d9911b1dfa31dc7c24b6da1362bcc6148b02a23726fc5f34fe98c4e3fa27dfc9d7025214c46f3512d93ae407a861d0c3225a291c7df4b1b939a243c5a68b1b13ce3ea46fd88fd0efa244c4f189e90dc9281636e82211c6643ee6c283971b513efe6858c9d1842311c7818bf51f7e427452f90fb08062c6c4f58c49140a170c88d8c3f169a243c5b685c314be12ec6b68011182630645c38c3d073e3f845d989bd22112db67e48b6d12263ea44658eab15ed2db64878b4d146e30f41d585c316d2297c20189dd139a2c6c4f38c3d0652) (q (ReplayFast.packedGroup 6 0x35747c182a302a636ec52890b4a1e343c45a6878b1eee0f1462f8c630b2632cc52f8b1d1a3a12ec8908df318d21adc4e18011038a31f459b878b14be12ec6f9801118fa270c60186b71d2a3ddc6238a151432347468f8e4f186234dc0a9814f1f0639c47798fc309ae35748978bc116752cde77e8b371a6e26f475488cb1bc12cde6018c111d2a32cc6288f77188e2c2c68e8d1f18620cc459b8e93169a290c50a8a19163a44ac0a9814f1d523e0c73888cb167637845e08bb3189a431c5628a9910f944ae5858a15143244ac5a68f2b17b6088414b8de11b3e2ecc5a090b51ae23132895ce131f023e0c6648aa518992cde6ae910b1f863f4c77983ab1f06054c85a50f198b643c45a6878b196631447bb8c4714be2c7468e8d1f078a054c0a78ea91a4a3e0c73888cb0f7e3bcc6b08de105fa35745d98df30a5a270c602910b096e3f4c59b8c31073e26f47938efd17c6157c70150f1a1e2289c59389d11a6e41d47878d61143a17ea878cc690b8634c46f78b870d6e270c0088c311d2630446098c3517b643c458e83611ac217ec0378eeb1d6a44aa878cd5d21e22f2c17e8ef31f06088406f8de12252366a878d0f10442037c6f08bb3137a3a7477e8bc3157224d46cc8a99178232842968c5ca1e330447c18ef30a5a43c46264c779a16452452f864b078a317c6318593163a430c7088d1d16da347c63b8cfd169a27947ef8a7114ee2c046598c5118ea353c73d84b49fbf2bcc7bb8cb3188e1e2c7ef8cb318a21e2c7bb8c4714be347468f83c517a60e343be89131dfa35748918b4d1cf639ca891cc6922461e2c52f8b6512163f8a891cfd322462e1c6985123986243244af8f8322463bca7efcfa9203608844658c691f063aac7af8f2f18622e1c60c8c13002235b417e87811de5279632583c518be318c8618e111a3a2db463b8cfd169a45242c98b1d1a16316c4f28a7114ee2a7454f8aa115462c046598c51195a3f7c63a49e595e63ddc659912118d239ec73950f1958a01e43614b378f16297c17e8df31386304435b8e9314860ca459b8e9f158e04bc8784e4f8f160cc460e4f4fa07a372a787ca1d1d163c3c7a78e4e983b297c43891049dff139c5148a27194a2b2477f4bd197c6368a840ce8b03f135f67318ac51ccd32a61e28c5f18c6164c6598b0314be4494634878b159a2b2c54f8a9d1a3a347c5e9838d0efa33d477e8d5d1de6371c69b8153199e3ed267aca5f05fa383481e8df2a0ff41fc68151279c0a2bcc4f78cb318a23d8a702ca7118a63e72890c78b224131de685914914be192c1e28c5f18c6164c8618e1118ee3ddc6598e0509760f1462f8c630b2632cc7bb8a5f163a1e2c6b6801118262adc6348b51224e34744f783c518be318c2c98cb31eee12ec3c58a5f1ada00446098ab718d240cc5a881c5180e31f44e186b7188e2c745e98cf5170a30c469b8ea9119637ec5d988fd21663bf473387a1195133d65e98d1d1a3e3e0c5148a2718be303c52b910b1a6a33dc6ae810705723bcc3378cf51909449e6d48e8b0825381662d8e050f1631447bb89ef14be347468f83c5071a1df44898efd1aba449c52f8b6512163f8a893cfd302f23b0c7798f832066449a702d01b18d22e346984c779a16452452f864b078a317c63185932186384468e8af314e229dc5818b011966314463a8c77078a317c631859319662c0c5518aa1153e2a7452f8b1d1c2234745e98cad071a1df477e8d5d1b8e38246348b8d1a6131de63b8b1d16a2340c745841298ef31a45c68d30a0372c745a88da91d16104a761ca5f05fa3ec435b8df2995318046dd4ab78b863da26e3cb03188e2a8454f8c3118660cc45c28dc71b861acc5884dc395422a746018e6700f231526e3c871082a102c6e38de31db20fda88bcb1d0dae261402d8ea91cea3b8c88b4cad97a61e2c52f8e111a3a0f1462f8c5b097635b465686b7138600443f68c6b182231f477e85630f422b146e18db9156e3c028a4c64b078a317c6318593163a27348618e111a3a2db4685914913d6279c4ee8cb315e6314453b8a9d153e2a845518c7517ea42743088ca90c960f1462f8c630b26452465990c31c2234744f58af31606279c6288a7718ea2fd484e910d18d2170c3088c47159a2b2c5518aa1153e2a744ee8b1d139a342c5c68ec3171a170c58e8f690d7a0da46098c1118d6446c6198b47203617346d48dfb17a62ecc47e8f851df93b0e7e48ec3171a170c30889dd163a38441e28bd307e61df44898d5d18ee031488d901b18660df47218b471e6a289451a8a39140a384468e8d1f1c263be45778219199e327c6388ca51de619bc7068e05179635f465b86cf21021b5a761d1391b5234645a38bb3186230cc88d8c131aa2326c7618f19218a378c5b98b71156e3b1c557899d1bbe3cec6ae8bd121963072654ccfd169a441c6548de71b5237ec46487a717a62ecc47e905d196e3bf417c89351b8e406c7658092983b1b944f151398b9a1c8468989d898ef304c7b4501b9a262c646c28bc12035452632583c518be318c2c98b1d139a430c7088d1d16da452432583c518be318c2c990c31c22342c63b9139078a317c63185931966314460e85c31ed230e460989bf14c227e45b48a9313ca1374274913d1c5927965c68be6983b3f4c2e18179171a2c440058c951ed131de32583c518be) (ReplayFast.packedGroup 6 0x2d8486b83291fa539ce7bb8c471ce643f47388c311ac22e2433290f2a14f0e7c8538f5ea1e735745b18be49d8b30c45c48ec49e6343f43608d229d8b1ecc5878e931486199419890c717ca3b145b08f309a470e7c69b8d231e4d305e3d9878b14be12ec6b681c51dbe301c6848b8f182e358c67b8a5716c23d041f390f2a16b3ddc62385931a3e384c1e28c5f1a5a295c5318d65171e2e5c5c48bb312d233f46188efd1df20e7c69b88d502a6224c75e8e7d0e6e2bd275eceff15dd32a683a8e8b112542de59191409b8f32543ec8dcca20b44144eb8d1d1a3e0f1462f8dc7216e35747c18b631de632a46db852d1aca2dec4b484c714ae29847a18ebd193642d2882cc691726170c78d8c97192a295c3ec8a62a16b32046ea4ca982e6300c68e8d1f1de63df462650b782a642da83fc3971c65370e5c98cf5192e3f4a4f4cbd31a3a0f1419b85371dfa35744b48f0b96c637326e3c36116463a2c71a4eb596ba32127d6cf77188e32cc515cb4b168631a46188c970cca295c5b08fb8946f31447bb8b0b142a286468e8d1f146e347468f8a6114c6412c3ec890b192a31cc6ae8b231f5a28aa51bcfd3098e325c6b28c690fb205cc6398e5f180642fc7e18fad16463572865c4eb1df933d6530876b209534e662f8b8f19ba295c5308a6320960c9458783e7180e33dc7174a2b98d242c62e18f1a9ae732dc33c8e871ae541c66038cf699bb131c6b18cdd1ac9412e5b0904b1e8532b6631859319663ddc36e81532056379c67e871f1e5231a463bccd9219a295a702ce0518c6164a8a4c64b078a317c6318593163a430c7088d1d16da347c685914914be31dc4f589dd19662bcc54e8a9f15462b2c5668b03188e1e2c6569071121e022c67e912518d22d44858878b14be2c7425d8d6d138607146088c071942413c5e08c311cea053c69b50b19f9242c46ae8a2b1a6e34e40a98de1199e26f464f8efd18e23bcc1238cf494571e2c52f8c31209e002c6848deea0e3192c68590c31c2234745b6914918ee27ac5798cad078a317c631859319661e2c5818c47159a2b2c5518a9d14be41c47e48a2b17b2432c59f8b4d16a22d1c67e8c69186230cc2e18c1906d230e46098947002226fc6b68f2317961a045f18d8b196e28dc5d988711a323bf475a8839013e36aa865cb0315462a8454e89dd14be2c7468e8d1f1b52088446585cd0e423aa458c90cb178235746e38c4d158a2eb40fd8275018a30e464d8f0b1bbe2f6c5bc8c191e5631a2515c9dd18be318c58e8a2b18be318c2c98cb31606297c4f48b51224a31a24f4c9dd163a36a446587211d52432c4f48d37224a31a2515ccfd1f52232c5158720a243164c7bb8cb3224231a2878cbf5224e27ac4f38cb315e6314453b8c74946f335c6f182cb146d371e5658acd199e327c6384a379d22335c74e8de315822a5a838c78b13ba297c58e84bb1ada1adc4e18c1120e232845628bc11e0239d4859872117663462656c3c518be318c2c98cb30f162c0c5668acb15462a8454f8a9d14be384468e8d1f17a632b41c6877d12263bf46ae8a37121e33f46e3912519ea31a47798d3702a6333c7da4a378b262c7451b8cb30f162c0c5668acb153e2a744ee8dc7168e43c43c58aa1153a2c745c685c318321af46418c031b86315420a8bc11c2e39d45d987211bf543c663490f11a6e31c40a98ccf193d43c667a8ef2946f33f45a68a37163627a43904c779a16452452f864b078a317c6318593163a430c7088d1d16da347c63b90f114be0f1462f8c630b262c747088a7114ee2a7454f8aa115462c0c5808cb318a231d442080f719fa41fc8928c6916a232a468188cb1d5241f283fc78b1966311c52f8b1d078a317c62d8cad097637cc00881c51826301c55b904f18d230c45a8907f1a6d43c65798b0b1eee32cc6238a430f1643c43c583c518be318c2c98cb318a23ddc4f78a5f17622c747088d1d177e44946348b51216a0f1462f8c630b2632cc7bb8a5f224a31a45a88bbf15261e2c62389ef17622c7425d8df30d6e270c0e28c07209e30c469b8ea91196126c33480af1bc22ecc4de90b31dfa44142e3838b17ce2ddc6be50b598b6420433480af216a34e469b8de102a6053c7548bb3137a39c430f8efd1ac235745148a15142e297c7088d1d1a3e384c77c8aef225e2e44652910b1fa605e477f8bd1142a285c5e588511b452f466f986b7038a3a7c60382e115e240545e84ca595de297c4e186b31be62f2c6d18be310a23c8426e8ca4a25f285450b8a5f225e442c7e98179181e002c1ae8d091d3e37cc31c8bcb1d46368c5638bab17c6182c636512f93861acc6f98d3517962f4285ac3c518be318c2c98f7714be1e2c6238c31209e002c6848deea1e333f45ab8b4d02ce43c43c583c518be318c2c98cb318a23ddc52f8e111a3a347c5e990b5071a0fcc3be8efd1aba44bc5a68b570f16297c58e8b2713a23c3c1cf8d3702a634947c187bf1de63c9c17e852d17c63d3c6f94f0f944e3c3a897cc690b8634c46f78b79172a1adc4e18f751806442c7e981f11d3a105464f8e6718e23df477950b597a62d343c58f77078a317c63185931966297c7088d1d1a3e316c25d91211be631a435b89c3002231f485a87a1225e36e43008bdb1e56054c7c18c4ca16b0f1462f8c5b17a62c2c7088d1d1a3e3bf462c87ed1de6))) (q (q (ReplayFast.packedGroup 6 0x26fc5818c4718662c42515c32d1b0941fe8408b03159a2b2c8618e111a3a452432583c518be318c2c990f119664274634907f199e054c69b8d38a0ff4204861864b078a317c63185932292342c83f81531a6e34e283fd07f1c2234744fc8c9f13ae32cc62889d1139e192c1e28c711456384468e8d1f1a7234dc666889320160c9c82587b319563132805c9d713a2273c4fc8d1f13fe27cc37f904b0f6632ac6264a2b9f9233344f48d391a6e053c6f68d5d1456275c5518a9f153a2c7c37f8e7520962f041018ca120163832515cc2d1ced3e8e67e8da51f4628ac634900d0b863fc460d4a2ba13a275c6598b03188e27e432583c51f4631a42e18c1b0d7a32543ec90731f9228ac36b89851d5637b48648d5d18622d8c3328be494570cb46c24ca984720ac47e24c778c960f145e58681097632dc7e486cf082e210a6d2c45d07d63f128a0ccd51ab9403636e89d7225a361463a8bcb1602328458f8bc11c6535fe3b786ff1ced32b65b181290f1232b46e6816f1dfa06f422a8d7e995b2ecc4b48d7f08aa3bf24eccb63176a080c64c50739a3a347c5658acd199e327c6388c1115462a748398ca10c0231324f4ca7714e2347432583c5179637a44ff89e92095424e5e584e1212534e65818c47186230cc8278da1137e2dc46a890d6a0ff38445388a771606311c4eb8cb318a2192c1e28c5f20fe1b740a9912d1bce361469b8c75179630c45808665066234e283fc9d713a2273c4fc8aa3153e2a74708864b078a317c83f89d713f233346f38d8513b21c7c0a78faf1e722ccc0ed8caca0ff316c839907f168a34dc7d78ccd112644b46f389f3175e1e9c58f8cb71cea048c5e0900ca0ff2c0c6238c31066219944eb864b078a41cc6e18ccd1bcd34e658f8d391b86316a656ce8b1c69370e5518a9f175e1e9c65b81231d4e05f46ff4ccd9d621b5a839c9d7139e27e468e864b078a2f2c44a84e11b0a412c65b86790dae3a147568ccd20e527a637f8fc4a293291c32583c518be45248408c6314e229dc4f44fad958e398a882cda911fa37ea4f4c59318a63e3269cc9d70dba054c7198d851bce076c38f8f3893b3275c4e889cf203e276473b504b959a2b2c6678d739a3e3bcc64f8c709f5f053c4c28faea103430c7088d1d0c960f1462f8c630b2643c48a48b6d1a162bcc1e28c5f18c6164c6598c511efe3ddc62389ef13d6384468e9081078a317c6318593196631447bf8f77142a285c7088d1d1a3e384c4eb8d7320960f1462f8c630b2632cc6288f7f1eee2f4c69c8cfd13d213347d6910493d30f1462f8c630b26275c5e98d3919fa32cc6288f771a3a347c7d18c691726170c78d8c950fb227a46e18ef31f061b746568d85166641fa825d04b216e357409e91410fca36942668cfd18ee31a477c8ca91d7a1b740a98d7b0e3e105c79c514198be318c2c98cb318a23dfc4eb90b71aba080c5858d1d217e347a825c9d7142a285c1e28c5f18c6164c69c8cfd20963ddc6238cb3167e2ccc5a58b43228231a46188d5d0b863c6c3328b631b8d412e82584cd1b49412e1e28c5f18c6164c65991051eed35ce1e28c5f18c6164c6598c511efe384468e8d1f18b635cc8258f77188e0f1462f8c630b2632cc5e98d3919fa13345158bd3078a317c6318593196631447bb8c471452289c68e8d1f146e2e4c5cb8b8918d230c41cf8d3702a634947c187bf1de63c9c44a8be3181a3f4c2638d650fb205cc62b8c731cbe300c25b8fc31b9637446ae84590abe125c8658c84946f2f4c62883c5146e347468f8e131df22f4c1e28f831de62bbc44a8cf51fa6100c2638ccb0fb205cc45c8c731cbe300c8598fc31dae35743008c371b763bfc3d090caa097412c6598c511efe285450c8a171a3a347c7098b8f1a721ecc44386451aba2c8c5838eb5064e41c459a8d9f052e39c42398da31df2214477f8aeea0e3275c7bb8a15142e347468f8e1320e21b740a988f51af6368c38f8be31e5234d48a28c68a0e33be45918a151432285c5778eff16ba367c738847310a2368a75acfb51de5412e67e84cd20961ecc44386451de635745918b071f69412e62f8c630b2632cc6288f77188e28a45138a151432347468f8fad20962e4c5cb8b8918d230c41cf8d3702a6053c6928f831ce21efc7798f27112a2f8c6068fd3098e35943ec817318ae31cc72f8c03096e3f0c6e58dd11aba116424b8b231d6a367a825cc511a3a347c7098a371f063bcc67a8fd30806131c66588b921663e046644d739a3a347c6b98bd30f66221c3228d5d20962c8c4eb8a1514322cd46cf82970bf63e0c6898ef30d0a3612825c9d718be347468f8e13195a3e0c7798ef91646275c50a8a1915de3bfc5ae8d9f0bf6344c3428d849ae7317c63185931966275c7bb8a1b142e317c6b98b8f19ba295c5308a63209605cc19283e720e239a26b9ccfd1f4631a45c985c31e361af461c843719b62f2c2708d731b09420684e8a5f0f1642041e28c5f18c6164c659878b14be3ddc6238d1d1a3e448425d8d6d0d6e270c0088c111cc22c3c60990b50f66358460b8cfd21463cc47624d61961642fa840cdef214a316c35b801118d2335c5878c13216a2f4c8408a5f1bde071460389c31eee311c62f90f71ac630cc52b8d372216053c6ae8e711ac1420667e90a3210239cc0238f3118622e243328be516e2) (ReplayFast.packedGroup 6 0x16c7718e6f0dae3ab475486791d0e3a1474181290a6235244e68b511e52340c8828dfb04d22f4c6a38f331766281c3d08dc513be23046c88ced144203ec20f823c9b8b42fc0798b111b8a1aca574cc9d201d45266398d1096172c2c54d8af31a3a38448a48ae914d632746108c471e0642b45fa8e0f219e3fc484e9003218627848678c6f098e208c685805d1592100c58f8b0b15362bcc68e8e111fca3f2485d8d2d19ba1f6445c8c3f1a123a7c6f8893d1796331c57e8a2318ee4012801cb0b15362bcc68e8e11218634a486789e1142632746108c4713ee400c8678b511412288c57e500397e6451c8014e0f96162a6c5798d1d1c222fd45358c9d1842311c85690c3219e383c805909d201a30fc26390cf052e1d4c223895f0cae100c5358c21188e42b458f89cf16162a6c5798d1d1c222fac5a58cbe97d72fcc5c98fbd0b86325c7dc8c19187a3e9c5e98b6318260e7c8648b4317862c540088f2713f6003465e8df1165a2fac5e58bed1ece28fc51d8a3d1a761c7c6c88ee7095631e2707d0cf12be2c2c54d8af31a3a384464e8c21188e430c4fb8d29195a2fcc8a38c3f169a3f2c6ab8e0e95d32c2c54d8af31a3a384457490f3219e43744f481530cae257c64e8c211f0e311c52e8ce10f1642946f790bd002207145878c07191a30fc42c8b4b1e4e3c9463789fd20e62e5c5c48c3d11aa346c57a847d15d543ce5748b0b15362bcc68e8e11219e054c32b895f21ba27a464e8c211f0e311c52e8ce10f1642946f790bd00222c3c8798c3f10b22d2c7938f2513fa41cc5cb8b89187a342c46a8d1b15ea11f451d9058946f131c02e8403172642942e18c19150e0da46278e9f15ca169285dcb1f17a62c5c322873f001a42ea7f8d0c313b2402c694500d898e430c5c78d63137e2c3c5f28b631f162c52655cfc912ee0f3c78e500b963e430c4f08d1d1c223e2c7198fe5162a3f2451583eb210e30fa515c6dd13c228aa656ca6b193a308462390ad13c2284c5a88a21141139de79d8de293b31b7458f89e10c2238cc515ce3d101a3612839cb6117ca199469b8c3ca1e72d846d08d37187927a64af815315d22c2c54d8af31a3a384486e90e9193a30847c38c4714ba33843c58d4f187e44946f790bd038a34dc603904f18792ba65858a9b15e634747088ae913d2433c86e895f193a403c6108f87213a311c5b090f319c242f47dc85c30cca30ac61e8c13137e323483949e9a19e257c5748b0b15362bcc68e8e11148a437464e900f18423e1c84e8c4717322d8467090f3217a2da45c985c318561af460989bf1f72199461e8f531cca39a45688d5f20e741cc61f514193b609744ff50f396162a6c5798d1d1c22437464e8c21188e33847c38b6102a61b748968d3708ba30f46d08c3e95d3433c36e8b0b15362bcc68e8e1121d232748078c21213a311c7df8ce0a0e7117486450579712415a646cb8f19ed40865e98645197a2d747fe4cbf98de334c867895f17da32fc57d4c7783b232fc5f44a4d949a2f9283fc18d00463fd282bc66517c9348e22e8fe694d3270c60186b71d2a377c5348dd693f32c744ef86111c661dcc71e5003987e3f2c8018afc9a171a946375081971a3c628a4cc7f2187291c8618e111a3a45245b6864b078a317c8408b03188e318c2c98cb31a162cfc5c98b8f171231a467e8c3113f234dc69190571125423e2998843141a423a68dcb451a35341e2dc8d06a0a72d848294fa39dee313268dc8d51a35342e84090c31c22347432583c518be318c2c98cb31606311c8a48b6d1a163e8c52f907f02a631dc6598b031a62408469c4c7799fa31dc3c58a5f1a6e3e846188bb70cca37bc35b89c30022335c74e8b0f17ca2dfc5be8b7121ae37942748ac11cc62b147634c77a14a31a283fcd1d0b261e2c52f8cb318a22b345658a9f153a29dc5388b6d20fe347468f8acb159a333c3c58c9f18e2297c6598b0313f22a8c54e8d311bde34e463489c3038a34dc6088c071d6e34d42cf8be318ee158c5628c4ca0ff33f483f8def038a301476f84b71952412c17e8e031b920bb4646507f8f16297c581907f1a3a347c5658acd199e327c6388a5f15462a748398b4b13f2347417e904b0f023cbc6748c76a0e735b44e18c110ac62b14626507fa14a31a27d1d0812186384468e8a7114ee192c1e28c5f18c6164c8788cb318a22c0c5518a9d22922db4685909d13ae3e8c8618e111a3a192c1e28c5f210229c453b8c630b2643c484e89d7196631444fc8aa3153e2a748a48d0b20fe170c60d86bd06d2304c64a8c11181626fc3ec90730dba2f9c233877b15d21b744eb864b078a2f2c84989ff1af63f2463a87a7160232dc58f8d331c6629441b090f295d332845748bc1196e38cc84a8b232282316a839ce111a3a170c60d8c950fb2304c4df8c39086e0da460586bd1822275c6598c5115462a7c32583c518be41cc5f384670ef627a44eb89d1139e27e45518a9d1c22347432583c518be35fc82590d11aba2c8c6f68e7518b62f0444a8ca093d326144f48ae9196e1e9c84a8d7b18b60c9c66d87b3209541ce2e18c1b0d7a275c4fc90731f9228ac68e8d1f15962b346678c9f18e2170c60d8c950fb21af460189d713a2273c4fc8aa1153a192c1e28679130a37b46ae8b6313b2412c73b8bc11bbe2eb46264e779cea2c7c73b8cad1826)) (q (ReplayFast.packedGroup 6 0x40f4706500b801a402a838c78b18fe29747088fe316ca35747ca900aa19729747bb8c471966384489290cb18d13ad62888b1d13be3a2c71a4eff9ef63ae436250cb8f1629748268c311a6e053c7d98d5d16ca021c7f14d27944216fc69382d301f53a9e7768d6d217700446028c13186a065485d4eed979628843c08b2f1dda4062841d1070f0240626e2cb1d13be371280dcb1d0f16384468e83c518be2d4480d8e0918b630c41988c851bf644146d48bb31dfa420c3d08ea6990b3a2c209508397a6265477e88711f09374658e89df0c9637445e58d1d078a0f3c65b8a210d9e420c6fd910517663bf43d08e9c9d4f3a9c3834da797a6135c6d388131df937467e4851112262c642e68da8a037244c80d4fd3969a3ca26d2cfb51de542266c890891b4930367098c4d154a332282cc3390a72321a839ca210b7e03ea844cc9d1f0e312484d8af3218629743c58def214a370c85e4ce994ba4292653cef318e2327c6538a2118f621843678afb19d203ea7e3cb61147a1dac7e34dc396c21adc4e180111ea22c3c82b8c3d1a6e053c7d98b15010e3a8a685cb8d1a1532463c58d6c9bff29748924da5a1d2369464e8d911bfe3e1c52e8c9120c23e1a648d125217937fe61f88411f9630846234baf8f1637c2842c183170e3c6a830ca5d209a30f469b8e7b029d36966c88c9d1f0e369452e912520c242f26d2cc3f19da3a2c0a44ced9a9e30a467051079cf612d2830d06114ba2c74704904d187941866708c21188d41363c5904d209d36466c890611c22347432583c518be318c2c990f1213a43cc58f90c313c2441c12e85111cea3b944c28971095642546c28ced13f62884267510793d6384468e8af313ce192c1e28c5f18c6164c6598c5115462a8454f8a9d16da338458f90c313c227d462d91071b4a1bfc67e904b171e05fc3d99085130a42446bd8cb7175e048c4c68dff19223722883c64b078a317c62d89eb1c2234745798aa315422a7c54e8c630b2632cc6238b1f21862784883864b078a317c62d8e111a3a2db44f58af30b2627846e1864b078a27ac7088d1d15e62a8454e89e102fe361436b89851d523ecc69b90891861370e67e8b4b21fa30c43328331183e36146f38bcb1b85441e63485c31726306c67c836910d6302c8838985212236146f38cb717962ebc4f45061a1ba3642842cfb3220e3574842848a93d3048c6ff51079f6639d46ae8bc1110e315260fcb1f13c227ac4c28c1f0bc634ba879cd1d0c960f1462f8c630b2643c484e8cb318a22c7c86189e113ea27ac7c6861121e6430c4f38d1d0c960f1462f8c630b2643c484e8cb318a227d47c6861113d62bcc6708a3f18d2170c5518aa1153e2a745b68c47163e27344f091070b86192c1e28c5f18c6164c6598c511f1a430c5c69051156e33e461984670ef60da44358b47181627a44c2805b1f6639d47718d5d178241846d449e9a12234ec65b510799fa2d348838d851bce2f2c4648dc317663f82879cfc9204f14448138ee500b534ee0918d32947b1ecc6b25051971a3da4609911aa1cb2e248724a3f963e2c9c4f08a130c222d4451f8b51139a1b5c8288ea91a6d28fe6f3871f0f323ca4756cead147739d40a74d919b2228ec7088f811f0628fa51dcd911c22347432583c518be318c2c98af314e22c046598c5118ea384468e864b078a317c631859321e2427486189df14763ac436b4a3b82fe27fa85bd0b71ab928fe68e8d1f1c2631345528cc89ddb3bb417c4f67971219945954cbf94421c0a5f5c9df1d6238da805c9df16463ac471b4c779d621b5a88fd0c9223d345669b911e95fb0ce429c8cc4a11319945c78e111aba2d8c62f8c5b110e37340b9832518063b646ea8b731866435a6c8ca451b22422464e8c49213a2c2c8618d7f187e426c5798ded217a2e4c2e18f1b192a1f646728fc915fa14444ef86d7130a3aac73a8b331fe2345257ed00319c2308462350bb804e389a67ccc9519f23c640138ed69a172f9c763c00b137e325467c8f19004e3b1a60fc6790dae3aac6ab8cc4a08b29845b0890b208a307a672cce5200633846108c4699cb26147d98cd516293ece4ef800d164639d26f6cceb19c230846234b2ba18e22e45f25091823242426bfcf87171e2d845cc8d7f1f0e2d8484d8af313be2cac73e8fc91bda45046708c21188d2cae7c38b6121363eb46d08c3c9aff42f45b485c31eca3c6c35e8c13192a3d4c4df8e251abe2b447154ded971e35244e889cf0dae26147548ded1a6e2c5461e8665209e26fc5878dcf1afe080c85f4e7d9f0e2e3c5b0909b13be27444e78bc51b4230f45a288d51a6e224c7548e7d13e61b5c3c489fd13fe36c45e5811916563ecc71b8bc1001a2c5458b8cd519ca36ea7d6c9d1139e34dc4498ea913e61b5c8964d2796ae277c5938a210f02349c25a8f2c9a8f1af47d68d4699eb1ecc67a500388ba44b27f8c8591c1f11747924ceb9696216422e8f2519d644b26c8cc9d201d422664e908915d242746c88c7f218536466c88c47193a30826c8cc49193a426c58e90c313be2c2c67090ad1f7e14c4680805b187e3b8c8888c3d1cde3d9485e4dc58a222c626a3cc131c5d377e6eb8ddf0b523202742cc9d18413ab66c28de706b21c7c7258d251e5139be5c2825506622bcc4ef8b1d1f7e261473a800d162a2d942888fc91782) (ReplayFast.packedGroup 6 0x34dc6ae8c3120ae05cc8858f511ef603cc20490be9bd70a5c5da8657176625a46d88af51dfa2cb439b8deb118a32f2712cc570e0d3fbe667864b078a317c52b8af31606311c6319089218631fc5b68c9d206a36426eacb8f19aa05cc1928c03180e3b7c6ea8d8b1abd38565a588591e4943b66f88011161e31f48764fc59b162e946ed50358b26257c0a98f991a6e2d8c6188da1206a33f286dc59302a629c452e8b6115e637bc7bb80111966311c5878c6920ae34dc6184e8d9602314c63a4b398c960f1462f8c630b26333c878909d16da327486189df1b22111c36e8c7f1672430c63f864b078a317c6318593199e43c484e908916da32746c88e8d1726170c60d8c950fb233547cc4e8d98fe38444ef81530dba192c1e28c5f1d1a277c0a986dd0c960f145388b6115e63ddc6598c4718d234dc8488c3121b632da746ca5715e62c0c6238cb318d234dc8488f99186232dc5b190da9673316c12e851122823dec7198af3163e29c45808cb318a231d286dcb890cca0cc45955089999e2db432583c518be347c6c890f32112192c1e28c5f199e2db464e90c31b2229c46318593196631447c6901118b62c0c6238acb15422a7487989df12be31fc86d8c6916723a347e24b398c960f1462f8c630b2632cc5818d912186277c6678b6d193a43cc5388a9d1542311c6288f8d2022316c63f90db18d22c74565895f1672333c32583c518be318c2c98cb31606364486189df16da32748798a71153a2a846238c511f1a404462d8c7f21b631a42e1878b156e2e3435e83691806385259cccfd169a353c7af8d5718ea30c45f68b01210a2ce47fc8c1317d200447f78d72a1132bcc4f78f7714ae3db432583c518be3274861901118b6297463185931966054c5858c7f189233f483890891f2e3e6481986c101e642fa844d08918d131266238cb3224a41346348d3718613a365b48a4515262adc5c68f650d7a0da461c8c13192a3d4c6018e8d086e001c4a38011137e2ebc69a80db1b1621546248e5b16ce38943e48ba5173a33cc16b8dbe9fdf036c5d74c499cee15b45d38cf118aa376c47f848119e5401651090049cef300c2e1878b1d3a42cc7338bad004e23fc7848c55151e1e0c6b64dd58ada2e9c6ea4e159d36335c58e8221078a38cc7cc8bc118aa38545e985a90ada2d1c68c8c3118662ecc8598e76a1b71e2c58e8593196631444af815304420f145a88d3720f638cc7cc8c31176e2f0470a8fc50f1630cc827904d00161acc5438c0318aa2f4c86d8bb31bc13f1667e890f1a9e3f1270acdfb1b5244145d98bd31dfa31543d08c031c2943ce5b68c9d1c22192c1e28c5f18c6164c87886dd213a43cc6248b6d193a384432583c518be318c68f90c313be1b745858a7115e627bc7bb8f6d20223fbc62d8d5d212232dc2c9895f0dba40a40918b1d1c662f045b28c4719662e6452282210b4635fc6348b690b862adc5c686bd06d230e464a8e8d218e10dc5d98f6518623d4c6788b471c4a16a46f08dfb175a36ec057898d1a9540a667e859d20524172624cb01196631447c68fbf18e935fe58e8e331782054c36e8b511a6e41ec8198f2b18621c7c4578bdb209e35ec85f800b17960ef48a44ccf9a3a38448618c9d21ba3e1c66790e91afe2974624878b214a37bc6e190bc9da721647694d7f9a3a384486e8ae9213a32747c38ccf21d2426c8618d910dba2c2c6bf8c3f1b4e3f248a08ce11842311a6d3c95f02a61b745b08da713be3e8469b9091176e30f47b38cc69b4f42f47dc8665187a432422e8c2919c137fe12e8d8499db431c1b48c1a9b0304646c04d7f9a3a38446248a451afd333e68e8e1115d232746c88ccf213a257c67690dd193a3e1c6ff9061217933b66768c3ea1131e2c6f78011038a304c2e1911d1869333e68e8e11193a1b747df8ce11842311a6c8cd9121ba27ac7088d1d15e62b2c6678f611c2134564ef851120953b866928ee31dc227345a88d1497ef170c5c68bf69b2336448448e111a3a192c1e28c5f18c6369c68f8e13218630345138a2914ae3be45778c8716c229747bb8c470b2632cc70889df078a31fc3c590a51bde3f8c6348011010e2c3c6ae8f9520ae2c8c8258c30981b42247088d1d15e62b2c68e8d1f199e327c6388c0ca07b1ecc81e4aa39cb62b2c5518a9f1aee362c6998a5101623ee46b28f0117022d8c32a90cb97423c22825ca3b1a6d3d8664f8c711a3a347c7098c4d154a33226d3d0891c22347432583c518be318c2c98b6d218636446d390891c22347432583c518be347c7098d912186289c5148f6114ae3db477c8aef190e412c32583c518be318c7088d1d16da430c2c990cb19fa059c841504b9b4a0ab48384da795e629c454e8a9f160232cc6288c751f1a2c746d3864b078a317c8618e111a3a2bcc5818c630b2632cc54f8a9d2096192c1e28c5f2186318c2c980f70c96384468e8af3160632cc6238aa1153e1e2c6e880f72035374663485c31eca3da4618836918262d1c0088dd1175d412e8258d9f163a2d4475a8c8518b6340c06d8bd31c19367e6348b8d1b3e304c60c4da799fa2d344208d4f05f21efc6e28ee318b6369c8618d1d1a3e384c5798acb1a9e0be4777884110b23be457790591a4d369e8258da7207b036c6e4903d175d367e58e89df00222ebc06d8fc90a223ac471b4e0d975e))))) (q (q (q (ReplayFast.packedGroup 6 0x38bc6368be31e4e0be477590eb1b22360a6e2cdc50b1a173417c911e97ef05e45fb4e3f963e277c2888e8b1c69329e06d83cf194e331a720cb1f13be08e44a28e411c7e3aac57e8f2ea0ab2d2c58f89df121e441c77090551e4a391405685e320f633144494dd982f231fc58f847716da426c4ef8a6b1bb2426c4fb8b1f1a3a277c51d8a211796284c6a489df164e036c1e78cc716720234725900503ca41ec85f906d112528ee6448511147641f26eccbaf0d6e270c0e28e9518063984603904f17ce2bc461e8b7916f634548258fc91782003458a8a6915aa3c541de8fb119023762814cc711de52ce658f8ee1011642fa6e3cccf193a29ac8568c21188d2c5e6148f029d5b2c74719509f999e427c64e8b6d2136430c4ef8ead14262c7c6108a3f098e451c61f83eb183e42446ff8cc71f923edc6768bf29d5b333c64e8a6b215a30846234ced8b8633b27dbc9df1bce1e6438f8b2716963ab47db4c1f963e277c4c28c1f1f6639d459f8b4b162a14445f98b63162e170c6e38f1aa28f131c6108b1f16da430c5c78cd91ac605e45f989bf161e35446e7814f1a6e30f486b8b711b41373e4ef8fb31cea2c542888b63162e373a51fcc9d1842311c7818b1f1426430c4ef8b2714d642246948a3f17e6451c61f8b4d183e379c464879920ba0be425a8a0f163203f4697502793be409a844cf03215a18446944d9197b63c226ffc9df1bfd39de72f8a510f42320473b5045a21605cc8228b7b19a9333e32583c518be318c2c98ccf148a2db464e8e111b22037c4af9089167240a45b48b9314ae2a7454f8acb1606311c550878b0b86306485286bd06d230e46098c9519062a1c5478a8d1cb6313c66b8e8f1d323a6c25b80110fb22ebc55190d101b6087c6ae8f951742316c65b8de518623d4c6e98b930f16170c60c86bd19064294547836919ae3a6c64a87d91bca304c0088baf179626fc5da8bf71abe1dec2db866f193235945c0896914a23bf479f8187045a360c5ed8f092079374e67e8f1f073e2d0c2d28f2717ba2f8c5528abf1ba63a741768f5495472ce48148ccf0c960f1462f8c630b2642245c98b6d1542306464a87d906d23a6c66b86bd1cb642945478c830b861e2c52b8cb318a22c0c6238a711b22257c5518cfd1bb635cc65490c91862415c6f28b63174135ce861864b078a317c6678b6d193a36448448b392052318c2c98a5715422a8c67e8ddb18b614444ef8b93183232543ec8c1300220da474d8cd7214a2a3c64186bd0b862c0c6238acb1c22111c4af8d731ffa2ebc5e58e5b0f162f3c8468ba117d22fb46f28c3116861fc457d4ffd9aba2d8c82b8db7186204f41cf8b431ffa41fc7934f55867a3d526f2c66520ae359470b8b8116e237947e08ac11e12399a6edc64b078a2e4c60c8c950fb22db464e8cd51f312a8e5c98c19182600445d78c950fb226fc61c894706e60da460590a5151e1af43c58acb17ee357c3bd8aa31726306460989bf1abe3d9464a87d91872251c003843706d23a6c35e8e5b19aa362c42a86451aca36dc4b48a51170236fc6ed8b9d154a32e281ecea119e52a8663f90c294af2e4c32583c518be2bcc52b8a5d1a61436e4ce88cd1ccd40a68448ccf0c960f1462f8c630b262ce45b68c9d1c22347c86189df1b22037c4af8153161640a48448ccf0c960f1462f8c630b262ce45b68c9d1c22347c6c886571616168c3c590db14ae2bcc54e8a9f15422b2c581903d188e32cc6288c691fde315c7f78ccf0c960f1462f8a5715e62c0c6238b3918c6164c8448a9d153e40f45658b6d193a38448618d911616003476f8b23001a2bcc5818c47153a2a7c81e8acb0f1631fc5b68d1f0b2627f45008d39164600345798bc513be0a5c32b864b168a23546d88af5165a43b45e98977197a3bf4251842f11b21cdc5f68c92a1db054c68d8bdb21da2f7c5798acb15421d4c223864b078a2f2c1e7908d196e3d845f48bed11b241dc77e8bc312d237047128d649a7330c43328d3914020a5c4af8b4b05623c9c6d28ef320421e2c45c90b31ded40866b2864520423ff4217818d1fe934e65c48d3919f93b7e7468a1313f63b7c14b8b23078a317c63185931966314452b878b178a347c5a58ca91b4a3bcc8108deb0f1619946b288b921663bda6f5cc3111aa0e7c6f58d65117242cc77b4edf99fa2e3c861800d052e2c8c5798a9d153e40f45658aa1178a2db464e8e110c960f1462f8c630b26195c0a98d3917762d1446a8d1b17b63b7c59389df15e62b2c08f82c51c922fb45118be91ec13b7e6f58edf17a625dc65e8efd165a2aa403b8db09dbf1e2c6b283251172301c76d8edd1dbe31ac8598d5f1f0a33cc65c8fc498af35745b1888718ae2d8c6ea4c5799fa32a46d28c5702e6300c62a88ff1a95315e82b8cd51aca30c45cb8bb312d223541cf8ffd15ea1cdc77e502998b614448148a5715e62a7454f8b03188e32cc6348fe5164a2ccc58f8b231a6e3ca47468d5d18622edc33290570fb205cc19288b918ae34246018c071dbe12dc81a8acb15422a7470a8d5f175e43e46c583ed027a315270accfd1c2a21641588f27217e2f8c17e9064a06b1e2c81a8da1175e3a7467e8bcb17863e5c1588d9517c642fc5e98dd2a05314447088d1f0b26277c22381530c960f1462f8a7114ba2d845798f771966311c6348fe51646) (q (ReplayFast.packedGroup 6 0x29dc5798cb318a227ac5b68d1f13ee2c2c7b790c30c960f1462f909f13be2c7468b864b078a317c861909f199e318c2c98e111a3a43c453b8af319663ddc68a909d163a31fc5148bed16da2c2c59d8c690b86447432583c518be318c667909f1c2234745b6859321e2345484e8a7715e63ddc65990c316162cec6348bf719fa2d3458e8c7f13be059c75c864b078a317c6318ccf213e384468e8b6d0b2643c468a909d14ee2bcc7bb8cb321862c2c59d8c6917ee33f40b38b4d16ae170c58e8c7f0806289c68f89df164e27444e689f7178200347ca8ea70442257c8828da91bf6429c4f18091113e1b947888f5b1c993a9e0b38f831d4e313275cceb91dca2c6436287bf0b9a3dec80c81991b51447681480db175e00440e28c13223a30d268bcc5b0a223ae47284f6fa15e3dbc2638c7f0806164c6598f77142a28647088d1d1a3e384c62f908719fa345c634900b21fe35744ea88871a5a1f6445c8d0921662ebc5e58f7b088e3e0466450ff898e31fc2018f77188e384468e8d1f16962fac7ca88871a5a42843ec88b9150e34247668ed521662ebc06d83cf217e2f747988c3106520cc42d24f6f98b614447b78b231aba32b47bd8bcb08122ebc85f801104062c3c6964f6f8a22277c75c86c51a5543560bc8cc1171e435268bc4c70806170c5c98d17192e0da47b787831d393a9e0138bad1d4e30d454790fea053289c7088d1d1a3e277c2d190291b4a3e045f48e331f322eac5e08d4b004e2b0c87f8c3496770f1458e8c7f1c22347468f89f7190a2cec5f5910717823e547e990bf01b60ef45d786b71386004474a8c0318fa36ec3d08c8118aa20f47e74b3b990a2d441e285931eee2c742018c4713d6384468e8d1f13ee33f40bc8b3b190a2d4458e8c7f0806384453a8ee1015e37845d98aef179615245d78cb70d6e048c7498c0b218e212c5cf8e0095df384468e8d1f13be2bbc2238a21165d2bbe7098f811f0631345528cc89dc32d4458e8c7f1452289c50d8a151a3a347c70989df13ee3b848198da912e23e0c08380911df2357475e8aef197e2e445d38c871782303c62686b315861a4c7844b3ba17e036c5d786b7038a3ec46038efd209e441461886691dd234da7e9cb51163a27340b38f31220a37ec79289e3015a3f4c44f4ee99dd204c2655ce8b0cf13456667909f161634528a1cba91e1144fe46084cd1b09421e6b189bf161e2e3c26389df210e33745f28d5d17a62c94006913e9a2b192c1e28c5f18c6164c53b8e111a3a2bcc6598c5113d63ddc5b689f721863454861864b078a317c631859314ee384468e8af319663ddc8a18c7f18be32ac63f8cb318a227ac50a8a191c22277c4fb8b3b02f231fc2018f77188e28a45138e111a3a347c70989f714ea41a463f8e111a3a347c4ef89f71afe3e62834cf831df22bbc6438dc71de61354790800b1da2356c5cf90ab196e048c0979068967742bc66e9087167532ae62d825d0a223dec7458316a287450c6344d1599fa345463f89eb13ee317c6ac90af18ba131c708900b1aba2d2c5ab8c7f0806347468f89df18be40344ea8eb3217e28f43ec88b9216632ac0a98a091f463cac5088bad11fe4092655ce131f02332268acc691a2a277c4e68b1d0b3a3a040bf8d849a2b42bc73bc403098e170c60d83691d3a2f0c63f8a1b142e38444ef8c5f1aea32dc0918c5b04ba14447bd89711dca2c947dc4d7582321e9c8488d751d0e19e2740cb4d00b63b8c8828e811bf5317662d825d0a223dec656ce8b062d40965ed8f0c9d6723042668f7b1b0a3acc362500da01635744438b571a3a347c4ef8beb178240348488fb7196e13340918d65217e1f644c69024a01b3a2c33c4d5996ae2c742ce8fb71f4f3b8402d4eff98b609742888efe96772f4c6ae8f95164644fe89f8b3aa157277c8488e8b0cf1371e58e89df115e2304770805b1b0937164e68d291f962d346e2505fa0be3c927e9cea91fa5427e84f90c318fe333c64e8dc71842311c7818b1f16da34744ef8b0b2156111c7d38bf7187e3d7c64490111a52131c7dc8b63162a1cfc6ac4fa7a156427c6678c9d1b8e30846238f03163e426c6a490c313be27dc5858bf31fca3f247d38c9d16da430c8068cad1a513e9e61f8b4b20aa390469484c7194e42fa7afc5c31772257c23b909b1a923d7c6948fbd192e3e9c61e87b305ae2d0c8538c5c9ebf170c4af8477169a243c71e90171ebe2f5458a8c3d0756421435e836918263a740088e76994f036c51e8b13175d42ae84f90c318fe333c64e8dc71842311c781847716da347484d8d4914d629dc5858ca3215611dc64e909b1a922db44fb90c3194e2c7c84d81791bb234a42638b8f1ac6339c66e800b137e0d746848b0f1aa23a5c5d78be510b62dc486b8c3d1a2a32aa653cc3f1696415469484c71c8238fc7e48ca7175e1adc00890b3161e28f477b8ef2a1572fcc2e18bf7187e42ac58f8d1d2136277c4e689f7169a243c7208c2b0b8611dc84d8d49194e2ebc35b8011180a304c25b8c19186a42145bc8b7b032a30f462e8f5f096a416c6978b1517aa29a41de846b1b922a0474e4c2b9b8a3222855cd29098e42ac7dc8fbd192e3e9c6158a8f17022d8c61e8bd317861af41b48c3918262c545a1839f1cb600440068e41175e2f2c6538c8917423bac2db86231e963f3a775ce611ad2) (ReplayFast.packedGroup 6 0x12ec6fa4feda1e2333c32583c518be2b345798c630b263a346598f7716da33f47f690f1199e192c1e28c5f159a2bcc631859316da33f474687dd1966314464e8e112186277c50a8a19198243c4667864b078a317c5668af313d6318c2c99127142e42745b68cfd1d1a1f7423b8f77188e27bc68f90c3190a31fc7098b51163a2ecc1d58dfb1bc230c40578d371dd219a2709ce13179637c435b81c51d3e301c56d8af09c27277c50d8a151c26111c510823c9c27384c7c08f83189a2a946644cc19efe131c5c78cc1137e2c3c6968be5210e2f4c5b190b718b53fb65fb8c68942f3a346678acd21e22bcc32583c518be318c2c98cb318a22db464e8e112186277c7bb8a1b13de285c68f89d316163fb4201805d1cee192c1e290c31616333c8788d1f16da2b345798c5f18c632742c98cb318a23a3470889df1eee286c50a8a19142e3be46348d751c22277c50d89ef142e317c6e38eb5215642fc62d8cb7213e26346204d759efe339c8438639127a316c77e8cb7045a35d273bccfd1cee27bc62f8d591efe31742638e112016357402e840313be317c806888713aa359475988b920c642fa73bcc691cee3dfc58e90270b3a3a0462d8d851bce424484f8bcb119232dc7f0893d101e37f45d98d5b1c393fb663f90c29df33a346678acd21e22bcc32583c518be318c2c98cb318a22db464e8e112186277c68f8e131df21f746858b8d18b633dc12e800b0d6626fc64a8b0f1e322f6c86d8fed1efe131c5f28d6516c62f4c85b4fed8a22277c58e8fed1cea3af419183f31b2d429e5a190a69d1b43c432583c518be333c5668af318c6164c4f789eb1d1a43cc5b68c9d1c222c2c8618fd31eda2d8452e859319663ddc6238d1f078a1e2c7d98def18d200440e28b0f180e415c85a8c8d186233f45a28f31201640ec85f50fd969a2c7464290fd1bf644144f18e7b0dc93f4e32583c518be430c66790f116da2b345798c9d163a277c7e98ccf159a43c45798d1f16da192c1e28c5f18c6164c6598f770f16430c64e8a5d161637bc6558f770b26297470889ef20e231247458892a0e333f4838900b220e357407990be995731a42e190ba9fa7316c2888ee512e234aa883cc85220e3f4a879cccf159a43c4579864b078a317c631859321862c2c68f8b6d193a27ac89389ef1d1a42748798f6d195631fc7088c5f18ba402c6ae89df1436285c63b909f110e424489f8cb7217e21e44c6880f04b203cc7ab8dc899572d845668af30b262db432583c519fa2e3c6598f7709ba2f9c00589bf192a2c3c6558c7f13be3ddc6238c5f1de62e3c7088cd51b4235747ca8c311646412a779cc5b04ba14446568f7a9957337c63450f38c960f1462f8ccf159a43c45798b1d176a27ac6318593224e42744f78b6d2186277c4e990f31f0632ac6678acd21e22bcc7bb864b078a317c63185931966430c68f8b6d193a3bcc634864b078a317c6678acd21e22bcc58e8b6d193a430c4ef8c7f09ba342c77f4cab99fa1674740817f1b093bce70889df143627bc50b8c5f1b8e3ad47798cab18b6424484f8cb7131a31046ac8cfc98830fd443c880f04b213747908c411bf943c668e8e11199e2ba48788a3f213a327484d90c3161634946148d1d1c22131c64e87dd171e32344df8b0f1aa22f945fb8b2516e242f46e790d7029e34dc61e4c29987e28dc85e8c291c7e2d2c2638d491c82329c85f4e3f9c7e3222692cd1d1c22333c57490f1147e427423b8c9d2136352486189df13ee29ac5648b0b162e2c746928c3f169a30846238f03215a3f2c6e28fc920aa42f472085c31ebe42ec82f4c2994d630a4856505f89ce417c5f48da5141f036c6f8505f96ae277c5938a230bc6417c721811f141d349668e8e1115d228fc84e8c9d218643c45858d251bb2451a692ce1114d642b484c8c46a28f2fdc85e4a3f9a3a384464e909b2186277c8788a3f098e451c61f8b571a4a2c7c1f58c21183e36047db8dff198e42f46768fc89a4b347470890f114d642b484c8c46a28f43c468e8e11147e32748a38d24947f347470890f114d628fc8569099188d42f66108bf29a4b29ac8569099188d2c5e58b8d28a1e334747088c9d15d243c484e8d25217a327486e8f8719d243a48308e7b09693ece52e90a4a0c3327486e8f87224a30fc6a78c2919c134966678d1d1c222ba4878909d0f16437464e8f8714ba430c6928d1d1c222ba4878909d21ba32747c39061187e441c6a78ce11842311a692d0e916c23a146f78011038a2c3c6039057191a30f461f839f168a3e1c84d8d491a6e054c0a78d251f661efc58a80f318f5354e8278b851aa531ee79390a718f53b1e58790569d0b29747f1512594ba449263dcc7b1b49409e58e859d204d43c68618d1d21e232247088c9d1d0a3a2c33c4e85a28233846108c46a1e334747088ccf193a430c8788e8521d23b1c68e8e1121ba32747c390f11d0a43a45b0909b218637b461f8e7d1b423eb461e4ec7a17a2e4c7638cf9187e1f646724e85993a3a1485e8e6f199e430c4ef8d01187e13746854e6f99c230846234e85963a333c86e8c9d1f0e426c86189df159a2c2c7428c4719c214c46808e09187e39bc61e50f198fe430a763cb931d8e32325c0cb8117c9427e5e181231aea32da667d0c318fe333c32583c518be318c2c9909f1c2234748788d15213a))) (q (q (ReplayFast.packedGroup 6 0x314462d8c751602284c30891391b52244c3be90fb1cea38dc58c898506fa390c6f38f350f3228e475750fb968e184489c90fb1dce016a87dc9d7163a43ea821d043209d433e84e8ccf1f7e1b748678af8a1d343a47548c5f19c2311c7028c5f18c6164c670909d13ae2c745938ccf20a2317c631859319c229845388a93196631a45b48b8d156e304c4df8be719ee13a46a35051a0a22d1c6da8a1321ba18446598e1118d234746458b8d086e31f461c8e8c9917322c3088a13168e275c58e8b27178a441436e82211c7a379c6c28da9017e1e6440e8e4914723bc2882d0cf15f1322e7198e751c6e139c86789850e42168c8498de70f4e1e6465b8eaf143e31146458601004e44126dacc630b262c0463a8cb318a13bc679a8f379e6e3bc41be5105a20a36a477e8bd30aae36d2746d11b07163da2828cce1188e32cc8288c6899133c2428b50e9a13a333c7df86dd219e2be2828cc31186609848284ea998be3aa462f90e918be32247468e111606311c7d789f31c0943a669490e91c22318c58b859319fa3fac735909d1cda34a47818c4718be318c2c98ccf13ce2ffc57f876f199a054c8679112999b29845388cc31a6e30cc6188b85209e0cc400586b3137e32ec603910b1aa212dc6ae8ccd16a63d145918ed11d9a3b2c4eb86dd1c66424c5e08a6114de2bcc3b58d4d0d862a645448ac504b21694622850918853d1627390cf0b463bd444a876b1e8a2dc469e8cb5094e33ec7da4cb5996a39a41fa8ae117f1333682786b322163574591800b18e60cc44eb8f2b199a2f6c771909314a235bc5e08e33219e2be2754cea918be344c5fa8c9b17ea317c6678ae91e06318c7088c5b188e164c7f58fa71cd9326e7028c471e053aa669490e918b6318c2c98feb1cd642747548ccd18593aa663a8cb318a13e9e58e8b5113ce30945308fa702a63aa486788cb0b46340c5e9877d1226357477a8b6512163d0c64d8f7d18893e9e5308b1d16a234dc7d38c331862340c5c2877d122635748808af29a27273c84e89d1221a344c5a88b1d13ae44b4670907b1e56311c38f8ccd1af638ec6108ee5193a076c62d4d13999a3efa889caf9199d2ffe09489d7199a379a702cc2118c633f24f9cbf516a2317c6678b1d18c6164c4f981531d52139c8678e6d1196279c6818cb31c0a31445ff8f9c93e7317c631859317ea2d4469b8f2b1e522edc7368bdb199e2d4458e8fa718be318c2c989e71a0632cc6198c3117a631448278f9d00161acc639910b1aba041c4f98ee297ff29845378bd30b46330c6388c9f17fe35745b282a31216442c7a28f411e861acc7658ed11936444c6eb8ac716f633dc5674bff94c22f4c08382b91dea33ec44a876b0cde2ffa4f9ca511b7f36fc4508db89dc7413c4df8d5114c21acc5c28d5516e23d443b58af29cdb31d46598c509f4f08848678af89f5f273c84e910d1d1a317c6448b03188e27447088ccf18c6164c8968faf213a44345a88d371e563ca45db871f1f4e2f6c58e89d7178a3efc2988c31130a016c8278e6d1cea3b8c0058bc11b5231cc79b8bd3020e2bcc44a8d109f4f3e9c4578bdb163a275c4e789d1196630cc6188e3913e631445c2904f1a262c642098c75001626fc603909317822c046398d5115e629843b58d111e8a2f4c5b88de1176635527d7ccfd184144b64498ea90dae3efc4f94fa7963a275c7d38de696072d445e28ccf16063c0c6708bf513ce4274856853114de29b453089d7225a2c747d786d700b639b473a8ea91dc62f047958dfb1b5244145ed8bb317a63cdc5e7810715e6225468882f10f6e39746088e5f18d62f343b5889519421b0c5628a9915da3bf41d98f849d1b333c64e8c3f1d1a2f145a889eb201e338484e89d7225a2c747d786d700b638247368e751d523b8c61e8bc11e5636a48278bdb17a6002c79b8c73020e344444a8af29913347470890e9193a322468e8e11193a30fc7468bc516a2403c670909d0a6204a44e689d7225a2c747d786790dae016c7048e751d063a1c7548ee3187a2f047958f291a0637ec882904f17b609a45e98a071e66002c88a91489913322488b89eb1842311a88bd1171842311a88bd00f19c242744eb9117225927ae8078ce10a624272746cc21188d2bce5848ef521e32a946214ccf948e333a4f0c9e1163e3f925becb7d17c92b3652f82fd1be543d652f90f499ff297467f4fd196863f42515c9df163e0fac5158e32999f192c1e28c5f199e2b348788af318c6164c6598c511d1a27ac8938a17213a3ddc4e98c69146e3dfc58e8b6d193a430c4ef8e35199e2b348788af31eee192c1e28c5f18c6164c65989d318d227ac8938c512016170c7f68e8d142e427451b8f7f08ee2db464e90c313be286c50a8b0b217637c45e59029088e288411e502981b62c744ef84e72052059c7764e3598b614447458e34a01731fc86149d3a186333c4e98acd21e22bcc32583c518be318c2c98cb318a23a344f59127142e42747f6847716da32747088d1f15922c2c8058d5d1e2a11dc4f78b1d21fa3ad40b38c5b217e125c06d83bd17d601745e08df10d6e004474f8c7d21cd3c567bf84c71e2a316c2888cad18fe3dec02e8bcb081237c485f90630d6d3c565b184c708ee29ac4438d2d0fb205cc19288b91a12300c7308df52166329c5558f1511fe2eb46eb4df594be) (ReplayFast.packedGroup 6 0x30f464e8e111aba0f1463282ed1985323e00890fb161e304c5f28f1716c62fcc6478c31220b318c2c9500190c22f6c7f94a2795922fc27f9cca310463fca64fca27193d401e8038c9e996332c464f4f739ee6327a7bacf75193d2c1e5838c9ea027022c80950e9970a43a25adc5e316b64002757cca30dba291c7818ce117ea3abc6944e8d97e23f72645cca31f16357487883c493db31946a24c2793da309a6dac90b1e81351e66f8fb3192a3d62500ca011e5d41465cb813d1b5928065008f269d5f3efc84e4dd78ada36b2600cdad1802375a51ccb611b6d2aee55d8ab91d3929365b08a5d1a6a002c4df8d09161e29346f74f359946257c6a74e439886308a58ccca302a63ca281bcc471946054c65990369c6f328c4af8b4d121e38f451a8f2e94ab2c74064808b13ba38f25c5cb8b023636ba52cca5914aa398a54dc4dd1e413d665218a451c31368e5b28b6315fd280e5d4845918d92c3656181e91e962c3422c8a029ca3173c7288c6e9a3732cc6518153188e31a468d8c30a193328c4af90c8a18329145218a631aca42b42638a4f18d229e435e8f1a9c1f2d0c0f18e0ea0df29843b5906e9ceb291c7818a6b19c23ddc4eb86dd18460f1473a8ef51f7e400c4ff8d29218230fc64e8a6d217943065b08c5f13ae316c12e8efb2182368a536cb8f16c229b45cc8b690b86306c6d086bd06d232547ac800b1cca34d46468ad11535368e3b58a6118be318c7a881731b4638446ae820314c62e4c5c78cfd217939d65238a6b19c2275c36e8d0c9b4730fc64e90cd21792af655e8dae9f6b01e47da4a03907a2e826a4c2d71a9136266c48a031b453d261568f48a1f71adc0088cd7161e3ada89cc78b14ba37ba580cb911fa92bce5b08f8697572eac41e8c6ca177292485d50cf9492433a7c3ca491f0d333e5798ccea2372bcc6674e0594923812754ca491d51436e52490da95d329245744d0b9492342a67cca4919f1437652490dca133292484c4b099612333a77acef5199d318e5248c629c4f29247134cf3949233ca733ca491ccd3b5e5248ed6955729245554c45988a333a64eca49193930fe5248c3e958f2b1c63649db82f23c8266ecce710b63372734cc21188e30ea7f1cb6501e63f8a77bcf531cc93a165fa909d0f162fd46948e85213941be5b0906f18353eee5c48fba94b7297c8524acd94be100c17e8acd0d6e270c0e28d311d26302c6088b7510fa2a4454c84e90d1204bc74f8a511bf9450e563860122853eee1988329098e297c7dd8fd694cf297c8504eb78652415c5b890d696533adc5944fbb9ed61adc5b88fba96532d2c7954aa7848a412251ec4c71479410e5628ba520853ed65628bad16193fd61588ff6a1ab131c86a4ff9963e08e47fc50f197de43c27eecfdd199d2fbe6678bef1fb9328e6678ca31fea2c546224f899f12333a7ffd09d148e3ffa728cc4317de308a629cc531ffd3806356817d173e3802657cb6b0d6e07147518b9b175232ba518cb3514623c9a75bceb71ca13fd66518aa518dd3f7658a8fdd18dd28a6686909c944f289c5148ff49bbf21ac14f8dde9987330c7da8aeb1eea2a9a576cccf154a31145768bef16292f6669b8c30940b275c5024ec388ee3b0a6a9c2551aa5414e5ec90529e2f2e4c78b4f4796523d1a7a9ca671ea52e7e52d8b9e9533296c54c4c6f998631bc77b4b1598de168a77ecefd1629425e5b090969fc729747f14cff85fa33fa742cb611d093f1e5308fc695372a6c73450d79712435a850c4772141433654d90cc9fd302ec7f44b21882e3caa5ddc59d1775422e590908aa123276c8484d8193b63602756c9d71d593e465238f9097071bfc71e4fff9ffe2fd27cfcb6107ce3e7a878cc2321e22bb2541cc230b462fc46374ddd9bba42b46598c689bbb279c6598c6919c1330e6618ccf9492333a772c9bf18c236b271dcb4f031a2bea7ebca5f1fad29c60bc8a5f0c4a43da68fcb4f1e4d3f6e0bf8532954f2a6c5534c659536192c6328fdb1de92bb654d8aec9c332a6c70c4acf95362b3a715ca9b1c5538be54d8e2e9c5b2a6c7164ea395363a8a6a0ca9b1cd1386e54d8e1a94f32a6c53c4c239536308a525ca4b1a81327e64f8d1e9fcb277c7f2507996a641e254dca4915352eee4eb8b4d2055410e3008f08a08302ec8204b6f972a2e945b74c7593ae0cb46c25031943e40c2874c2551e4532266448dac94cb1e4c2e78d0495f32c747194a9b95362be466750cb9cb6432a6a4c78b1b722ff46b64d1da022316a677c5cb07821dc26a1c167203131c62e18c34a00b21848024aa7984631bc2d14c2797ee33824f6c9e713da3c0c8568bf5224a309a7c3d0dd193a3e1a68fcd1f154e333c6388cc2949726ac3c68c511496350c6774d1f9a3e34747088d492137299484d4d6795c2359a867d0cf21d23aa462f8ce1188e381462f909d18ea33844e789d120862eec4fa8a6114da29c45498c5f18c6164c62389d7163a38ec6108cb31dca32746348e1118b62da45c683611aba2d94485910b1bba3d0c3598a8319ee34d45c18ad11c59410e4e789d119c2311c4fa8a6118be318c2c989d7163a38ec6108c311dca32747088c5b06c235745b2890b208531d663a8c5f18c6164c6708c47196630c46198c69170a098488d8c131ed131d65a38c630b26338462389d7163a2c9c6108cb3193a)) (q (ReplayFast.packedGroup 6 0x3e8485e4d4f9792291c61f8c9d187a2ba46108c471a9e2f245238c9d1842311c61f8f251e4e30f484d89e721ba27747e58fbd217a41ec6518b571466282283dc7f120f5353e61d90ad1a9e2c5c763d13916c23b1c008507b943a394a598cca3023e2c9c5ab8e6913ba392408a8a331dce395257bcbc9193a30fc57490a7187a37cc8548af71cd137ce5238b4d16962c5c85e8fbd1a8d42a65e490a8987f3bf461f8c9d1be62fdc85e8b31193a37cc5748bf7217a41ec4df8d5100163b547668c0702f22c443c5833107562e146f18e2115c2355454385a517ba36ca6aaca4719460cc46f983ab170a05e464e8ae917ee42f483d89bf1aa235545b889f71ed62c5c6108c4718762bcc77e8c9d1cf62e1469b8c3c9cf7291c77e8ca30f1626fc6a8835d193a27744fa8a131cf6291c0058d09175e337486e4e7b962e2d447c381791a6e3cac5048b19187a2edc13480ad07563f7473d8de31d3e334c5ef8ae117ae2fb43578d7895e740cc045911a966334dc61e4bdd957e235c5ee4df3948e2ba43c58c9d1f0e29746f9800b1a1237ba6f9cefd224a42f48278d3718792c4677e8a4715d21e2c64e8b111f0e29748928df3217a0714603904f1a6e30f2588cbf7217a41ec0058d09175d41ee77e904f1a6e30f2574cc9d15d241ec85e4ae9948e391c77e8ca315d2427458889d71b0a379c38f87991e523ce44dc8b30a0f7291c5888c9d20f62bcc61e90c9187e33645368f869cd3291c42c8e689e5b2f247928f2d169e2bb477a83390a723dca579ca4720f6337c64a87d91f7a2bcc82b4b11948e2ba464e907b162230fc5498b8f1eca3bf4523907b15d232745888c3f1a6e30f48278255137e2c3c6a890d716e2415a7b2d0bd16d2337c66c86bd192a304c7b28f8700163d4c5b08c8d1a6a39945688e2ea1c33bf47958b531fba333c1768aea9623291c84e83eb08ba30ec6108c46a0f732746108c471d5e291c7238bc9193a2c5c574909d1842311c833907b217a170c4eb8de71192417461f8179162128168008ca313b22c744eb8b2716aa28146d482b91e6e4382588cb8d1622002c64a8f68a0f73bf47238a4715d2327484e8b1713ae41ec6108c4720ce1c7c6f34ccd9c8e277437f86851b092ffe77a8aed95d62c52529caa719a232f45ae8f729b073bc42888d82986b30d45298d6e9c872bb47214b839946275c4a28b1f170539b6723817f13fd36d65308b651b6934766518d1d1df527ce4f08ca29f5f2e943498d7096072b946694b0d95622acc5579049161a01cc6fc4f1d954e09f46684ae5944e2fb27e6ca131f99314e5238c52a01f291c651900f162e3ab484e4ea594be1e2c17e8d6ca1cb0dac6514ac19046328a56fc8f519452a9e14b8ca29e2f1d4c6514c8f888e328a778c0df19452f264af8ca29dfb054c65150018442328a723c6dd194533ce25d8cf29757291c7818bf5160a427253dccbb1abd33ce52f8c909c472e347118a4719e62e3435e8c9500163f5453d8d4099e73e4c4ce88cd19e5388e1b48f93119a0d746378ffb1a6929ee64a800b0b4e34d27eac6151fa9444658e80f72221438650986dd1b0a379c71e87991c921a148705067948e14c43088c3aa1a72c8c4eb90d29f8f29845b08cf51f8e1dac83390ee94fb2e3c53e4d538662354a53eca631aca131c7c84fdb94423f6a847c8230dba0cb48474f4394c23d0a7a4cc311c0a0fac8644e2b948e2c9c65186dd215a3c0c50989dd17ea42748448e490f32379a70cca4715863b5a4edcc630b2640da518ca451486002c51889db16f6386454d8e2b15863d2267cca47171a33e4518c00b1a6931b619a85c71d392e6e5cd8ba516d62a945ca8b6f133a3c6435e8369192a304c7308c6d14623a6c35d8dad1b5e170c039877f219632e4253810f1ad229f453d8e231cca0cd41868e9c94630c4c5634fab93be3eac5188bab1592391c1768d3f1fb9391e63f8ca3088e34b43ec8d09175e2f2c51083f097572fc47ee4e8d944221841f84d3f9946257c6698aeb1c762fb27d5cbe314623eac87883c49f57131c6538511001a3eac69f8d2d214205cc5478bab1d1928c677a8b1519a62fc456487f117d9288e4fd8b2713be328c5ab895f1446392408f8a3103b23962520ca4713be328c5208e4710b230ec58f85e31c79391e5238a4121923c0c4ef8ca312be3cb482e8f25146a34a459f8b33169638f48568c3b01762d8453591391a8e00445f98b0f17ca415c5d989691862391c2c9808318c6319c62f4a41948e3c0c651895f1482291c80090c913be328c7bb895f13ce3fe458f901719c238f477e8a471e062f545e48f77167e2d3c5a58b4d1de234a277ecd57143a394a520d0ad18763cd47fb8d2914822d8452e8bd51e82342489c4a418f02291c651895f187621647928b3f215a3c0c79a8d2916c229045d98be50fb2342489c4a419946257c42c8f25169e2cfc05d8ff713be111c5208e471ee6020c510886118fe44e41f88011001a2c3c53182ed027a01446328efc9de3131c23b8ef1098e323a778cbaf1bde2a1c5478ef10fb205cc1928c951d9a3b5476c8f1717e62a9c1e28c5f18c6164c61883310652378c6d985a515be2b045ee4aa798ca330c5538a829de3131c23b8d2d17ca2dc45b18ef1098e0cc41948eb721ca09c47528d511d9a26a470f85a510b62b943cd8f1c9de3) (ReplayFast.packedGroup 6 0x31641518d5c99233bec4ef90f1078a32445e583cf01b632dc66789951e2e3ac43938f32992332445fe90b8960b297484b90dd0efa244c8788ccf078a0bf45828d4e9b1b3cd467e8d8d21792c165828d091b6936365a88f2aa20712ec8818cf29b1f363c5648d8c993b2d4c5a78c9c9b5f1f9c28b8dad1b5e1dfc65c4c19a1b642025fbca4514862e345fb91251832320c70d4c9f8c2a169c64f5089963a2d541f98d0297573c0c5fa909d14be2eaa807cb23085e2a9a7ecc9d7164e05fc5108fd8962f275c4578d849fcf1dbc7f34ecf93ea279c62f8c6313ae170c5d88e0519fa311c67084031d9e2c5c8078e2b21122f045088de7212628143d38cb7024630d41b48c391d3a10dc5d98dbb17a6346261acf1b186a2e545768c449d9f100c5c98cdf098e0da464a8ccd21661f646658f88955f425c70283eb18e93f3684e8f351ec52d5e5ab8cfd1f9934fe69f8023144d34760ec87f1160540667828e6b1e6a40644878f62a1bb347486e4ab3992a1f645c98a6295632ac45598aaf16d62a945498b911a6a002c35989bf06ba301c65d8ecf1d763afc63088911b5e36b43bf8b0d17222abc5598d35137e31846d68daf0efe2a4c5588a4516d61acc52c8aa5027a432c53d8b6b16c23e7c77b811b1a8129ee53c8ce715c22e5c69a817921aa29ec4df8b7100ca354486b8cb9000e36ba586cb0d1a822e2c5708ef70b12432c5b38df914d61dac5308cf11c06398c3f18a9718d94006800911097932f247074ac1a1a6328a7edcac11fb53bf677e9078a11f423c6514c8f991e3a3256fcadf1b1138466458e1094ab29546514a0197922802723ce471a45347e5e48d1e9abb38446ae81070fda27b26aecd5d078a319c4ca8c64a027404c6514f2b9dfa3caa677cac119dd37765238ddc9fa32f247e84bd99dfa2f626a2cd451c2128a67238a28a06340c46514c3b948e30ea71dcbc91c753fd65e48ff49ff33fe46514af995f2328a839cac120e5410677e907893c3278465150bb948e42ea613ca47184d350e5e48d42a19f291c8674feb948e3faa78bcf1720812c8677e8b20945728ac6514c759c8e31d25ddcbbb19452c5e5238b16a1b7291c86d4de99c22391c6f4500595824012853cbc9214d422e8458ca29a6f3bf469b50759dfa41d258dd0011635422652390889a17291c6854c5998b243727f2cfe519453fc65e48ff0a007391c8014fbf9c8e3efa8a0ce47228142567239094a123391c84850939c22391c8495033a066328a7c6ca471f193ab67568ca293f327e465149d993b2328a7b1ca471ec536067238d80a05740ac6514b759dfa34da82ecbc920b942e685c8ca29cd33bf483a507d9dfa41f2504ca09194540468088ca2a0d72b048354fe99e2e3fa2817d02f19453f667ec8ca2a03f391c80f4ff797923fda7f3ce471fcd40fe81f8ca2a02f405c6515019979240627d0cefd1f413b4e77e8d369c6738cc6514f8b9f16328a71ece3d1945353e6ae8e109f2f3e5c6514afb97922bea6abcbc91aad3bee77d90dc99c3291c6704e27948e389a733ca471ccd2cc65238ed69e9b291c5554cb7996e384284bcc5b21b93c0e5238f029e0b291c7824cd1948e3e727bcca471ef13ea68008fa89a0740046814e599cb2328a724ce4919453e567ca90dc9f3343747cc8ca29a1b391c68649ff9c8e27fa687cac11a1d34ae6478d2a954f2a9c6684f399dfa3ce2797cbc91e5d379e7238de698433bf47954de1a0023782793cbc91e4d365e647823ca1cb323c3814dab95be36aa68cd0011a3136a68008da89b3b43946ce4ef19de2365a717cac101f5426e56085329b0f2b7c6c34d859c8e3612852cc8f07e13e1e560884294ff2b043b84a879582117a524ca4714921f7a616ce4718593c9656083c10fe21dc25adcca317c234fc513802316b5292e58e8b1f1495385e2638e16986b009c61a8f1905e22dec7844cbd954e2cd45998cbc9be71a4c8214c9d99fa42f261fca2b1945384670890dc95d32e4c0b986bd17ca293c7b450dd9792291c86e8bbd15d230fc64e8df31e4a3c9c5f18a87217a29fc5238c9d150e42f486e8ae906522e1c7c38a5d1a6129fe61e8a7f14ba429253fcf8713ee017453f90a5151e297c84d8c951872304c3ec8e2f0f1600446f889f71842325c7dc8b81212e188c7a64c219f963084623509b99be3f2c6108c46950f2f2452390dd177a2ba461f8c9d1be63c945438efd1a6d2a1e61e83291f0e3b1c58b8f351f96308462350dd95d230fc64e8df321ba2a1c84d90a5217a235458c50a5948e43248528b171e6a3f2c6108c469f37328c5ab8f9aa137327461e8ae9187e37cc86e8a8721362cc46a78a470f163b4c734890f162e43ec6f74b31979237cc7978b311e493b565c38c189be72d0c6f98c3ca1bb327461f90dd1daa43745748c9d16ea131c6a3907b21792dd65ba8ae9193a43743c58af71466337c7d28369157e437a519d07b21792bde57b8a331dea2ba46538b75193a43743c58f29217a337c6a38c971f4a0da418f8c4f1d223a7c54b80370b493b5652390c9162e3cd47e58c21188d3ca677e88d51e512dd677e8c9d176e170c79490bc97032dec5c04b7d96ea2df2519d0dd187e2f247e881d90fe22c0e5818b14a0f73bf469b50dd993a30fc84d8d4f148e2f2477e8c3d015a21647698c21188e2cc47978fcb1f7a)))) (q (q (ReplayFast.packedGroup 6 0x270c00881c51a123a4c72d8c11161e2df479e8aa513222a5474e80b11532328460a80331bd23f3a79ece9b1cce3cf45628a0315063f3c71d84e9092e38c26f4c05d1d3d2ca620b8b289cd329ac8568b1f13ba3c0c5fa90bd1cd238cc7698361187a43c47ee8fbb078a2bac84e8de91a9e0bb481c8b630a5a372c6258d209413356c7638c631e0634a45048f0317ea356c6948b19213a43ec87a8f0317ea356c6948b19213a3b1c53590ad13ba2be44e190fb112a2f147818d291ab63b1c53590ad163e27746318b5713ee3ddc6108bf31c0a3f2c7688b4d20ba36a46118bbd1d863162504d097221a33f483e90bca21b3c0c6948a6b215a27dc58d8fcb073e417258ccec714d642b45dd910d1631308652f8bc1002231f44e18c110d6e3a4c5a88c2114122f6c5088d6f10fa048c54c4d5ba1f63b1c53590ad163e3c0c5fa8d5b1fca425c4fc8ec714d642b458f8c63145633f485e8fe5212e43ec6ad89dd0f6628f43ec817318e6397c6018fc31f1638cc85c8d4f178232741e28dbd1ca2330a4fccd2913f242747c5847714be37d467186b713863a546018fc31a9e43c41e24a2b9d8e29ac85690fb1ab63c0c5fa8a2b213a390c4f090969c87297c23b8a6b215a27dc7bb8df519c61adc4e180111d2a300c5878fc3147a3f2c80b8d4f1c860f12515cec714d628ac8564d5b912a27cc84b50fb9d8e29ac8568efb21f6278484b50fb9df63b1c53590ad1e062fd487d8d2913b242746ad80db1e062fd47638a6b215a3bec87d8d2913b2427420189f71eee2ebc35b80111d26302c63e8b9f13d238445f98e051f963b445208c232121356e53590ad1e0634a48098ccea1230f1465b4e11963e27745a88e11077a42e2768cf031a5229ac8568b1f13ba27dc5a68fcb1c6e355c58150fb9d8e131c20190fb147a22e48598ed101b6263462190909da33b1c87d8a3d0fb23b445cf84c7080622e48598d5b1a122ebc4f48c4321233c0c5fa909d1df63ddc61183c5212232da4f4c12f13d143ee77d8ec714d6318c5ab8f0317ea43ec77d8ec714d642b45c18ccea1f7427487d84c7080629ac8568ff918ca3bd41e2911b14d642b47fc83cf196e2904511900513f63eaa88dcbaf0d6e42cc62150fb99fa42f487d8f7714d642b44ee911b1cda308c1e283cf196e42847bb8a6b215a277488d8e6d18460f141e78cb7128a2a3c7f98bb7200a323c6228b970c8a2f6c5f18bc1174a3222850d0a10c8a3fca87dcbaf21f63b4c61e4e6d964e39b45d78bcb144241ac7248b0305a6343a736c4c708061adc8598c429d8f33847638e6d1e062fd4763909d13ae3e445ba8b6119c2318c7a18f4716ea3e4459588951f8d2cae5ba8f0317ea3b1c84e89d71f223384631859321e20f145958cfd08ba3fc45e48ceb1c8e21647fb8b3f193a2fcc7968be3145230c432287d9064a199419890d91dba32dc53289271f112cae7818bf5213a275c5b090bd1da627fc61e8b890cca0cc459580a3196d3d0e84b8ac12006343467e90bd1da630f466790f117121dac7a183c5161e353c1018a629cdb3bec7818bf5213a275c7364f4798c633847638bdb1e8e32747c88b751e062fd484e89d7200634344ff8cfd179642f48708fdd199e414c81c8aea945333847818bf51d8e42744eb8f9116ea33d4531864515da28a477a4ec18cca19146e64f479e062fd484e8ff119fa308485e4ec79f222dd45b08bb5173229147818bb114ba44e47428ec70d6e270c00881c51a122f547a38b0f1d822a9c5ba8f91227200446308b0f1386398435b8e8f189e29146848ec71e8e2ed45d88f031d0a1e2c5b08b9918fe365c5cb8be51472293c09e82ed178e2b245d18ad51e3e32bc7328f01150a169455a8abc9b2f31fc5ba8f91176a2ec47818e850f16318c6cb4aa79df60f9c3b5890b154e2e046fb8ea3145e38ec6058e93189e1e2c7bb84bb139a0f146a78b231aca294452789691a8a364c5288b6b0c022ab4881853d1ded364e6c98a53182214f445b8e65150a2a2c2d2887d15ce31b2529d1031782294c27588c517fd2e065da8f9117623c0c74283e722721adc5cc8b6114ba1e2c76389c3189e00445878ea3154e071471d890b17023e4489c86b7176a2ec47818e8507ce242c3b58bd51d4628bc87883c51a9e0d845918a5308d214dc5ff4b81a12e12ec5c08c7d14a2293c8778d6f0c02364c7808ef71d922a1457185a4970342cc5c08d711ccd31b66fe8a989acb42cc6b28e67123231b45414aa79f2244e45da8bb11e063a141f3890b00222c3c5ea8b9714722f4c322909721e20f146a7836116462a9c5f88fdc9c771a2475181a71cce2a0e5b58ac51521365e4ef8bd51eee365c5418c8f1fe60f140798f949b2f3ddc54183c514422f544e78d9715da40c471d8b029b2f365c63c8ee70955365e51089df1b2e43942df8f951fc63bd271dce3b19de33f405990bc95072f546118cc320622a0c58182ad0b960f048398c649fe721847f990050676401c5ff4df79bee2a945ed8110939b330c8188a82976f21847f94b199c0a2fca582c7811b1b347477a4b7599c23c0c6948b7517e63cd47024b759f22318c7578a5d1e0634a458e8ce116a2340c79a8cfd16ea30f46c68bdb160a2f145a88b19176e2c746818bd3139a09a4648878b178a2f4c7bb84bb19e630746a489c30022310c63e8c231a22) (q (ReplayFast.packedGroup 6 0x244c6814f4194ba3b1c6f789c3038a34246038f4114ba37bc6028a5d1bde071460389c30f163b1c5498a4d15362f2c5ea86b71816071487883c518be3b1c56a8acf145e2b6c56c86152062189c65b8dfd09c6048c84b4c0597aa301468481c513ea30ec7818a711a521e2c87883c518be3b1c5268b7717c62b545678a2f15b2185481880f715be361c48981070556425c6a78cb7024636d41e78e009e833d045bc8b7f1a6a33dc6a08ad318112b5e8028cb696ef071460389c314ba3b1c5498a9b9a6a3c8454d8b7709d2350456b8a90a0633bd457690311605293660382ad159e0fd454d4a718f163b1c5d88f03176a2e3c5388a4d14ba44e474290f713862b5456e8d4094e343c41e28c5f1d8e3e448568a711ac6435477d800b16c628846848d4f1f2a429480b4b178d0a2c5a852cbaf1796277c8528def13f629748564a8f972a2dbc5478d309d8f3b1c62f90f10789340e58e8da91a06022c61d4def8f1637ba835ca210b7e41aa6dbcb61172e19146db4ec79e062fd47638cfd1eee3bec8089097156634a47df909d0f162e0c5d78def01b6297477a901321592e0e2e190ba95673c0c5fa8ab31dea2e0c84e8fb313ce42b2808cbb91e062fd48088d2913e62f147d9909c93e727cc8564f779d8e3ddc67e8c23078a3c0c6658ef514b634a458e89d91e063b1c67e8ccb14b634a479a8ecf14d63aba4ecd0971226276452a8a5f12262c744fa8c3b1a062cfc6984a55a15a27740458a551c6638f48458da917822f546a78b3f16aa31145d690b1158a1af464a8b6f05d2363c5638cb094b73bd47818bf514b642746668c3b13ae34325e2cbc51cea328a665cec70b863ddc67e8c23078a3c0c5fa8ccb212e306c7c88fb91d8e170c6659097183642b458f89dd1f2233f45b490111c662f044ec8acd158a31127dccd2914b6131c84e8fb915822d8c6a74c1b94d641bc67f8eae99973b1c2e18f35199629ac8378eae99973b1c7818f911d9e34a43d98c969d9f42b47818bf51d8e3cd484e8f7719fa308c1e28bbb1d9d33f67638f0319fa332c60d8ccb19fa3b1c5b48b1d1d4a2ed46658ec71e062fd479a8ed11d5e427453590ad21e20f147674ea5a12e40442e189d914be3a943c58cff1a621adc00881c51f2242b459f8b95182627745768c711c660fcc5e08de1159a2ecc5628abb1e99306e6948b9318361ecc67a8c971f21306e7818bf514b642745c990971582337c64a87d921a2353c87883c493b33c0c5fa909d20ce31d2665ccfd1d8e3c0c5fa85c319963bec7818bf513b22f2c76385c31e062ebc0088c13183634a485d90dc93b305fc84e4ccb999642744ec8f0317ea332c84e878b0b863bec66f8d471566320c64b8e17212e2f4c1768bc31b0624dc57649d99a52437406d90bb175d332e77d8f031f7e34a4559909713e6450461d4ab399be32543ec8b930f662acc2638cca9567337c5598f909f7f3efc4ec8c3a99fb3b1c7818bf5199e33f477d901f170642744f38cfd1e062fd46678efb170642743c58ec7203e170c8568a5d217637ba4f3c78b0b863c0c4f3901319c234a42638c9719be3e94609878300222eba5c1c9df170623047f3501f9df6277c7818bf5212e43742048d29203e144420489df1f6642b44a28a212149407e84e8ccd1fcf3f9c61d4cfd999e3b1c7818bf519fa29ac856901f14b6333484e501f94d642b47638f0317ea34a480f8f35199a427280fca6b215a022c58f8f0317ea425c4898ccd1b52427459f8a5f1a6133f676385c3199e318c7818ce11f22298467e8ce11e062fd46a3909d0ede407a67ecd291da23abc07b8cfd0f163cd484b89132002346461e8bb31daa0da46098e9d00222f0c6b690f10d020f147f48cb69e6b170c85d8cf2a03f275c80f4ed19e0634a47688f3519c13b1e63185931d8e29ac85689dd163e43ec5048b1317a6356c6328b1317a628247638a6b215a2c7c7818b511d8e356c50490fb18c63eec7698ccf187a33f47d08b4b14cd2d466948b511b52022c6674c6597e638147198c6514d642b458f8f0304723ea4864910d1a5131966328ef5078a318c2c98ed11f7630c47e88b151a7e04f43228d4f06c2425a886cfbb186134fe69f8aec94cf02b48544d5b9e062fd484e8a091d8e29ac8568ccd199d2c4e5048ec714d642b47818bf5162643ec7638d5b212e28246318a6b215a27dc7818c7f14ce34a48868cfd217a333c0459032962742746668cce9ab7282487d8ec714d642b44ee8c6316ae3c0c6ad84bb162634a487a8ec721f6356c50484bb08ee29ac8568b1f13ba3c0c7198bc11bea00445878c7d1a5a34446dd8d291572404c7c450f5a1ea30847818d2913ee3f2c7688b4d1e5e1e0477a4c2199fa42f46108af8962711dc6968b131be9356e7818bf5213a28247638a6b215a33346674a09a1f63b1c2018a09098e356c44a87b3147a0c9445c8ed91db642cc7a48b8906520cc474f8de31f62125c79d8c371e993d267818bf51d8e282487d8d5b0f66299c84e8a3d0fb231cc44a8a6b215a2c7c4ee8c630b263d245f98d37217230f45a58cfc9ab73b1c50484c71ab6100c87d8a6b215a318c2c98f0317ea425c7348cfd16522fcc5d58c631d8e29ac856909721f628247348cfd16522fcc7818bf51f762abc84e4bab98623d247e8909d17c6297c17e8a6717560bb418f82030d6e) (ReplayFast.packedGroup 6 0x291c59189dd1c65410e2e18b9510aa3c6c35e8c392086389c7bac5c3172a3c6c61c843710aa1af4821836908060b5c8598dbf0756129c61890a716113abe71c85931d5e32cc7ba8c9f204631a484d8f8ca047450c8118c9518321aca62fcc5f1e09441662f910519a12abe62f8aaf142529c65388c5f13b5291e62f8a471946318c2c98cb318a229ac8568f9d188e427484c90d318b5437662f90dca06f40dc5384daf9b5e433a702cc5f1c0a284a754cdaf148e3aa2849cdaf21253d764e88f5c9a9f36bc6a74efb98be3bea71ccc5f18c531a66348a70996f36bc65b509798be425a618cc3114253e666d78f98939f273c4e88e38986730cc5095081962a3bd2757ceaf2102426e84d8e1b180e317c5098c630b263fec5ec5051974e414284dd09b1ff62b1c62f817917223c8c4df8c610d66002c63f8bdb1a0a354420b90969a0b36b46828ba3174a35042a58b309aa336bc2b68f98a137317c5098c630b263fec84d8d5117222b1a6a8cc5f02f2318c2c98f2300161acc4df8d511a36317c5388efb17722b1c6f98b3113223c6268dc417212d426e70d8c0717b343a45ec4ffb958e3fec7ee4f19a06e0eac3c98de2a1033abc5ed908114e2317c7578bdb18c6164c0bc8cb318d22e3478c8c9500162f9a840cc5f18c6164c7ac8ddd192a42025c2c79300ce378a757ceaf170a3e345f1909b20593e365388c5f170a2ee45228a4318c6164c7c68d1b158e43a400586b3137e0d7453c8d511492425c5108715205d292662f8a7102f2318c2c98d1b06620eac6f18793023629247e786931c3241225c2cb8519763c325c2cf8d170a386c6038d3499773fec7ee4b8598be29c40bc8efb1772318c2c98d1b066243a45c283ab0d6626fc65d8d51218a378c5b98ac721e2317c6d7879302360b2c5248e2d1a8a2b146f98f4b1406425c3058ccf066e353c27183611de13e3659f8f2a958f2bac7ee4eaf98be29c463185931d5e29c462f8c630b262b1c5fb8cb318d12b1e63f8c5f14e22efc6318593196631446348f0d158e3e32757ceaf17ee32cc6344eaf98be3bec63185931d5e39845f18cb31fb63c346288ac71ffd40b67ee902d199d450e00590229d5f317c5388c630b2632cc6344e619cc2386c60390229e1b2bac7ee4ac782f22e345638be69cc3170c5c681791e46002c64a8f1a95873d645618ddc9f1b3d647c68ac3992a337a7c6cc5f1b5e318c2c98c53219e3e32563c00b0d66325460c4c5f98be36be87883c496031acc5c890e9160236ba50fcd1d15f63c9c581818b143d2ea65d48ac69d4314244368ea097372b0c5cd509b944216fc84d4afb8fe22bea50fc1d9143e29fa824c5a7172205e479189bf18c21acc8248e6114d62e8c6d68f0d00e63abc25391431ad13abe2d38ab09c37290c5228e1a9e0b44147824d57969a243c6ab5105a20a3142509cc4714e144168828cb2a01f00348074a7194e2284c5358eaf1d8e43c41e28c5f1e062fd4538909d142627d461d8c2d212e36844ff8a2f144a2d645f18a351abe26fc5878a7d1b6e1ecc8184b59943e275c5938b591c92317c5748b6114c241147a88d4f17aa2d7c72c4ae99df60b4c5744a2f93fe368487883c518be3c0c5fa8a71213a284c51789ff21e20f1462f8f0317ea29c484e8a1313ea30ec61690971d8e2f8c6af89bf161e29f46db87b31dea2bb42e58b02945f28bc87883c518be3c0c5fa8a71213a284c4fa8c3b185a425c7638b8f19ea1ecc77d8a7d200a3f6c3ec8cb717b631cc4c681231b7128be77a8b03145e33547cf8d4099ab3bec1e08a2115d305fc71749ff942627d461d8f0317ea29c484e89d70d0a27fa6d0cec721e20f1462f8f0317ea29c484e8a1313ea30ec616909716c236845c781730d6612945748a7d19aa36dc69a8c8d17a625dc3d98d4f17c6362c6a28a2d1e8243c41e28c5f18c6164c77e8b5d17e62d246184f419e821a143b784551b552d265a487371b39284e8568a131e062fd4538909d21e20f1462f8fd9215a3e447818bf514e242744eb90f1078a317c7638d29215a2c7c7c88f0317ea29c484e89d721e20f1462f8ec7176a419c7568b171c5631d471e8de7140a284450f909717aa1e9c65b8f211e8219bc6674f2182f23c843598cb12092350449e8ccf148e0aec2538d6b17f2152c2bd88911f5e3b5a6b5ca47057622542538bf91ad622440d38faf155532c65768cb11dea280c6224d299a52339c6668d63212e425465b812f199d3f667ec8efa9ac73e447638d63137e2c3c1ae8f0317ea29c484e90ad199a131c2018a3d2166310c77a4f4195da32c426a8ef494e343c41e28c5f1e0629c46948f41215a37d477d9013199e43c41e28c5f1bea3bec5d88ec71e823e440bc878b01b62ebc35b81c51d26302c6038b9f15e227a45f18ad69beb2ec47a090ad13ba3b1c7c881791e0629c4694878b21e20f146fa86b7138600440e28d091d2a31f46038af1181e2de45bd8b91168e300c4ee8b1d1f860a8c6ef8bd515aa38f46a0808b184d2d1e6a7907d199e022c845507d89aa0fd46a04c27945e40c25d8cf411f223c0c5388d291d8e2ec461390f1078a317c6318593212e437483e8a5f17e637bc82681c51862301c5a38d031d8e05e41e28c5f18c6164c607904f172230c46f0838d07e635145768ec31de9378658e8de1137a35147618cce9a07))) (q (q (ReplayFast.packedGroup 6 0x41046374df39be6311265dce67197641045634cbb97de32ec5d285cf172234d45358efb1cce002c35989bf1a1231846798d050c8a3aa25d2ce390b26399c6218ba5212e41d47698ac7186629145c88efb212e31145628a611642105c5998f3917ce09a400586b31d96442c6a783611c66283453f8a8717c62f2c44b8ab10d861dac77a4ba598863bec7338c451be641046374df38c022b145c88df3174a1a4c3598b011e0e3f542d38ea29ccf38144fa8e67173231fc8928e390b2632ca892cc51224a31fc55b86bd1cba2e7c1b485c31c4640fc0ca907d1d2e3fcc65b503f956e388c6218c6f207e28c4622503f9dea40fc8358e52a24b425c86e9125228229b47bc5125948a449471c85931fd642745368e6a9733399c7118b99158d29b65368a449d2f29ac74b8c0b04b214248638ea11a761a346b34b99948a399c5cc90971df643348928e390b263fac6598c5116d227d45358efb185a3d8c7bc8bef1b5d2da684e8b69211239aa637caeb18dd2e6677d8b99148a41f40ca82d7156e30e421b8dbf192a0d541b486bd219a170c7118d0b22161dec2338e071c521044859507d956e1af483e8cf89ccf38e42c98cb318d128c635e8c9520fa28c25b4c9f5148a31446348f63224a42725cccb99148a2adc35e8b691df629847338ac51cc613a46854a6b94d629124fac9f514892e665cc8a45948a3e5c7b48b531e5529167b480b31f2d3da67b48a451c72164c6598c6899a7008c0c68cd2948b3e5c0858a4514be3e5c5a78a011fb9297e7cb8efb0b861e2c52f810b1c72164c7e88c31170e2fea522ca45212e3e5c5df8e390b26042c8478fd1213a314c6598c3118be3ef46288c9e9fbb3e5c5f78a1d1fba2d6c4e74a459f2e042c2e18a4514863e5c5f08e390b26347c7e88bbd18622e1c84286bd06d2304c53c8cd71d36100c1d58de321663a7470f8ae10f423cea669cae519a5423e8478f969ed338147b48be31c72164c6598c692286325455b4f699ed238e42c98cb31c0a317c6288c691496425c5fb8f97184a292c84b8b1f17ee2e348168fff19b205e40458be70d6641f46674c25984a4274847c937211d40b6666902c963f2c7c7cb8da918ea33665fb909d1ffe33647354da996aa36a2525ca4514862adc35e8a7902f2342a7b4ce390b2632cc7028c692286170c64a8f689b530fcc6d44f979f2e292c7578afb96962bec0ec8e53943a2fbc7294f979d5e3e5c5254f7395f63dca757ceaf1c09292e5258b2721b6170c7578e05148a290c5f18e390b263f446188ed50d7a0da453c83ab20092c9e5258be31d5e38e42c98efb164e3e4c52f8e051fa230c45c38d309f273e4c7864b279c72164c6598c68a00b401465b89df164e3e6c51089f70e223a7409190970e2a34ac71783c110d228747458f271ca6273c59a85e3185d436e71c8593196631a27c9cbe31c723abc2c98e051f2621546598c5f21b6314435e8cdf193d3e4e5f18eaf1c7238147e88efb148a290c2c98f930d7a29e47c9836919ae30e435e8b9518620ca41d58b851cce37cc7844c9f993e406484e4a4b94963dd46278bdb1d5e368c72d8a43148a368c7c786bd14f2283c3228c96941f3dd43c58da3148629147c786bd14f2304c0088a0f1fae3bec4fb8c950d76313c71c8eaf0b2632cc7028c5116122e545ed8ba51b5a375c5e98d4f201e3f745f88a2717352c265848fdd1ff23dc46a190ae9cb73f5c86e8efb148629147c786bd14f227dc64a87d906d2335c3c58e390b2632cc7028c511cb63fe485390af1d6e30c272dcefb1826004464a86bb0d7a396c5478aa5161237c410f8d1d155d292e5758fdc955f401465b4aa5954a310a7ebcf8f182600445218a450d7a3f5c53c4f759eea3abc6278aaf14963bec5218a4517b63e4c35e8a7917de38e42c98f0b16ad3dd65758fdc9497290c5228bdb1f261af453c8c950d7630e471c8593149637cc7028f751c4d292e84b8a4b20a2353c5918361148e27747194a4b9c0a38e42c98cb318be3c246288c9f188a42745258e6b19a2277471b8d571605313e6278bef158e38e42c98f59158638e47578593176e3abc26384031c72164c6598e0518be31a42e18cdf1f4a410c64a8c39212e1f645da909d220a3e1c58f89dd19be30e464a86bb0d7a2e5c5d28ac5133a36b45b78fb517a60bb45e08d4f1e3a422c58a8bf1143e2ea45ea8cbca117422c77a4f87988a389c0588cb71a3a1e443678f86976f3c2c77d4f599c72164c7ac8eaf176e31fc71c85931966381462f8c692086425c64f909d1cd6441458d890f21912ede5ab8efa9ee707647b94c4f958e3abc6d18f8f182600441b48c4f1486291435e8a790b862c9c7eb8efb13be38147ee8bb719a5375e5ca88551bad2a3e5ca8c451dea2e946d68a8f0d962e825dbca211f362edc7928a0b196e341c5f64da39c72164c6598c68955f38e42c98cb318d13c2e2638b97196638146348cdf192a1f6435d90091e16291c7fc8c9705da333a785cd4f027a3c2a804cb970c8a2154804508b8472422a5dad097172e2ed45608aaf1a9e368c09e8dcc9eb33d646ee8c95172a170c78d4b5793be2c9c71c8eaf16ae381462f8c3f213a44145258e6b1c6e2d346ab890f1cae395486490171eba3c4c59e4c3f93be30fc57f8b4d0b3a40aa64fcbbb155e2bfa784cba5158a3ed47848d4f1782) (ReplayFast.packedGroup 4 0x31446348cdf172632543ec86bb203a29147028cdf192a1f645c98e390b2641bc7028e390b26429c2668c311b0219946768cb6a0df41bc6188fd11b6e298c3d98aeb2101407684e8f63203a2e4c5dd90811c0a216471c8593214e3fd41588c3117c63cb43329008977729147028b611c72164c5dd4aeb99a62baa837ca4519be32543ec8b6120ad361670287e5099a361261cc9f51df63fac71c8593196631446348c39148a337c64a87d90b8641bc8544c399ec642745228cdf1df61af461c910b1c0a27d44eb9003086e3bec8498cdb17a619144438d4f16462c1c50e89cea217425c560910b1a9d2c165828e04a1532914702885916c238e42c990a91686415c61850a99c0a28048548d8c97772eec5a78b4315d63b046184bbb9c0a29145008cd31b6e2baa7f5ce390b263fac6598c509fd727d47028e390b263fac5dd8e6b1ef2400c84e4bbb9c0a27d45dd8fcc9c0b38147338a6b2082425c7f28b33164129ae5228a6b174a399c65d909720ea2b1c5dc8a710f262fbc77d8a611aa619948268ea8a08341045f08c6f1722173c621869318892e465c88e390b262ee46a88f99206e2e9c77290e898df31bc820d041158d31be5f08a4518de173c5c88f8b16ca353a5f0cbe11ff52d964858b65054615b45d38c0098df31bc6218df298df)) (q (ReplayFast.packedGroup 3 0x3e847934c399c0a2bec61c4fa19c0a30e40568fa0969730e45a58e04987330e471c859313ea291471c859318723ecc6598c6893eb27d45228e050b8638e42c9878b14ba31fc77d8cff160a3f446188b8717f527d66598c6898ff31fc52289f51c72164c6598c510b8629747bc8e05148a29746988b3f172a3dcc5004f799ef2437485d8dee987327d45228e051872407484b8feb16c238e42c98cb318a231a466f8b93192a1f644ef909d1ec642a4860905705da30c45a18f731fa142a664a87d921513dce702810b1ee5277e6348cdf192a1f645c989df1582353c6c290d1199d40764fa8a451fd630e471c85931966) (ReplayFast.packedGroup 0 0x5a58e051872))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040180010000018000060450000000040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040180010000018000060450000000040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
    exact eq.mpr (j8.mpr trivial)
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j20.mp) (eq.mp a))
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
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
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
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [5,8,34,47,48,58,66,100,102,106,113,114,135,136,160,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b50,b51,b53,b56,b57,b67,b68,b80,b87,b88,b93,b117,b120,b121]) rfl
