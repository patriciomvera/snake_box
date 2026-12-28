import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 57990033)) (leaf 52229017165851)) (.fork (leaf 56548065) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4374849)) (leaf 85218258313243)) (.fork (leaf 68727597867061) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 123708011454617)) (leaf 4407719)) (.fork (leaf 1247920940039705221736103870584) (leaf 139105066262651))) (.fork (.fork (leaf 25841275035655) (leaf 5218911)) (.fork (leaf 141302345244833) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 767577834835439091427274276902)) (leaf 51320931)) (.fork (leaf 141302345474209) (leaf 56498907))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 7129)) (leaf 139104127393965)) (.fork (leaf 30238247673863) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4366867)) (leaf 111610833232003)) (.fork (leaf 127007083520135) (leaf 4334095))) (.fork (.fork (leaf 57056031) (leaf 50735906884)) (.fork (leaf 55401045) (leaf 99517816152117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (missingC h 33 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4374835)) (leaf 411427365627)) (.fork (leaf 42334217707533) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 4506097) (leaf 1228113899115955198962762645616)) (leaf 118211393167559)) (.fork (leaf 85214097530891) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 415991325449) (leaf 68727732084829)) (leaf 123709622509769)) (.fork (leaf 112713566101581) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 58384741) (leaf 38655893521)) (.fork (leaf 4243763) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 105015105904783)) (leaf 639)) (.fork (leaf 68725718556701) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4456857) (leaf 56924943)) (leaf 4506085)) (.fork (leaf 4473315) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 53762445)) (leaf 4456953)) (.fork (leaf 29138736029701) (leaf 55810695))) (.fork (.fork (leaf 17043571204103) (leaf 1010224360840251973481186525208)) (.fork (leaf 58186665) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 21 43 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 55630449)) (leaf 54876693)) (.fork (leaf 49665945) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 34637770743847)) (leaf 402299445987)) (.fork (leaf 1188499817268455153417153937504) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1109271653573455062323789299776)) (leaf 454248047345)) (.fork (leaf 688339998553290462583100424198) (leaf 13745036271623))) (.fork (.fork (leaf 140203773452463) (leaf 43488321625)) (.fork (leaf 455456154355) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 461630923525)) (leaf 49239909)) (.fork (leaf 4473239) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 395990442709) (leaf 53975463)) (leaf 54680061)) (.fork (leaf 58384761) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4211031)) (leaf 52231030431771)) (.fork (leaf 57613155) (leaf 56335047))) (.fork (.fork (leaf 96210421899303) (leaf 53002939)) (.fork (leaf 35737416605737) (leaf 48722395174))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨(monoC false 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC false 13 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4538849)) (leaf 139103322218701)) (.fork (leaf 422031860505) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 132507057823917)) (leaf 4456945)) (.fork (leaf 473577759523) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 48158433)) (leaf 931005867666333555936184696888)) (.fork (leaf 45636067449) (leaf 4260119))) (.fork (.fork (leaf 55531042021381) (leaf 55024167)) (.fork (leaf 4424161) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4571575)) (leaf 136904298930377)) (.fork (leaf 464852542219) (leaf 431025546033))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 50042823)) (leaf 57269049)) (.fork (leaf 4432411) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 426595820325)) (leaf 4571537)) (.fork (leaf 1158785629363652716749034520660) (leaf 139104933028021))) (.fork (.fork (leaf 67626206978075) (leaf 53957525620)) (.fork (leaf 53778831) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC false 25 51 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC false 31 63 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC false 28 57 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (missingC h 57 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4522453)) (leaf 1015176725534081272640691126410)) (.fork (leaf 792339658304644129070137147440) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4538837) (leaf 137997098901595)) (leaf 871577492225609516479488393296)) (.fork (leaf 141303956250817) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4407755)) (leaf 413038174977)) (.fork (leaf 140204578660475) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 4571523) (leaf 891386950410734484999266435112)) (.fork (leaf 69827243729007) (leaf 4260151))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 141304224686305)) (leaf 69823350956063)) (.fork (leaf 58203051) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 42145980485) (leaf 106115288703129)) (leaf 46440415236)) (.fork (leaf 55073325) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4260135)) (leaf 103915996995637)) (.fork (leaf 31339638497305) (leaf 26941055115281))) (.fork (.fork (leaf 35738356211743) (leaf 69825498701855)) (.fork (leaf 434515632827) (leaf 47596229))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(incC false 19 39 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4211019)) (leaf 55253571)) (.fork (leaf 53330676293661) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 119311441666201)) (leaf 1084509830362490931463398277174)) (.fork (leaf 112711552868493) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 69825364418639)) (leaf 140200686117039)) (.fork (leaf 141304358969569) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1109271653573446052925511303232)) (.fork (leaf 132507057627309) (leaf 119311441666247))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 70927023808609)) (leaf 48699171)) (.fork (leaf 34636696870935) (leaf 57826173))) (.fork (.fork (.fork (leaf 54352341) (leaf 4407779)) (leaf 767577834835439091427274276886)) (.fork (leaf 593) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 22541666164741)) (leaf 4325755)) (.fork (leaf 4473255) (leaf 29140078338053))) (.fork (.fork (leaf 53565813) (leaf 49272681)) (.fork (leaf 136905372803303) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC false 10 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC false 13 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1138976170440675999679115264076)) (leaf 48934106603603)) (.fork (leaf 4292909) (leaf 4276579))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 633)) (leaf 473980461859)) (.fork (leaf 58399683) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 137996964618331)) (leaf 67627683438675)) (.fork (leaf 1079557465668652625655670014100) (leaf 51129237069837))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 136905641074869)) (.fork (leaf 68727329169461) (leaf 461899391749))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 445120127705)) (leaf 4587989)) (.fork (leaf 4587981) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 585)) (leaf 4407803)) (.fork (leaf 47830836371463) (leaf 48715557)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4260167)) (leaf 56892171)) (.fork (leaf 4432411) (leaf 476665144109))) (.fork (.fork (leaf 53017886822) (leaf 8246941245443)) (.fork (leaf 5014110) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 20 41 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(monoC false 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 51675545682)) (leaf 57088803)) (.fork (leaf 106115691372719) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 1188490447982663666200514658400)) (leaf 136903762026697)) (.fork (leaf 101716972740661) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 141304358904033)) (leaf 136905372803301)) (.fork (leaf 58022805) (leaf 41743278143))) (.fork (.fork (leaf 40132468775) (leaf 58384727)) (.fork (leaf 4227373) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 69826975031351)) (leaf 45631544647683)) (.fork (leaf 127008828317795) (leaf 4456897))) (.fork (.fork (leaf 43756789853) (leaf 119311441764553)) (.fork (leaf 665) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 464584073995)) (leaf 123709890928845)) (.fork (leaf 95117218521101) (leaf 99513654517813))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 43085619283)) (.fork (leaf 4407731) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 846815668756377456688769843222)) (leaf 47235773)) (.fork (leaf 876496006111077417330701516834) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 54843921)) (leaf 26939175854089)) (.fork (leaf 4506031) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4563499)) (leaf 4522491)) (.fork (leaf 44) (leaf 58384765))) (.fork (.fork (leaf 139104664330421) (leaf 4506063)) (.fork (leaf 1059748007188411278803332268172) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 67627817787491)) (leaf 4260193)) (.fork (leaf 444985893593) (leaf 133))) (.fork (.fork (.fork (leaf 55450203) (leaf 70926889590881)) (leaf 14844816416771)) (.fork (leaf 4227429) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 69823216607263)) (leaf 53332689952847)) (.fork (leaf 53823291506) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 452771472107)) (.fork (leaf 615) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 107212249784323)) (leaf 134705812644067)) (.fork (leaf 767577834835412069279418597398) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 141303419248833)) (leaf 807196751205625974773244248070)) (.fork (leaf 136901614297269) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 23641312026627)) (leaf 4473241)) (.fork (leaf 131403384741935) (leaf 49649559))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4538755)) (.fork (leaf 80823433846787) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 49616787) (leaf 140204578889967)) (leaf 439079592649)) (.fork (leaf 4530727) (leaf 926053502972490749277473914934))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 4276581)) (leaf 24740957888517)) (.fork (leaf 101716973494325) (leaf 52058301)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69827109511223)) (leaf 841863303177095435342177665044)) (.fork (leaf 137997098901619) (leaf 43354087511))) (.fork (.fork (leaf 31339772813353) (leaf 4342113)) (.fork (leaf 141304358985975) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(monoC false 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC false 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 140202833862863)) (leaf 137997233119347)) (.fork (leaf 130303739125805) (leaf 56711925))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 70927023824991)) (leaf 140204444672231)) (.fork (leaf 405386830573) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 990414902064898750246649167888)) (leaf 436126442177)) (.fork (leaf 50601672770) (leaf 136904298930389))) (.fork (.fork (leaf 17044108140551) (leaf 440690401997)) (.fork (leaf 35737953558581) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 140200686117047)) (leaf 846815667870933741150711365654)) (.fork (leaf 53795217) (leaf 51140685))) (.fork (.fork (.fork (leaf 4407727) (leaf 473711993635)) (leaf 58384669)) (.fork (leaf 140204713140347) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4260223)) (leaf 131407143362735)) (.fork (leaf 53332555767837) (leaf 54319569))) (.fork (.fork (leaf 69827243728991) (leaf 48142047)) (.fork (leaf 1010224360840251973481320841240) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(monoC false 23 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC false 7 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 72019286745091)) (leaf 35736342749201)) (.fork (leaf 1010214688548219814063071363096) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4563499) (leaf 4260113)) (leaf 67626341195803)) (.fork (leaf 861672762837928402911926845516) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 12644987756547)) (leaf 58383297)) (.fork (leaf 1143928535577249675705230868558) (leaf 55417431))) (.fork (.fork (leaf 4538769) (leaf 4276563)) (.fork (leaf 4227449) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 85221748859011)) (leaf 4325661)) (.fork (leaf 64328477483107) (leaf 466194883345))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4555257)) (leaf 141304224751809)) (.fork (leaf 136905372803273) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 140203907735783)) (leaf 103915996749877)) (.fork (leaf 52212482138) (leaf 51132995575837))) (.fork (.fork (leaf 123709622493337) (leaf 1005262323854377006304043515926)) (.fork (leaf 4506061) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 53286355050)) (leaf 46732801122309)) (.fork (leaf 54663675) (leaf 4440451))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 836910939368709853920291733522)) (leaf 69823350956087)) (.fork (leaf 423508435741) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4522395)) (leaf 51944013910)) (.fork (leaf 4522451) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 52228882915343) (leaf 136904835915977)) (.fork (leaf 52883652708) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4292973)) (leaf 443509318355)) (.fork (leaf 4391295) (leaf 478410187567))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 657)) (leaf 4522465)) (.fork (leaf 50026437) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 58039191)) (leaf 4596271)) (.fork (leaf 48731943) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 4424109) (leaf 65424633258007)) (.fork (leaf 39033266823171) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC false 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 46574649350)) (leaf 40669405231)) (.fork (leaf 1064685864255900868649226977326) (leaf 42414448713))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 51129505521691)) (leaf 53582199)) (.fork (leaf 4211023) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 53025075)) (leaf 985462536780692576485103419406)) (.fork (leaf 4407767) (leaf 95119232573485))) (.fork (.fork (leaf 4571585) (leaf 48185458718)) (.fork (leaf 80814775779332) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 891386950410702958152473182248)) (leaf 40134925950983)) (.fork (leaf 140203907735727) (leaf 39192829977))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 95115071037483)) (leaf 435857973953)) (.fork (leaf 138003407855771) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 47961801) (leaf 99509896421429)) (leaf 4596271)) (.fork (leaf 47834326425623) (leaf 66528440148023))) (.fork (.fork (leaf 4424177) (leaf 4522493)) (.fork (leaf 645) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 6 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 22541666164743)) (leaf 98)) (.fork (leaf 51407077454) (leaf 4358465))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 112713163448397)) (leaf 4473301)) (.fork (leaf 96218744217647) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 58384737)) (leaf 469282267927)) (.fork (leaf 53008689) (leaf 463107498759))) (.fork (.fork (leaf 4342099) (leaf 4522419)) (.fork (leaf 1228113899115955198964373258352) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 53331750395921)) (leaf 127008023060679)) (.fork (leaf 106113677861009) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4309357) (leaf 138003542139035)) (leaf 4268551)) (.fork (leaf 49527799858) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 643)) (leaf 48588161060)) (.fork (leaf 120406926319643) (leaf 54628696190))) (.fork (.fork (leaf 135805190037703) (leaf 26941189365777)) (.fork (leaf 4407759) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 42334217674757)) (leaf 123710025179351)) (.fork (leaf 42686259806) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4489723) (leaf 931005867666333557036501762104)) (leaf 4227357)) (.fork (leaf 4210975) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1010224360840251973481320742936)) (leaf 653)) (.fork (leaf 4489725) (leaf 53188935))) (.fork (.fork (leaf 52617515) (leaf 742796666782183246296282071052)) (.fork (leaf 51138609226) (leaf 49059663))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 827006209981051255601953849414)) (leaf 4260161)) (.fork (leaf 4292907) (leaf 4424081))) (.fork (.fork (leaf 94018647187587) (leaf 123709622067353)) (.fork (leaf 4260215) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4309347)) (leaf 112707257376845)) (.fork (leaf 437334549187) (leaf 52238547))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 53746059)) (.fork (leaf 99509627953173) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(endC h 20 false (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 36 (by decide)) (by decide +kernel)),(monoC false 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC false 29 9 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 76424849481731)) (leaf 4587977)) (.fork (leaf 4374801) (leaf 61028197523471))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 125909316690019)) (leaf 56138415)) (.fork (leaf 1228113899115946189564484649072) (leaf 56744697)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 577)) (leaf 58384685)) (.fork (leaf 58384725) (leaf 4522489))) (.fork (.fork (leaf 400822870753) (leaf 54335955)) (.fork (leaf 473846227747) (leaf 52078248024))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 53221707)) (leaf 56171187)) (.fork (leaf 113811198697607) (leaf 4227345))) (.fork (.fork (.fork (leaf 51809779796) (leaf 53332287348761)) (leaf 463241732871)) (.fork (leaf 4424129) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 46173003905)) (leaf 53942691)) (.fork (leaf 66527500738601) (leaf 57252663))) (.fork (.fork (leaf 18143082831881) (leaf 117110136316053)) (.fork (leaf 24740152582149) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 22 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 11 23 5 (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (missingC h 43 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 119311307448473)) (leaf 124808194449539)) (.fork (leaf 623) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4571567)) (leaf 53152120936)) (.fork (leaf 16079734143533146123) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 125908377215173)) (leaf 4342043)) (.fork (leaf 57105189) (leaf 4456929))) (.fork (.fork (leaf 122) (leaf 99513654550581)) (.fork (leaf 123709622493385) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53332287348821)) (leaf 35737953542169)) (.fork (leaf 575) (leaf 442032743119))) (.fork (.fork (.fork (leaf 56367819) (leaf 4489665)) (leaf 55433817)) (.fork (leaf 4506001) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4440525)) (leaf 250)) (.fork (leaf 4325697) (leaf 4473271))) (.fork (.fork (leaf 42682916941) (leaf 460288582399)) (.fork (leaf 4301323) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 51 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 66524279136309)) (leaf 4210987)) (.fork (leaf 58384665) (leaf 4473289))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1158785629363652716749034913876)) (leaf 53331750412365)) (.fork (leaf 931005867408065628105368862776) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 64328745918563)) (leaf 629)) (.fork (leaf 117111747322053) (leaf 4276531))) (.fork (.fork (leaf 4538779) (leaf 85221614641283)) (.fork (leaf 635) (leaf 4489647))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 673482905652448238364382052364)) (leaf 58006419)) (.fork (leaf 647) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 57285435) (leaf 1030033818471898054197563752480)) (leaf 4301323)) (.fork (leaf 130) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4555261)) (leaf 47601309)) (.fork (leaf 22541129293829) (leaf 5014111))) (.fork (.fork (leaf 4440533) (leaf 18143888220177)) (.fork (leaf 68726792233005) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4325753)) (leaf 52822711)) (.fork (leaf 4227437) (leaf 48502539))) (.fork (.fork (.fork (leaf 4227393) (leaf 56515293)) (leaf 470758843163)) (.fork (leaf 99517816021045) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 112707257475149)) (leaf 405252596461)) (.fork (leaf 443643552467) (leaf 4440549))) (.fork (.fork (leaf 4506083) (leaf 4309291)) (.fork (leaf 54532587) (leaf 4260111))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 649)) (leaf 955748349207967563039883952259)) (.fork (leaf 99515801968661) (leaf 390084141765))) (.fork (.fork (.fork (leaf 4571543) (leaf 841863304062557166928214392852)) (leaf 1064700371882249584611865968782)) (.fork (leaf 85214231748619) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4506057)) (leaf 452368769771)) (.fork (leaf 70927023825015) (leaf 22541666230281))) (.fork (.fork (leaf 4325683) (leaf 4211015)) (.fork (leaf 29140078370853) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(monoC false 9 1 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 127007486189767)) (leaf 464718308107)) (.fork (leaf 4489697) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 408339981045)) (leaf 671)) (.fork (leaf 76425118900227) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 112706183602251)) (leaf 121510330736837)) (.fork (leaf 95115071037453) (leaf 64328208916533))) (.fork (.fork (leaf 52418793) (leaf 15976151900248694787)) (.fork (leaf 414380516099) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 128107668906181)) (leaf 123710025179297)) (.fork (leaf 4334095) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 435992208065) (leaf 871577492225609516479219892256)) (leaf 792339655980340863884071403552)) (.fork (leaf 935920755438411884356153589818) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53331750412305)) (leaf 99513654485013)) (.fork (leaf 439213826761) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 4424097) (leaf 5021748)) (.fork (leaf 35736342732817) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 30 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(incC false 20 40 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 56564451)) (leaf 53332690001951)) (.fork (leaf 469013799703) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4292893) (leaf 423642669853)) (leaf 5218380)) (.fork (leaf 53959077) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 5021876)) (leaf 1188499817268446144018875940960)) (.fork (leaf 35737416622125) (leaf 58384657))) (.fork (.fork (leaf 4292987) (leaf 57731139264581)) (.fork (leaf 56531679) (leaf 891386950410734484999266664520))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 50960439)) (leaf 4530727)) (.fork (leaf 47421063) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4587983) (leaf 4456849)) (leaf 1178595087991454503742496538716)) (.fork (leaf 4276533) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53332555702301)) (leaf 411158897403)) (.fork (leaf 58384693) (leaf 4538829))) (.fork (.fork (leaf 397735486167) (leaf 475322802985)) (.fork (leaf 668530540958600925356459376646) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 21 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC false 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC false 18 36 5 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 4489713)) (leaf 1247920940039705215139034103928)) (.fork (leaf 412769706753) (leaf 47245819920))) (.fork (.fork (.fork (leaf 53598585) (leaf 437468783299)) (leaf 4440493)) (.fork (leaf 11545476112387) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 1247920940039705221737177874552)) (leaf 396124676821)) (.fork (leaf 53332689936415) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 49993665) (leaf 123705863905425)) (.fork (leaf 397601252055) (leaf 2698708711537573147103288501221146424141955106))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 404984128237)) (leaf 69827243532351)) (.fork (leaf 136905641205941) (leaf 55990941))) (.fork (.fork (.fork (leaf 4325659) (leaf 4227381)) (leaf 4309293)) (.fork (leaf 4555201) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 119311441272983)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4456905) (leaf 122609976631495))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 141304358969537)) (.fork (leaf 54303183) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC false 19 39 6 (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(incC false 9 18 3 (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC false 14 29 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 454113813233)) (leaf 105015105675311)) (.fork (leaf 124802288099427) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 58384681) (leaf 54499815)) (leaf 51894441)) (.fork (leaf 52615425) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 68726792429613)) (leaf 55958169)) (.fork (leaf 4235779) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 138003407790235) (leaf 172)) (.fork (leaf 940910596906454227163330347068) (leaf 30239321546759))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 400688636641)) (leaf 46843117578)) (.fork (leaf 990414902064898750246514917392) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407775) (leaf 4260225)) (.fork (leaf 35738356211759) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 29139004465157)) (leaf 18144022437905)) (.fork (leaf 631) (leaf 4505987))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 66524279119913)) (.fork (leaf 68725718556749) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 10 4 (by decide))⟩,(monoC false 27 10 (by decide))⟩,⟨(monoC false 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(incC false 11 23 4 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1257824460501553204927940493436)) (leaf 132507192058031)) (.fork (leaf 7194383321030331514884) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 737863646672391243276268879882)) (leaf 136901614280857)) (.fork (leaf 4227417) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 34636696870927)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4276565) (leaf 70925010083873))) (.fork (.fork (leaf 123708011454609) (leaf 476799378221)) (.fork (leaf 4424149) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 469148033815)) (leaf 45501833335)) (.fork (leaf 4489679) (leaf 54483429))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 85218258296859)) (leaf 125909315919971)) (.fork (leaf 48856629288) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 443777786579)) (leaf 134705544077493)) (.fork (leaf 52232641437767) (leaf 141304224751857))) (.fork (.fork (leaf 44964896879) (leaf 14844413698051)) (.fork (leaf 767577834835439090877182820374) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4243741)) (leaf 98416693764227)) (.fork (leaf 53205321) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 99517815234611)) (leaf 455590388467)) (.fork (leaf 655) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4440501)) (leaf 461765157637)) (.fork (leaf 66526426865689) (leaf 136905775554793))) (.fork (.fork (leaf 95111044505613) (leaf 132507191861423)) (.fork (leaf 1129071441495703231432567619656) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 96211495673871)) (leaf 1138976170883411369896697167948)) (.fork (leaf 52254933) (leaf 4260175))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 55531042086981)) (leaf 41877512257)) (.fork (leaf 4325725) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 57629541)) (leaf 95115071070253)) (.fork (leaf 408071512821) (leaf 440556167885))) (.fork (.fork (leaf 140202833862871) (leaf 681)) (.fork (leaf 54494462076) (leaf 4374837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC false 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC false 16 33 4 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 438945358537)) (leaf 408474215157)) (.fork (leaf 1252872095844639916863203786938) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 42817151055) (leaf 135805726941411)) (leaf 4456865)) (.fork (leaf 100617059360903) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 55040553)) (leaf 53330676293649)) (.fork (leaf 14844279480323) (leaf 51878055))) (.fork (.fork (leaf 48453926946) (leaf 400554402529)) (.fork (leaf 437603017411) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4440573)) (.fork (leaf 55528894341157) (leaf 4227433))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 103916265447477)) (leaf 72018749874179)) (.fork (leaf 4243835) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 50223069) (leaf 50780193)) (leaf 4571547)) (.fork (leaf 136904298930329) (leaf 125906229502117))) (.fork (.fork (leaf 50599947) (leaf 467805692693)) (.fork (leaf 139100905971885) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC false 27 9 (by decide))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC false 11 23 3 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 18 7 (by decide)),(monoC false 21 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 20 8 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 48934106488855)) (leaf 47978187)) (.fork (leaf 461496689413) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 54696447) (leaf 1105924)) (leaf 4358451)) (.fork (leaf 583) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1064700371882249584611597336622)) (leaf 85214231765019)) (.fork (leaf 136905775308983) (leaf 24740957921293))) (.fork (.fork (leaf 134702591025205) (leaf 1247920940039705221737177612408)) (.fork (leaf 72019286728707) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 30239724216359)) (leaf 136904835801289)) (.fork (leaf 48051224604) (leaf 47830433718279))) (.fork (.fork (leaf 70925010280529) (leaf 35737416605713)) (.fork (leaf 871577492225609516479488393248) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 120406926254107)) (leaf 599)) (.fork (leaf 128108608643271) (leaf 38521659407))) (.fork (.fork (leaf 107211712913411) (leaf 55777923)) (.fork (leaf 57645927) (leaf 44531361898505))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 11] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 127008828350631)) (leaf 4391267)) (.fork (leaf 732911281978543932467369525284) (leaf 52074687))) (.fork (.fork (.fork (leaf 53420589164) (leaf 58384705)) (leaf 727958917284696619459446849542)) (.fork (leaf 18143888236565) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 56875785)) (leaf 131407277777123)) (.fork (leaf 70926889607261) (leaf 470624609051))) (.fork (.fork (leaf 4440523) (leaf 55827081)) (.fork (leaf 131407143526567) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 16084304263614980227)) (leaf 1143928535060736335292688089166)) (.fork (leaf 54762930304) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 33538661785629)) (leaf 4571535)) (.fork (leaf 4497955) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4268551)) (leaf 52435179)) (.fork (leaf 4588017) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 139103053717709)) (.fork (leaf 1064700371365736244199323451438) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC false 28 10 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 792320313167227029817276104736)) (leaf 34638307680279)) (.fork (leaf 141304224751841) (leaf 53401953))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 1129071441495734758279226654792)) (leaf 1138976170883411369896696709196)) (.fork (leaf 1030033819615609698666218127392) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 35736342732825)) (leaf 445254361817)) (.fork (leaf 56187573) (leaf 4243757))) (.fork (.fork (leaf 49796268086) (leaf 990414902064898750246649135120)) (.fork (leaf 792339658304644129070137081888) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 15971647750865510403)) (leaf 53332555767885)) (.fork (leaf 4440475) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 476933612333) (leaf 140204577906811)) (leaf 48317141)) (.fork (leaf 47797941) (leaf 46977351692)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4465183)) (leaf 4555235)) (.fork (leaf 4588027) (leaf 400420168417))) (.fork (.fork (leaf 22541129293831) (leaf 4235779)) (.fork (leaf 70926620696633) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC false 8 17 1 (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 67626072694811)) (leaf 4440531)) (.fork (leaf 4473317) (leaf 58384695))) (.fork (.fork (.fork (leaf 48682785) (leaf 66528305913909)) (leaf 69827243728959)) (.fork (leaf 70927023611969) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 72018481422339)) (leaf 4456879)) (.fork (leaf 53330676293663) (leaf 4342033))) (.fork (.fork (leaf 4424185) (leaf 68725718491165)) (.fork (leaf 4342105) (leaf 49485699))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 58219437)) (leaf 1084509830362490931464203714614)) (.fork (leaf 57662313) (leaf 44025258081))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 112705378295877)) (leaf 51541311568)) (.fork (leaf 55530505150469) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 66524279119897)) (leaf 55056939)) (.fork (leaf 464449839883) (leaf 132506789404873))) (.fork (.fork (leaf 55614063) (leaf 698225385127853240133640929290)) (.fork (leaf 49305453) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(monoC false 10 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(monoC false 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(monoC false 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 625)) (leaf 70926620958785)) (.fork (leaf 70927023349823) (leaf 4571545))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 127005338427527)) (leaf 1129071441495734758279361364040)) (.fork (leaf 56908557) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 106115557138605)) (leaf 4456927)) (.fork (leaf 693292364427837485998026178580) (leaf 53328528777233))) (.fork (.fork (leaf 112706183635021) (leaf 125907840344261)) (.fork (leaf 4424165) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 139104664461493)) (leaf 4588001)) (.fork (leaf 137997233119323) (leaf 451160662759))) (.fork (.fork (leaf 53926305) (leaf 56351433)) (.fork (leaf 402165211875) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 402433680099) (leaf 47380054034)) (leaf 70926889394241)) (.fork (leaf 121509793800269) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 130307497500845) (leaf 4424141)) (.fork (leaf 4497955) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(monoC true 20 7 (by decide))⟩,⟨(incC false 12 24 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b625bccadb0f822b625bbcadb09922b625bacadb0dae16ea5b9c5c315b52dc6322847306a52dbe3458ad896db0e6456c4b6b808e2b625b4c91f15b12d9e3188ad896cb0c0456c4b6395b200ac14249f593ea2b625b0cad90cc20a125afc8df15b12d762fd8ad896b70b2456c4b598eaa2b625abc46315b12d5608c8ad896a7204c56c4b5183ca2b625a7c39515b12d3656d866f15b12d2e56d833915b12d263e28ad8968f2b642658ada968b2b642d18ada96872b6437c8ada96832b6c1fe8ad8967f2b6405b8ada967b2b644768ada96772b643048ada96732b644938ada966f2b6412b8284966b2b64374828493b3276456c4b3395b209cc56d4b31881a2b62597c0c115b12cb647d8ad89657185c56c4b2985c22b62593c76b15b12c9646e85f901992c8e2fb84bb0a0608dc411814296431d3c14a4b1f80222c661a784a4959b2b3456489410062146415c82c5049205bc3268ad0963b203430a84d916222a44547853307ee2c745648941159a2a44124816f161e193417a8ad108160b1419f85190872097c0918b18963b0ae4018838304be0b140918b1b93fe2bb61c68aed03b12c6624e81d896231fbc5488b10962f094c3728a7f15061fca58ac58708a52c4e3f78b11908e0762587cac91282288c50f824902de19345674b0d91c22c2e296891a9613263c1074b0795e602b433185ac960b15c429983f713fe0e0c1624b03893a0762580c8830b4209ea57fc8ad15fe25dc4bc882d08f601d42194aff958e1fac074872700ea20b44be847a95fb2bcc26180ad15fa26b413b4afd8bfa1ee42d64afb86f200a4557830295f317f4579c1e915ef1e3411388ad15ea2bdc4bc897d15e52bde57b829d0d7a1e3417e822711fe01d4526847a95ef03a421987eb158e25dc4168a47149211ec47f85d105fa1af257ac97b12fe2bce49b8ac7105a2bc639387ea95df0ae41c183f695db12743964aeb84121c6a573cae707e12ba63f78571108e1cb456f4ae792a200b42ca8ae58b5a26b413b4ae3879211ea570c1530872175c24e8adf871a2a340ec4add8452017256dc8ab15ad2b662e58ad78da60f6256ac5ad135a09da569c3e714361b72568ca1d14422b3e1f38ab50db92b364668acb90be2b264a08318958f19142a44ac58ca6138a561c86509c52b061f284e2957f00d42714abd8c46138a55dc21709c52ae6271828903452ade27187dd03452ad6271835503452ace2a085ba956307fc2dd4aaf875216ea556c0590b752aae49885ba9553203c3884aa783ba1c42552c38f0e212a8e01e87109543245c3884a9f8c521c4254ec2f70e212a6e3c287109533123c3884a97884a1c4254ac0dd0e212a4e33d871095231c4413c841c951f1c44481841c951b1c443b8841c9517138c0dd80d09513138c1b680d0950f138c00c80d0950b138c4ae80d095071c4438c835295031c44211835294ff1c4406c835294fb1c443ef835294f722fc2dd4a79870a16ea53bc5bb00660a1253ac5bb0c420a12539c5bb0ef60a12538c5bb042a0a12537c5bb0d5a0a12536c40901a129ae06888f70fb129a606882dd0fb1299e068871d06a52996068842706a5298e06880df06a5298606887e506a5297e19485ba94bb0d4c26080d094b70d4c0be80d094b30d4c43a80d094af0d4c2c980d094ab039c1a94a538fd20d4a528c353104a0002527c35303ee0002526c353074a0002525c35300a60002524c3530c760002523c35306160002522c45b0345290e08581a29483147c0d14a3f83aa068a51ec389034528ee01c81a2947324540d14a378c4e068a51ac2f3034528ce03581a2946322840d14a2f851e068a516c715034528ae0d1896f09c528a60d1868109c5289e1a581a2944b068c44c84e29447068c13f84e29443068c20a84e2943f068c48484e2943b068c17284e29437068c3bb84e29433068c3c7841c942f068c24c841c942b068c0a7841c9427068c422841c94230f4c1424a0f81120a12506c8bb0509282e449841c941316ac20e4a0784ea1072502c7050839280e20e85470e212806102841c93ff107411d871093fb068c09287d893f7068c40f87d893f3068c29a87d893ef068c0f887d893eb253c14249f38aee0a124f8c6c9050927be1e8828493db177414249eb85560a124f4c7330509279e14280690b7527962de828493c70a1414585ba93c30a1427385ba93bf0a140d385ba93bb0a144b685ba93b70a1406585ba93b30fcc14249d789a21f624eac18d0fb1274e44387d893a309a43ec49cf88021f624e6c0bb0fb1272e30887d893931a643ec49c780aa1f624e2c92d0fb1270e31e87d893830c3c3ec49bf8bbe1f624dec7d90e6a03424ddc7d901ea03424dcc7d90a0203424dbc7d906e603424dac7d9004203424d9c7d9128e03424d8c7d9064203424d7c7d90f4e03424d6c7d9096e03424d5c7d908f200024d4c7d9025e00024d3c7d90a8a00024d2c28505f216ea4d1c1470509268641e8284933f1594142499d84420a124cdc6b7050926661e18284932f000445287d8932b00042e387d89327000414b87d893230f34000498f80fe00024c6c8b50001262e2ec80009313193c0004987863600024c2c7a30001260e000880306a52606000877906a525fe000883506a525f6000855706a525ee00083b706a525e6000806706a525de000889f06a5) (q (ReplayFast.packedGroup 6 0x329c0a982a312c226cc4d68c8305ea09c41008c870226158c3f0871f09be104409b806110b211345ef85ac994f15c421c833f017e080464381130ac6323a652cc9d0529328e266863e994324fc1a38aff1936089a640c2371902050c16d88ef03a6327e4898b8b0c49327653f8a7d155e012c40d83ff0c2607ea64dcb0d0fc20acc2e284af06920ecc64cc7090ee5325e4fa856310762bac5ca870715ee0d1c64ac8e10986113442c8c9380c21f8409b8c918e3e137c2084c8f935a16b43f08bdf191b1c7c22684df10b2322e208813700c132261b88154990f2abc370865b0886129c02581431036321614983ff0c2624ba641cab707ce2bbe4068ac915de14ca60fcc1f0489320602085f70976140c36882370fea050c3d880a50a4e0a541498a7f074d31fe5338a83151206a263ecbc90e16233c04d841305760c1c4ad8a13142e28645a4874516a631ee5e586c498bb03bc4474c5f955e0cfc05f820102c60abc011858f13662a3c5ba82950e9e149c0a280a50f621fd436889330ed2317c3f78c7905ea23e4205867518b930f64ff8acd04be31ac57089b30ed2223c0778c3d0ed2223c0778aaf067e02fc1008163055e008c2c789b30e9e149c0a280a50f621fd463c82f511f2102c26c867507561cb401d8851093a050c0ec8407153e2aa4025881b05260e8c1ff8613074d30f614a8a9103b2203424e88470a661cb461e83f698f329a45358ab715721f841f386dd101a17145f083490b0e1c2422987730cd20ecc1fb8533108e076449f834715fe12bc11382b3161931de5e9886c98eb1b443fa87b1014a30ac35a8527052a293c5288c6698e705541b881ec98e3225c637c6d50192154449d4c6d8e5a1362635c123101931a60aa83710685319e4d685ad189e1f82632c1cd14f1318e3cf83df0f92006c07685d502a20e6c3ac887b0a2203fc04b8183062a0b3406d81eb14ea126c3b788b1080a10dc135836f0ce52dee2b7804908d2165c50c8a1313ea2e2c5bd8b870be20d7406d88f106fe1a5c2f4830d0966021c35284410caa21ac46b81d718c2084418a80970a2221ec3ac839b02a21754076801b09a609ac202876f123a0a842e083bd0abe242c2448421069931862df855f0b82122420b80d712e1317e05287b10fea2dd455784d90f96185462ec03b075621440a1806f174e1ebc1d18c5b80e224bc62586b298a7314c27987e0987b136433488f908a60bd455b8ab9187931664bb8bb301f5315e29589f5104e1abc62ac1f911662792629c5b1120a083432383db15f1314649b882c989f2f7c22686d512761544064889701c21ad40ef85270ac61c7c26f8411026e01842c182b30cc623842968ad510862bd447f891b044e305414a4c4d8b4e03f2625c74705b531261d7871a987f297c5458a85187d311e1a7881a988b11ac0904c4394be0662620cc0d0a6130fe2978c03033130f61f386dd17c2161a61dc23918731f840d7871f0fa930de51483ba986b185426c87ef0d861a3c473895508a630cc36e8be117ce161c2b883e708722adc19f840b05e930ce55a8ab907ce0bd4564840b05720cfc1c1843907ee14cc2b84c3196ea2a3c1a1867905b223bc3b1851b16e2295c52d8a78985f19fc0d74c2d93ea2cb447581f898572bf422686d512761544064889701c21f82614cbf111fd309e47084c3089a309636a87e1127603842a888970191308e523847a984314b43738276983f24ec2a880c9112e307607087e098372f1c149882316e604fa60cc35b182f04d44184ae39092169c4904af593022b8c57a4ad5865618bc29688e10dce198c56a4c159496293c57f4c13910a06d2608ca5f156610c43ab4c0f94be2a0453e889518062062606c74711c5302e090846b0a99302633e8c0786e20f72602c52b15ad300e471874712d5300626684f097ff1c9456b4bfd85b62fee3a381d297f3184c1a7801097ef0d3c4b14b0794a2293c47f8981136a2bd423d8b0707922b54421866317ea18ba586c9ad135e16b447f866316192fd6470852c97e72bcc261844d032d2fc648d822695f3065c3fd817f15f12fbe5478a91071a076442380ee97db0f9c1628ac917d70ae41c14be997c21b72576ca8f15222bb25f3c24905720e0c1fb853310192f96229858707cd2f8e0ef80a50f621fd4368893311f213642b88b1108720cfc20583ab0afe110c32d86e102260a525f0c9410c992b26564816e95972b2c04c4bdf8f722be2579c0ad15e52bde40b8af697bb191442b4ad7847a2b5a5edc09111852f662f382b097af1ce42234bd58a16071a5e9c37900512f464a6865e979f0c9c3db4bcd897a05e25e5c8730b212f2612986e4978f0fb40544bc591ba17e25e1c461022d2f061c98042977f24643164bbd85f61e1a5ddc49302912ee641f8566976f088c35c4bb5878a01ca5d9c4f703712ec61b48014975f25643364bad866e1f0a5d5c8830b412ea613186f6974f131c56d4ba5830a2b6a5d1c87f15b52e862cc8ada973f096c56d4b9d8de22b6a5cdcadb07ae16ea53dca7b15b52e662838ada972f009456d4b9592922b6a5c9c32515b52e463da8ada971f05d456d4b8d85322b6a5c5cadb0e422b625c4cadb01c62b625c3cadb09ea2b625c2cadb036e2b625c1cadb06ca2b625c0cadb00262b625bfcadb12ae2b625becadb0cd62b625bdcadb0666) (ReplayFast.packedGroup 6 0x32bc47f822705ea246c65d852d03be158c64a8346998b0a5429380a519761ec417a87f519061b44589893309b232e43b44ca5994a2d0c5a98cc50f9d32964ee8aaf021e25e44ed890704fa0f8c30c8a01140616cc12584e91366167c5138a2b032e30ac35a89770e16233c358875d175a26b44bd82910e2e01b45e48bb511aa1e2420982bb068a256c44581bd0dea23ac5e689f513122cd43c18ca5154a07646408bd300f61f3c2af8b3b108228ec127867103161bf43b28697061a021c220865510d602846558a7d15022a0c2e083bd10720e2c10d8c7509d612040cd82d905ce17fc032875714e629d426e80db0ade216c3198451023e1ef43774cab852a149c05287b10fea1b444998769159a0b14549825f12d2003c63582d911de12741d884bf087232ac17a88f90cea318c01d4c8183b22034501819718561ad43028ca9145627d44d98605130e262459a8acd058a097c635849d087232044998769111e0704115868f11ce2554653842f16922d9c64e8aaf150e2adc64183e716222b243e585eb0076028c3ca83031816017a64ec2f511f2136433a8b11007614cc5bb83f70f2a3192653ca0314562ed44ee89b30e9621045ed8b3b0f9e329c5418a7d14a2293c6338c83014a2c443d884d90fea18541d588510286327c0848c6115f5329e17a8b77194d32964ee897913b6241c13e83e30c32280450189770e16233c358875d175a26b44bd82910e2e01b45da878908260aec1a28989166a32945e987cf167621045db8081093e1e4c47783ff001e0ba454f8c75152532964bc89db120e09f41f186191402280c2d9824b09d226cc2cf8a2714560b4c0cb89770e16233c358875d175a26b44bd82910e2e01b446a86f50c0a32945578bb70102055416c81ed009532963a58bdb0fc23294557839d03da0b644d98acd04be3274635829518ee054c0898a9705e930f648d84650e0d317e4ff8acd04be31ac5708a2118561ad462f8c3d0719333e4ff8a8f071a2a0c53e8a2118561ad402085f70976140c61e8933046e050c64f8ccd83a623bc16d81fa999726cc5288a91182a32bc47f81d9044e0bd424e891b087232ec0ef8563197e11943838b23126623e433a87610075332619f840b0756015c3b382db05b223bc06a81d318fe2dea650cc2b0d6a149c5348a6b1512320c63b857105b210e41c3833f017e08040b182af0046163c3a7814516f60eac30a84d919422c4a5bdc0a50f622dec3fa4cc597a6162265cc6150f9632e2663c9b3032e30ac35a8acd04be31ac162897b198e2a940ec849d087233144d98a51182a32bc47f822705ea246c65d852d03be158c64a8346998b0a542938cbb05ea320c58984d9068e18546628c8e998f280c0cb89b3159a097c6358153054625846638aaf14fa32cc34d4cc7852a331c5578c7705b207b40254cc785ea09c4100834715fa113442c80610fc204dc20884df0e3e158c08986e10cb6110c2bf84a70756050c20583a3197933161d58563198715fc08984431983196c3704cbf87e20cac1598c939926160a65ec01d007532ee05287b10fea1b4449988f9067e19d42058cb980760eac42883a3028532de32d83ab196b15fc2214cb3809632c66238612995f29445278c67190602945888cad8f6213643fa86150da20eac49988510ed2050c3e583a3007532ae5438c8300be2c4c3e5803a99532a4c4b482d90ece015a632c3831596028a653c8f90cea00ea640ca8314fa01042fb84bb1902140a5bbcaaf060607b409082d904ca05ec2a68c638156017a630c8850eb52dee42881430526327a63aca9f14961aa254bc2a3190e25841388200994b158c38f84df082216b409b8bdf00c2113442c834698ef25a43b18a6914d62dc449f8a9298fb0b4c3fb8749111625e44ed89070e16233c3338977175226b43d983eb175a1ac43ae897b0e2e0a440368bc9178609f41f186190b6a026c20982bb068a0c1c37a88eb13ba27d44d98605130e262459a8c7d05a61fdc2cf874912f2276c483870b119e23242d9824b09d225dc5d489ad0f660fac5d686b10eba25ec38b8c590522104c15d865712b61bd447589f5136614143028987166a22a451389ff142628645a48b5318ee32940cb89ff159a097c6358ae1152e317c1c68c3d126631d254bc6b5185532963e8897913b6241c2d9824b09d226cc2cf8a2712ee1c2c46786b1175a26b44bd8291130e286459a89f508260aec4ad8a1316922d4c5da81bd0676133c13389dd155e002c0878ca5152e2abc4ed89b3159a097c6358769111e03bc5bd86c3155e276c55b8ab907ce1b744068be10d1e161c47384530f7e19a43a183f7014614cc42381d9080e0fa41e78c7300952dee17a88f909b21cb424e81d9080e0f3c0aa86df05b207b40254a97926631d40cb4ca5955e286450989ff111627d44c38989130a2cd41c68a8f16ea1374652860f0a7624ac0438231061a148c34b8a9711e217c2652c4410caa21ac46b81d7194a29245ba8aaf1432222c4fa8b7b018a31841088c6306ba2ddc0598ca707f2247416c8c64994f29245ba8a1913fe2df405983f905b20efc3d78070994b2dec63080c50422318c1ae8a6516ee02cc1fc859d05b209940e686fb14f2295c5b84c7d90fa2f5463e8b250e8a2f2c50086c514062d9c3e78bd3032e329456682c504be31ac37a859f068e))) (q (ReplayFast.packedGroup 6 0x2f2445481cf147a21f2644c407153a0f3c6448c5e993b1ad4615819694e72a2453982d9070e2dec1d5861516261362539c9690ec62a245358a6915262dc43a685bf0f5e12342a18b7b101224bc653c26511e5326e5f085330b0e0fdc2298668990302943d887f5067e102c1d588511902050a650c0a50f621fd426c8615075621445bd814303a623bc16d8c81852607ea533c68f0d8531e66358295136631e405287b10fea299c4ff8a1714422b8419f8c8115122adc55c8c3d07ce1b7440683ab17c218542c384d908a62ba43348c7699030bd420583ab10a2050c14981fb0ece0b640aa83cf17aa09b46404a67936625ec5928a27140228ac55789b313122cd405287b10fea299c5018a89156e30f41f382c5101a0eac5648c830c2a13643f78b130d86101c34783cf11ce05544aa82d90bd6328462f4a6785ea335421c833f1902102c5ea83ab079e30f4428815514ce050c16c8c9b0bfe295c52e82930ead31de1fb853298f3149c35a8c2b032d33566358a03155e12740ec8407101a0f3c582815515960b640f68ca1009532065e18977067e102c1d58c81179e21f46678bc903b532865e983e90f9e2d9c0514c1d983a225a64dc33f08160eac05287b10fea21440a1829303f61d9c16c870114d929565cd8806990302943d887f50da22144499814311f20a4c33a81fb00761d9c30982d907fe1564105805f10922aea666cc6b12f21d244ed8907130e070c4c289f508260aec29e81f90dea2f344d982d3032e333414a8c811552295464d82f503b2127421c833f08160eac14a857f0886196c37081130ac60b4c0cb8afd089a0d1c42c8061026e104426f871f0fc132066668749130e070c4c289f512f2276c4838413057614f40fc888b0dea167c6168c8118d60b4c0cb8c2b0d6a0a542938987038626144fa897913b61d244838413057614f40fc8bcd1366181465089ff14422b8419f80bf0402058c15780230b1e1d3c0a28cd5014a1ec43fa86d112661da44478a8918f21fbc07784d918ee0e3266ac2f508160eac2bf84430cb61b840898563191932861698197052a25dc5d489ad12f21d244ed89070e16233c3d983eb130e070c4c289f508260aec29e81f9179a16cc12584e904fa0f8c30c85b50d26026c33388d90f120ed41a283070266256c4ee89b30fee14143ae860512f62c945138a011406328466a8c2b17662ea45ea8a43147a28dc56c8ca699ab32bc4d98197052a280c65082f504e2080461586b50a4e2f0c4bb8cd5146a28fc520887d03b62f2443c8a7318d60cfc64e8439154a2c0a539c40b0756333a66ac9b3032e0a545018ca105ea30ac5d98bc313ea261c4c48b3512f625dc66a8caf18d62abc13882010d6a149c5e18977176a29cc56c887d176e28ec28681db179204143628bd916ce2d4c49e8bd3199210e424e81d9080e20340408c87160a055408982b905b220ec56481ed0e360f9c0ab839c99ab33546358c2b0d6a149c05287b10fea1b4449989b319420bd447c8bcf148a28e46538aa503b2127421c8675007632a4549807b09de305c02f4cd590fa076c5e481050d8a2d9c3e7816d16922ce431b4cd3814a1ec43fa885102860a4c497876705b225a45494c9b993620ac6578702993729a45358a8916e22bfc3b185a5044e0b64442838709de2a4c2df8c9f02861e6415780230b1e1d3c0a28c9b068d33461b882ac985f30bc1a34a97856604dc0308582985f1f842e289ad0b5a2f7c2268a6b14d2326c42c822700c22bfc09b8317185e1042646c34715fa32343f04c778c2a0eac4288b7b0286074c03788ef05b607ea667c0a50f621fd461e885114ce06a40a180d505b21d9c6674c0b826e018442c4ca7995e26cc17a827104021ad42938c9d08160eac6534c9d98d62be455789f5067e10e424e81d9153e0d1c643804b048a044c0f6893b0ac620ec16c855102aa03240408c3b1891329e55780a50f621fd45d98c3d10a2299c0a1829303f61d9c30982d907fe1c042408155103602040258139153e1aa45238a6c95b32ed456c4ca199420b12666c2d312f21d244ed8907130e070c4c289f508260aec29e81f90dea167c5e6860518d6065c63a8b1115222a3c0ec849d0e5a0e344ff82c519062c741d58197182a089c4bd8a5111fe246c2968a7f199a077c2b18c95068d318e5e4810494eb23e44994a73947e291456c4c7594a2293c6338cab89b218541d58a8314fe29f45bd81d311de0b6c0fd4adb8b060aca56cc3c70d762b640938ada96772f240e74c81976625dc5d489ad12f21d244ed89070e16233c3d983eb1786261c0e1898513ea104c15d853d03f21ac43fb85050eba25ec5d6871718fa0b1c41b82ed0c063292657c961198b0a8c566c15318d731ac566825e987b02945bd87b103a61fd4477885105b6050c667c29303f5317e557838703da2dec1d5861509b22c4c203804a999b2a0c53e8ccd16f532963ae897b0dea23ac2cf8bcd05a618140cb8c2b0d6a01046528c5f12661b443fa87b1014a077c2938563052a32fc5288c15199e23fc1138b23187932964bc89db120e09f41f186191402280c4bb870b119e1ac43ae8bad135a25ec14884130576195c1a286f511d6167c4ee82d30c0a262459a800b194a0b4c0cb8c2b0d6a26cc302897b159a0b1412f8c6b198e2a7c0ec849d087233144d98a51182a) (q (ReplayFast.packedGroup 6 0x283c5004ca5966a26144c389f5194a2cd44c289f5136625ec5e688b313ca0ee424182bb096a1c345928ccd179222a458a80a50f621fd436889330ae210e419f8c8905ea23e420584d90cea0eac3f7803b0d86211c0ec880d058a1a3c66788e6999b26cc66682f519962f8c2b18c8d032d32960fc853d08ea0aec125876d0ab627945078a0095b7114c567c3e10b0e1e845674a538b5a2f7c2268859068d3166162838305722b241f38b9b15c621245d18c3d8242201c63cc2650bd9316e6578acd04e2080405287b10e6e15fc1d5840b067e175c1c680a50f621cdc25381431146316a58dcbe70589320605287b10fea1b4449988f909b21fbc5e18571108e10e419f840b07561a74428848d02860a4c0ec845d19021d9c16d82d911de222447186ff0ead31f64fa853d07723152521cccb014a1ec43fa86d1126623e458984d899732a146664b1597ce0b12667c95508a6161c1f38ccf14562f0c54e884916ed322605287b10fea1b444998769111e07045448ab707ce0b14406858708a62554473868f0d8608ac3f78ca103b22aa46444ccb97ce0b12666c0a50f621fd43688a6914d62a2455b83e7058a20342c3845312aa239c34786c30fde1364650861507561a745bd848d070e0b643b1874d16e127764ee8a4f14a2065c6338c6b13ba20345488a8f199a261c0e1898513ea25e44ed8749120e104c15d853d03f21bd42cf8c2d136602943d887f50da224cc3b4888f199627fc510838d15c207640778cbb108e0bd42998ab715720fdc1f386dd0cd22f8458a4ccb98d627740cb8c2b0d6a01046668987038626144fa897913b61d244838413057614f40fc86f50b3e30b43ae897b19960b124eecc6b199a261c0e1898513ea25e44ed8749120e104c15d853d03f21bd42cf8c2d13660a5464e80a50f621fd436889330ed227744ff8a2115c232ec17a8ab715720f9c36e880d17c2161c229866907ee14cc57484d9197127766358ba905a61d7428281c313b61d244bc890708260aec14a8c9d199a2f2c4bb89ad0e16233c3d983eb1786261c4c289f50a7a07e437a859f185a16cc12584e904fa0f8c30c85b5013623241a289dd13661fdc302897b164a289c521897913b61d2448385b3049613a44d98987038626144fa8413057614f40fc859f144e25ec37a827d07c616d45928ccd111625dc5d489ad0e16233c3d983eb185a026c33387f7177a31f458d84390ae231e466280a50f621fd43688c3d195e09c42a187a909192c6e05287b10fea1b4458d833f017e150c3d4848c9487290c5e48c591152294c3018a0115b63294082819710f230bc21c849d03b22a7c6634c2f93660cfc65d80bf05ea0804617816318e6051256dca01052a32744d98989166a2b6c64182f51976335421c4adb814a1ec43fa8295135a16b43f08adb0ae210e43f08295067e02fc1008163055e008c2c7874f028a17141a487090ee60ecc4d685ad0cea00ec0cb87610e0e2bdc4708663056612bc1a34adb8c2a0eac2bf88510886050c32d86e10226158c411871f0e0e137c57b841111c204dc56d819698e70abc3a780230b1d294e3a48987038626144fa897913b6241c20982bb0a7a07e44458977175226b438588cf0f660fac04d86670fee31f256dc66300c22b6a62fc2b30cc5290e66280a50f621fd43688a43087215c464182f5187a32bc66282710756150c205848d003a317a521c0a50f621fd43688b1b067e02fc1d585430c2a123433a8c5f894200ea63ecc7d18bd31e617a8c8399060b1261ec851028615e41d1848d00761a7400e840a963721440a185790746123401d869d0cea185263ac4a7088533366358749130e070c4c289f512f2276c4838413057614f40fc86f50b3e2f343028ccd151e2a440cb8c751636065c63a8b1114a22a0c53f8a4f135a0b146418b1d07561f8461e8c4f0b5933366358ccd12f2276c3a4890712ee2ea44d6870b119e1ecc1f58987038626144fa8413057614f40fc888b0dea167c5e68c2d0b66092c274827d07c618642da809b0cce1e2446483450266256c4ee89b30fee14143ae860517562cd414a8c79177a31f464e80a50f621fd43688933148627fc5098a1914422b845a4833f1696294c17a88f9081613641d58851028631ac1498aaf18b60e34396849d03b2101c54e83cf18e6012a521c2d30eba0a5464e8bbd136618144bd8977164a289c62f80fb1402290c1628c830ae210e419f80bf151232245394a43814a1ec43fa86d1126626cc17a88f9177a2f0c4c48b3519aa10e419f8675081600ec1d5869d091a11745218a3f148a28e456c8cd2948721f45218a3d146e2b646694c79999a25e44ed8749120e25dc5d489ad0e16233c3d983eb130e070c4c289f508260aec29e81f911161bd42cf8bcd185a16cc12584e904fa0f8c30c85b50cce23641a289dd0fee181463c4c5b96ea2e9c3d78c5a94a702943d887f50da224cc3b48a6914d62a1c5448ab715720f9c36e880d17c2161c229866907ee14cc57484d90f96185401d83ab10a22dec0a1838703a60b64477876302c2145c351805f12720e040178b730116294c5b84c9d8a4e327264bc7470d45334e57e82950afe110c32d86e10226158c50189f513122cd40cb8cd3185611345e9883b0daa1f3c49d8b430aa220bc64b8aeb019229ec61d8925045a31a426d4c5f9786) (ReplayFast.packedGroup 6 0x12c0f6881b05b20ffc3b1861316e20b0402b4c5b8a3a0d3c0574c9180c2044c09b8563192128c65e58bcd066a050c5e885790a72123405180e510d2252a570cbcd15c2286c50e826114622c8c1fb84b504920ae44d98b3518b602943d88a8715122a2c55c86dd058a20343d083e108a62554473868f0d861fbc26c8615075615fc5bd8737070e087416c83dd1899316e17a8c5b043a280450187cf17a63214299880c990b02943d887f50da224cc47c84d90ae22c4c21c84d5067e102c1d5885102862abc0258c8510352b8625a80a50f621fd4368893313662b7c4d98c9d075615fc05287b10e6e087458a857108722f343fa86d112662cd457082d515f602943d889b3193a0eac2bf8737043a1fd436889330ed2223c0e08b35150e2a2c4ee822b1402280c5b781d90f9e13544058bd3056a290c02b4afb85ea23e426c86750fde00ec36188471402280c5b781d90f9e202c5e9880d058a015c347861311ce0ffc4aa881b08a6161c1f3884915f52b8658a857108720cfc05287b10fea1b4449989b315c20bd447c8be3081613642b183ab0fde15fc42886c3108e1cdc0a1821d05260d1c64a8af70e0e0764405880d058a07ec34782db11ce23bc4aa81d308a6306c2c38ba507cd315e55c86dd058a20343d0868f07c2315a616c4530dba1e841f04b23896a092415c8383058931f621c8c7d0ae1316e05287b10e6e15fc1d5840b067e10e45578c5b160a203264ecb150ae210e419f86150816136417a87ef13ba1b0a570c0a50f621fd45448a8b13ba1b0c3f784d90c2a0eac4288b7b028614741ff80af052629de2338a77023933365e38ccc998b331400e4af9848a2be2635cc6b15c132be6578270959b2b342eb4be798d61272567c4b5159d2fbe4ff8bee95db31ac4ff8aec98cf239c4aa82c4960f077c2b1842906921c243b983b3095e307c64a82b30d6a14b42938295182a2fc45834cb9852a32f629386b4997f2e6c5598ba5100e306c15e8c55869e147251ccbd10cba28e40e24c7d858a314e406838318ed329619f86d112662a1417a88f9081619d41d5803b10a213e40a149dd956e0f9c162880d0b0e1a3c62bc45312aa239a661c3ab19852c6e58d8c5717962cd44c289870a0a070c4ee8ca513ea26cc3ae8989032e314c1e08c7d1426315456f8933197e2f1c37a8cbc98fb2cd44c2898718fa0aec3b68bcb13ea262465c8b35130a261c63e82bb0eda319c5078a0098cf2cd44c289b3032e319c17a8c53078232fc49988f909b227d44f28483096a2f9c64e8294984f055c6244cbd92e607e41438553025531564fa8c5497cf2c445f382c4997f077c2b18cbf12f632f429383910d6a2c8c6134cbd852a294460a8c2b11fe089c35a891b008211945918706984f309c57b870698cf29a45358c6698b332bc66282710402058c22185e30afe08741d58c59197a102a656ccad01492c6e05287b10fea1b444998c57166a26144c385050386277465289f513662c6c56f8c558aaa120c62a4b1b966a26144c38c7d05761db45e589f5131232e459a8985130e31f415d876d194a27d458d89b3130a156c241824b096a11d41248c2d0572280465080a50f621fd436889330ed22adc1f382c5101a161c229895511ce1a3c36187ef09b21f2c30a803b075621441d1814299430bd465d8439160a203258dc9e5141e280265ccbc70dea07e409583e3050e25cc5b78a0098af2cd44c289870a0a070c4ee89f51312315c5e386f503f214f4095847505760f8c125876d050e156c4f28a0f140233365098a170005315e62b8c9d052a293c5288c67032d290e603876698ff2f1463f4c1f983e2be2655c42d0b02078a62bcb35130a261c28281c313ba32944fa89b3014a1ec43fa86d11266315c56f8555090607e445989e498af2cd44c289870a0a070c4ee8ca518ae0b14655880d014a1ec43fa86d112661da44478a8f141e0e3407786c30d1e239c4aa8453152227d44d988b303f2155425a858714860f9c55b82f494df0d3c3094c9b94422adc55c83e70dba326c4064adf8ed2223c4ff8adf144229bc26c88f905ea2adc55c83e70dba20343d0868f14e31b6447388010f7d2b7e0e086c3045603bc56f4a6f95a2114c33483f713fe2ba4299880c95a312d41f085870f422b42655c987038626144fa8b350a0a27942ad824b08ea07e45e68483096a18145f38b11195532964fa8a110b3e27940fc855b0d8211d262bc9dd13ea070c2828985166a315c616853d08ea0aec125876d0ab627945078a0098af315c216858103c5315e4ee89f5136626b40e187f70a0a0b4c3028ba9130e261459a897b12f225dc3928ad718ae233c3d9866707d631f415d870d0eda001c5928a27194a296c5378a71101a33345e488a9197202943d887f50da224cc4fa89b3179a22cc44589e5090612d458d80a50f621fd436889330ed2223c0e08bc315122adc1f382c50b0e114c4aa88e70d1e1b0c11587ef09b2328430a8bbd075621f45bd8bd503a607644778a9d0a62012a58dc2f511f213643f786c30d1e2c6c47380a50f621fd4368893311f213643f78571108e10e419f8675081600ec1d581d9199e0b1265cc1f908ea092c2ad89e5141e2802666cb35130a261c63e82bb0eda27d466689f513662f34459888b13ca120c25a8cb905ea2c6c6404ccd83f211d4125855b13ca)))) (q (q (ReplayFast.packedGroup 6 0xabc011858f13ce2b64406853307ee28f410e85a7146e110c2bf84a70756102c58e833f164210e45f38c5905aa050c0a081d910161b7c34d8cb100953166221857f0756102c19f843917ce2b3466289b3191a150c2d38bcb13ce316401d838d0ec212842388a0b140a2c14383848d0146076415c8af710161b7c56482c500960f9c61a81ed02422e6c61e88490c020b641328b8500c60f7400481710ffa0d1c2258c950b522baa56cc563135a1f8438f84df082204dc0308ad9089a21641a34c2f979a26cc646820113ce02943d887f50ae210e419f8c2f043a31cc16a8cc705ea102c5f183ab0ac621440a188230e0e2bdc64a8346999f333c596899f13ea15540fc8bcd014a1ec45438a8b191e320c3f78b11108e29ac53489e703b2101c36f8a88991f136430a83ab0afe110c39b865b043a1b846478afb0ac5333e596899f13ea15540fc8ccf05aa02943d887f50da224cc4d982f511f22f3448789e7193a30cc5bb85a7191207645f38439067e19d4205803b075615fc221865b0dc2294c1ba83471596028c60f8113052a29f453f8ca117a9307e60f89f50ac6290c41d8c9502422bdc13287070a9a332c624871b07de152a529c5a7135a012c40d83ff0c26015c53f82950226158c5298061026e104426f871f0fc12dde4d68be30ac61f8438f84df082204dc03085ad17be113442c8346986726cc17a8caf0402058c05287b1043a178c39b865b0afe1b841d58b1d08160a5419f8cc5022610e401d8be703b2101c36f880d058a290c5828c331036048415c83ff04ca2b24309854d07ce015c424845d00be2f3c5bb4c9d93ce1b3411982bb0eda2802552c4b5154a2f2c05287b1136632741d5857f0e6e087458a85710872279c3fa899f165a27d465287b1136632741d5857f0e6e08742d384430fea214458a857108721b444f38933179a331c51b82f511f219d45394ca583f214f4413812b08ea0aec46783e30496001c222828702ba289c3668a39141631cc6698ca4954b26cc05287b1096a32741d5857f0e6e08742218b1513ce2a92570c197133e2cd44fa8505163614ac56b87250e92279424184b504920ae459681c30ab6092c23a81f904320f8c4b283b905761db43a88ba90eba0b4c302898913662b845de8a1b143a02d41308cad0fde1b0c62b82f518fa32ea5dec9890c0a0b4c3ae8ba90a0a1fdc0e18b1b0a562b5c3928751133e2cd44fa874913ca120c1dc82bb0eda08641f18965165a156c125847503f22b8425a8007014a1ec43fa86d112661da44d98adf162a289c64e857107561a7421c8851177a26cc24184b5193a0eac2bf84430cb61b84408814507720aec0038a27165a267c4fa855b049611d40fc83670d5e233c222888f038201f44d6897b14d22adc4ee85ad11fe1f841f382c5101a1b0c2e28587009a1fbc1a482d10f961c2419887730e860ecc0b488c715ce28c416a803b0ec21c1c57b846511c2246c3318227056630542c18c9105292ef617a88f917c619d42b18bbd05aa00ec3b0870715ee32541a34bbd8c0a2f2c59681c3133e27d42ad824b08ea07e45e683670d5e233c22283b90576234438685f3163614ac56b87250ea21fdc4d9897b12ee0cd4592814317a215e424680e5129628d43a28bbd0a492c1e0cb8b07068d2a765428cc69967169c65981d917ce1cb454e838c97df27fc05287b10fea1b444998769111e2fbc574829509b218541d5857f0886196c37081130ac6323a669cbc712e529ce2b18a7300760b546694aa58f621fd43688933136632245528a8505ea23e458984d8954b169c51b8563191d2a762df8a9c98d313340d64aeb89221c6a51bc65b0dc2044c14a8a7d14fe2a0453b8c85089d28f62f187370cb615fc37083ab02262c7414a4cd38286208c3838af7192a0d1a56ccbdf0b5929ce2b187610e0e2bdc64a834699ab2c4426c4c738ae210e405287b10fea1b4449989b318e6279c6634c7385ea23e45f186750ac600ec3b0870715ee32541a34cc399860a52663ca8b150e169c07e83dd05b217fc0f68a771096012a617c5710872058c4d685e30e6e196c2bf84a70dc20eac30a84d90cea2c4414a85ad0fc2044c2b1871f09be104409b80610b060acc33188e115ee1c1c411876102860b5401d4c8d817e32bc19f82f50872320c2b84c538afe1cdc10e4acb9596314c1624c7798ee2032665c925110212aa60ccc190b51322626a8cb299031f8438f84de984f028c1f38ac90bd5290e4fa892117b624941d78a43068d2f564fa80af103629dc4908a8117b6249414a83af068e044c521ca430e352a763d785a7153a012a667c0a50f6226cc17a8b2d133e27d42aa81f9179a243c4f38ccf0e6e087466784430cb61b8405287b10fea1b4449988f909b227d42d38cb3162607645f38439067e102c1d5885117aa050c1ff8293015e206c53b892115022f6c14a880d068e044c2998c1f07ee20ec61382b907060b12613cac9184e0f9a659c80b0dbe32cc02b4ccf995e08042bf84a70756050c2058293067e10e45f381d9080e1b7c0258a9d996224ba5eac0a50f621fd442881430526184c389851d03f62dec2908c7e994329bc0fd4c3d9736212461e8ae2948720ec60f4afb82260a5453e8a7f14ee1cf4642cc070bfd323e6478346989b02943d887f510a22dec0a1851d05260ffc0578a769513) (q (ReplayFast.packedGroup 6 0x22345364d418b4a2dc269fc1c1111d34f63d880a49a770fc408d4af992762be25d7c495175d2f1e4218baf87922b1a5fccbbf17f1303e5d58c0e989f2ebc6274aed978e2bb25e4cbc9100934e65e484549a6f2f1c0014d3597a2017a699cbd1062134c65e182b49a5f2f0c2274d2d97861cf2695cbab112934a65d587d29a4f2ec40174bb5976a14a2692cbd90961348e5e384869a432f643874d1f978e1dfa68ecbc7027d346e5e382f09a332f443ce4d17975e0f5268acbaf0115344e5e884aa9a232f240794d0f977e24ba686cbbf03f5342e5df80569a132ebc2f04d07977e14fa682cbd91279340e5da82249a032f4c3d54cff97b216da67ecbd9019d33ee5d8895299f32ec41974cf797a2252a67acbaf057d33ce5e881c499e32f442844cef97a20dda676cbd9062533ae5ec864899d32f4432e4ce797a2009a672ca030f9d338e5d5885299c328ac3a54cdf978602c266ecb7500e1336e5df869a99b32eac0cc4b0396c22c0a65dca7b19752b965dc8ae499af27d40fc4b0f978e2c3a565cbbf159532365dc8c8c993f2f1c64f4c9597b232525c1cbaf170530de5b18c36982f2f1c3ed8b4709c928c651883ac96b729ec5ca8cba987b27645ad8c3c98f3050c42887f4973728a45408a7d18222e6c63c83f4995311ac2c24b039772017411f854a952f300c53b4c6b96e631aa663caf50a5a331c159819695ab2ed43a94cbd94be2c02573cbb508bd321e64383490e121dcc1d98169032e231c57a852d136226dc13b8ae70b5931c663886b50fc2077c2938563197a1c7c11384df15aa104454b819698472abc40c4bf797ee1f5a628c34f0dc531663fc89eb18b125f624687f50d3a1b424bbc5d1053a10cc4bb897d12f231424bbcc2312ed3066384877307663062564c16318fb0804657ccaf017e0cfc63e82b9159210e45818570990f2c442e287e099930cfc2054c718fc231c45f94a3b8c820234590c50315e312ec2fb8af0962305144c1c98316222c545904b03962a0bd24c1cc9b16212bc602086b5161930ae61586b50a4e294414a4afd95fa065a615cc2b032d2c8e3348b2308a532f660a829497e32fc465e8af097e3293c14a4afd889a2bf2578cc2b032d2b1e5788ac696272c4c5f8898312f23242589c981146223fa648c93715fd28c65188c9101a2213c1a94c9199221f643d680d0992300044378352946328c464880010b160d4a648c7d906460342518c0d102be0d4a573c02d0dcd27765ec828095eb30541138a51149e18bc48d884315ea23fa602cafd089a065a62bc29f13e60ebc3fc89d70e4a315c6024cbb977216a25f1ca8114fa2f8a62bc72910ba009a635cbc7150629f40948ba10efd31f66358c7c995b2eac2d38093009632842d74bbd8b8a0d2258aca251446287c58a4ca597b61b2a579caf304ed312652c8a5b0ae52f7e5d7823495cb2d8407c89eb04112fce0cb844d17e62f7c5724a4394be2abc0cc8303194331840da4bd5950a2a2c3ab4b838d9e2e0c45e4c1f923615b2529c8cf0d5e27925bbc05b075a24dc5ee4c33976a15a264ec76912652bee36887f4951327641074c6598ca0b12647cbc314fe2a0415a4be3955e1d5a588c57108720cfc05f820102c60abc011858f10221d3c37082950cb62c4422184d90afe18541d5497781d210cc3f5882d12ee2b1a567c9ff162b2c54568caef17d12c8e5688b22961f114c4fb89fb143e288c5878acf0bd60a0c0518b690349322e645858294e30f9c36e87a114e1331e19586e704ed2f8653d8bb90f992b4e5408a7d1566173c3ab4beb944a2c3c5f582c49617077c2b14b0d9856065a56aca6b14d20cac56a8b0d108609dc57a86e7161623fa564cab9156e09245648be115a531c60708c7098e711ac1b14add93ea2ee44f58b59087e2b7264ac41b170a226a4e7cbb916c2273c4eb854a98b32ee45b08c58987b2c244748206986b2abc136808512412c16557826d1172248262cc7ed16ae152a5fccacb17f22c02609c35b18262c0251bcbaf131a0afa64bcc9703a528f641d871a95b309242f54c8d94f616a409887cc959729f453f81fa97372e6c2188ab3100d30be16c8969152530660b488c6996f0d3c3eb4b2185ea32bc1008163055e008c2c7881116421b8458e8cb695df2ad41f38aef0589311e62387d6999722045dc8a7b124a30646654ccf977229ec254808504da136c4908a73988a0022659c44d17be16b2635c9ff18d5326e406853319360fda605c41118160d1a64dcab91935313e5b988230bc1326e64d8a1b143a1b741628be119070e0c12482b89937326c6414aed96da25ca5f7c19717de2bb43f089ad189e16b25f7ca4f17dd2bb65288bef997230aa625cc4b11c52b7e22983e10b0e1e845694aa5978207f2570c68f04552b5e36880f695d32ba426c4b1b8fde13625ffc52b17fd2c1e1698b07163614ac56b872510ce1d440e187f70a0a2ea43ae82d30c0a26244cf8b2d13ea2b845528a1d141a28cc0fc853d05761db45004aa593ce2a940cb80a50f6226cc3fa86d1165a27d44998adf133e15540fc89ff18d60cfc4d980a50f621fd4368893317de326c17a88f90816136433a83ab15da15fc428829508861cdc32d821d0dc2044c5398cb2954b065c552899f165a27d42aa835103f2333c0528c2f0f6226cc64182f515962f34646820102c6) (ReplayFast.packedGroup 6 0x27cc5b08d93136e26d44ce89f316c2274c4ea81e11ba6081c09982e31b1e2cd46f589e50bca398a6c9cce30c861a7c49a8d931b1e023c6ea8c57167e294e4598a529cc722cc6734adb896a13fc18f8ada959f33545488a8f09fe0c7c5678be718d939866458dbe9c9f26dc4da8a511496393c5ff899d19c61d7472fc98b178d39765408a7d155e1d5a72dca51182a292c5d7cc1f12f625fc4c08bae9cb336fc6408c8a959b27fc5f38acc9caf27fc5f38c6c978b2a445e24e55994e2b2a729cc8b161734f45858c809ca32c741d58b0d164231e4702ce0514e9393e4db89b514a2292c72589991c9b1a445e34e4b93da04546714e0b9c922a445478e0a930739245488db1130539265868c9d14762bec7024e47950629f45d28d229c8b34fc5488ae099bb2ac40378cdc9a232a0c53f8d109c872a346364df79bee26e44d98db515ed390658a85709c7f0bfc69a4e3d926e016c5188d8c9c77181c27f8d5e9c7312a46e64e37936626e462f8af29c6b0dec6e84e3395d63202718cab71a8538be67e8c47060538b62d3804a9c57169c4904e2998be2bca713cdbf15ed38966338a6695db2db45764e238b9233ba529cbff1bd601e45294e219b7e308270fcdb51841386e6df8e1a9c3b32cc6de89ad15e5386e57b8e131ad9386669d89511b6a26b46dc4e1792f625fc70ac9371b91384e4d68c5e9477327451d8afb1c2334f46384e0f921e284430384971abe2d0c6ea4e0d96de339256fc4b515bd382e4ff8db118b938265f28a2117d12f165f38dae95db34dc57684191789381e60e8c6e9c0b34f46634e03921e12d46ca8be515b2007c5b28c369beb37d45128c669c0326cc6de8af2998f077c65c85631926331a526ca4d17d937fe4d98af31bee26e46da8c2115ea330462f856319252f766458cc117b937f65308a6317bd37ee5118a1f1bf32b646138a4d956a2fa24bbc977149a186c317814a949b29245268afe9bef2ef460c4bdd8ac632026eec8db1bb9331e4d98cc6937736fc61049bd937a26ec518820717b937d65118a1f096a2b6a6f9cdf31372317a6f9c9b315e5315e5dc8bd118ad32265df8c8897bb24dc02d8bdc99972f446654bc780b611ec41688ff072e2f1a5d7c05b08f620b430d8045175d29565b08bb906f6152a61fcbab155e30fa571caad15c5276e4ed86c10b66241a59ccb390aa61a4c31b4a29945204d44698a549be32ce406388210c6d37be59c88c10a6e18da6f6cb390bde013c31b4deb93b617bc20989069bd32ce42ae83a10c6d379e514874708ae2952672cb37034233926f2cb3903e618da6f1c9db04fa241a6f0ca29013a29526efca290bda295265fca290b9e32fa6eeca63175a04426edca63175a17d2584c9d916112a965e78a87015527f64fe8aa497af28545eb86649bb32f34542856a9baf2d845dc86a09bab2d845dc805c9ba72d845dc83ae9ba32d845dc82089b9f2d845dc854a97672ecc2874dcd977229ec26d4dcb977229ec44849ab975229642564c439756310a5e0ca8117822a2c37f4bc5978a26ac4864dc980b611ec416862f178d2c964d58b24958f24dc41688ad158d371e4f386c102ba1b326e2c9e7109a1b3266eca0308d6158466e4dc394060d3c10f8cdc9b83280c3a386b319b92c463f081af1622171433f4bbd8fc22c445de4c99868e32641d984ae95f30d1c57c80c90aa1317e0cb8c5f0b5932ce6598196983330640cb4dbf832e0acc1954dbd832e11342614dbb84ee1c1c2ca846495ef09dc38386e715ed36e613b85950235320e64182c4959b0e3401d872d0f9533261c682f5159a33226dbc38d00762b3433a4c6d98da0e3262ecc5d0719331617a803b198a102a63ac2f50872332253aca7505e928ee51d82df05e92bc60a1821d15e2214407b4b21964208dc0a14c7d828631f463a4ac99592178c10e4ad7843a2b5c5784cc1852a33040894db5805a16b256ccad9014532be6578543091936ce34e848c95c3203457081d894cf299c4064db1908e07625f3cbe703b136be01d84390ce9260e01d87ef0f952bae4c18aea94031b0447e8a0093cb1b042ad89e49b5b1b043ba4dab8aa618645004b498aa60dac5a44da98aa6025255dc1350efa2aea549c13509de2a4a6d3c13512e9369623581b315252dc623586fb16e1368e23583049b4311ac1fa4d9f869e0d845494d9d869e02e45b84d9b869e1c4a6ccc34f04a1365e06387e71691365606389009b27031c1014d919182030c5004d8f91821872536c4ed09ae29b26c6c4ed03122dc26c5c4ed0e81362627681729b0f13b42a74d8589da21c26c1c4ed124536061b88559157535fe1b8870114d935f61b8817a9af717bc3b68a009af317bc19e87c69aef17bc1964d758bde20a2513c55d06ae289a6b9c55d002e2d2266bc55d104e335a6b8c70704aa0b2a6b7c70707e211926b6c70711c22bda60fc8ff0c360e5c0a5497791fe186c60f89769ad71d1c0078a92971b1d1c4538b8c94f31d1c28d8a789ad31d1c1378a6c9acf1d1c3068b709acb1d1c3c54d638e8e107a6b0c747031d33861268ce0986f1e0461b4d5f8d0a30da6aec1ab144d356e2748a269ab3103c5004d5785d62d226aac21913c9354e24189e49aa3155466b49bf82b626fa6a7c4a3137d353609e8aba9a970bbc55d4d49890a2aea6a3c7e3152535160c98a6c9a87))) (q (ReplayFast.packedGroup 6 0x293c53e8c9b1a86329c6864d8f9b1e316c64f4e0b9c1637ac7508afb161534c653f8a81150a2a1c75585ff0b4e301c6984eb59a7a2bec30a83ab196a0e046ff8a75150a2a1c69a8e550a993abe75780ae989b03c46264eb394de341a758cc8712a236e457a8e211842396c6438db51d462ef464c4eaf94de3432756ca8114fa29da755ca8114fa29da747ce491c8a3a3c6338e5b13e6397c3558e9d191639ea754ce491c8a319c6458e9d121e3aa46ea89ef19313aa65aa8c989d4f2e2c67e4ea5990e25446dc8af51c4230846da8c991d4726dc4da8a51149607bc1698bc69d432c5464d8a749d1b326c53f8a51149e29f46a18ca71a19321e5de8c1893ab275473d8af5190e2ef460c89511d1a2ef460c8e491c8a27547478c6719163a7435589ad1b6a34ec72d8e5f13e23262746cc211b7236d472d89b51d1a081c1698c989c9b1d747264e9f8b4e34ba746cbbd03de326274ece491c8a2c8c6fa8c77190233542b181df1a7a2bec53a8ab715722b7a747ca251c1637ac64d8a7515f634f40ef85631902322c73d4e5f933626c44d78a511496338c5838e5e93ab275458a8c9b1d1e37ac53a8afb1a7a077c2b18c81191639ea747c9d518ee2ef460c8c9b163a0eac58a8af51d1e2fb473d8c8b1902158c0ef8d3d15f629d474e89d5162a326c7478e7b191632042b181df1a7a2bec53a8bbd18322bd474b8e8d13aa2c5464d8c771d1e2fb46418aef17d239ec6458c810ac6077c69e8afb14ea2b3c58e83ab164622744878bcb15662b4c63c80d30fe2339c6328a45173a375c1ba8b4b0d8e38ba74ece3304ba061c7388bc501e22b4c63c4e9b93d63a6607c8dd295a7297c5e58a8314fa173c64f88091b422b4a74bcc7719062bbc5f48e7b177a2c8c4878b57160627bc64c4e9594a2293c5408a7d182236846a14e51815e394462a8c9e9d1f275463b8c8319362c5450d8be91d2636cc6458e7a9b672ef460c8b1d07562f2c57a8a51149e3204719856304ba061c0ef8d451ce234f46d38afb14ea2f140788943010631e46d98c6517421ffc5cb85db13b93a4e74989ef177a326473d4e9398ee2ef460c8b23121e2bd47498bcd1d1e37546e98b431682357c4f18a111aa22ffc61087f91b693a4e63b8c8314362fa45de8c191646243c64d8b1d07562f2c57a8a511506293c53e8e931d2a2ef4591890f09fe37545aa8c991cf53a565e2859b1cf635fc7388c8b070e0ec45ab8c81193e37542b18bdb03be34d469e81e715f631e43d28db29d27326c58a8a7515f634f40ef85631902322c73d4e918b3e3a0a620ca51149e322c640856303be34f457d8a75178a2c146308d449d1f31dc6418a1b17d22ef460c8b2319362c5457a8bdb09fe3a3c5288a4f1882322c640856303be34f457d8a75178a350c6228b0498832bd45408a7d1c422c9c6a889a5134609b4557881918822482747ce7b191632042b181df1a7a2bec53a8e8d978a39f62cd8e7093ab2f2c7248e4515ea3354705861518ce0eac65a89d519aa18541d58cb51cfa2a146ff8e7b14ea322c57d8d3d03be158c64049d59306166c0c38dff1cf6322c7428bbd1c6630647388c8116ae158c0ef8d3d15f629d45438ab715722b7c4878e8717d22f947458dd517b6007c69a8ad90a9a329c1ba89d49d172a0c53e89e113d6363c5ff80af181a31543518c9f1a6a31e45ed8e8987f62db65b68d5e9d0f2f2c5418a7d1436363c0578c0d18aa1a8c64f8d3518f21e541538c269b1f297c6c74e859cf6322c30a83ab196a37fc5428a7515f634f40ef856319013a0e59389a31aa12c5e5088d5e9cd32074474820693af243c73189d71b6a30847348dd31bae277c6c4cb411aa139ae6ea89ef1902302a73ece7d03be34f457d8cd50c2a0eac65a8e491c8a382c6338dff14ea2adc55c8adf1cfa077c69e8afb19aa18541d58cb51bfe29d45de8c1915722adc5438e791c9239147058c6717962bd45418a7d149639ac6108db51b1239f40ef8d3d15f6335430a83ab196a37fc53a8bbd18322bd47358c211b6a382c55c8ab71cf6322c7248e4518ce2f2c5418a7d1436334412e8e3313ae034c63c8a5f193e316c5f14d8997d22f946888aeb04ba39c40788943010631e46d98d8915b134464878ab9156e398c4eb8c570c0e2ffa668cafb19aa18541d58cb51bfe29d45de8c19156e2a1c7248e451c16319c5e58af5150629f45258e7101e2250c0418c791b66309c6c4cc9f08b20e1c6c48cd11a222c5c15b8dda9cd739f40ef8d3d15f6335430a83ab196a37fc53a8bbd183239e47248e451c16319c5e58af515062a047358aeb04ba39c40788b271cda3132735c90f15722adc7318e6a9d032ae455b8e7f9ce6320a73ec5631cf139ce7398bec9cf72bd473b8bf49cf32bd45fa8c81191639de62f89ad1c4139d66138ad91ce7286c5f44e7192a236ec6b78e6f935a36d2736c9a311d63542735ce691ba6375c4ef89eb168235444758bfe9cd3398c4878e691cc6227448789a311d635446738b47168229146ea8be913c238ec5f24e6997fe27ac07c8dd517d22d0c5a08be51ccf02d46a88e6593c6357a62bc9eb0ff2374a4ebce63113a243c67385c913ae2fa46e98dd717ca27845a18d5e9cc713fc18f89e597d22f926f5ca91151e395a6c7ca8114fa2abc3ab49d594fe29f468349d386ea38ba6c9c9b7133a) (q (ReplayFast.packedGroup 6 0x33e44408d3103be158c6404cf99a5a2ffc6438ea5135a36d469d8e5b13da2bd45fa8c5f191639247228e0b18ce3a743558e5f19a226cc5288a4f19f234b45ff8c871d4a26b46da8d3b1cb627b457a8bf518be322c7248e451c16319c74e86ab1cbe26cc668857d1d8226cc57d8a75180e31c2760cd3d18e229d47604cf999f234c428b8c711ad13a3e5258e709d4b3ac472d8bbd1d49349e59786f51aa134b669689b1135a26bc6688c8715ea2fd46da8c5f1a76322c72d8eb51a4e34b44d68af517ea317c6438db51a76396c4d889af19a23a3c5718c8b1d6a21744c1857d180e077c2b18c8095c7292c7384d279cf2349c42e89831102292c7384d27935a2bd45fa8c5f191639247228e0b18ce3a743558c871b6a34ec72f89f1177a3262603c9b30c2a0eac69e8afb14ea2a145438c069d0b11bc6694d2d977a3ac47528e5a9cf32bac73c4eb59d423ad46404eb1990e25446dc4cd199a23ac46968e5b133626b466a8c9b163a0eac63b8b2315ea2fd45288a4f18be350c6bf8c8b1b42072c640856303be34f47558bcd162a354467d8e85165e208c63c4d2d935a321c6da8d3a99a333447588cd519362c741d58c77164637ac6438af514a2293c6968e5b10ba04045e28d2711020e046a18d451ce231147418e91179a1bd45f68ae3155a28a45d28af09a4f349c7198c8b1cf534b64d68c871b6a34ea626cb271cd933467588cd11d6226b46438e5b1b6a34ea668c9ad19aa31dc59186ab177a321c57a8bf51b6a317c69d8e5f13e23262758cc8712a22bd46108db91cb639ec6438db5177a3a8c64c4e4d99c62654525ca51149639326d9c47706120c0a754cacf1bd62ef47544e9b816a23ac5778bff1d362fa2729ccd51bd6316c6df89b1135e2ef47348c989a4f2ee466a8c9b14a2293c6938d7f039633e2749cbe90c0e2bba693cbb919aa326c5288a4f1afe072c693857d1d1a33524eacb59160637545f4801f15dd286e73d8a1b1c16322a50dca1b13aa3a4c7294a1b9c9239146338e7b19163a7450d8db30c2a0eac4ea8e931d6226cc5e58c8715ea2a0c5408d3d15f639e453a8ea115d62a144c1825d19a239c47488c4c9437077c2b18c809b6727547498eb11366321c57a8cd51bd6326c63b8b1d19060eac7298bc51cf6322c6408db31c66158c5f4825d03be286c7388d3d17da03c46964e53830e38cc6458e7a93ab27547058c8b1cf5275675889d51ca6395473d8c8b135a26bc4d98c8714a230546da8d3b183e34c40ef856319013ad657d8eb90ac534c630a83ab1a7a2bec53a8ea1130621744658d3118a539567298e491c8a319c7498eb1135a26bc4d98bcb190e2c3457a8a51150629f460a8e7b1b6a322c69d8e9d183e266c72a8eb515d639e272ac1df18e228f453a88811ce22c9c6a88bcd1caa3abc4048ead193e1bd45904eb99a7a077a729cbcb19aa3a1664d8a51149e39546a14e939d26382c6458e7a9d273a4c0ef85631cf632046454e939d6226cc7498e851ca6260c30a83ab1d7239247228c67179629fc53e8d3d15f629d45428ab715722b7c7438a8314fa2cbc6c78c789d0f39b475580af14de3432729ce931d422bec7298e7a9d0b3a4c30a83ab1d7239247228c671d6226cc5e58e851cfa39ec5ab8c8b1d3a3204487856303be34f457d8a75150e2adc55c8e8717d22f947458e911baa3aac5ed8eb69d273ae475889d519aa326c63b8e931646320c5778e9717da243c5f48e7b191632042b181df1cfa2f140bb80a71d3234f458e83ab165e2b4c63c4e999cda35445ff89df1d3139f66438e7d15e93ae67588eb913aa323c0ef85631cf632046454ec19336322c74e8ebf1d5e3ab275fcbcd09f235445978b209d7b077c2b18c811915398669d8c811cc13aee6308920991f18541d589ad135e26cc5e58c8714a2305469e8afb14ea2a145438db51a76307c603ca7f14fa301c69e810118a629fc53e85a7191e091c5378d0c980f3aac0578a6f1a19362648789f3133636246ea4eb999aa326c5e58a7f14a2293c53e8d43194e343258acbcd09f235445978c789d5f29fc53e8eae98b731dc591890f190626bc57a8a51182a34ec6b78c1f164e2d5c4f9899b1aa237545818a2f15a13ac657a8e2119163ac47058c5b162a335430a83ab196a37fc7588af51c42322c7058c5b162a3ae47588af51c42322c7058c5b030e2bac6034eb993063ae458a8cd50c2a0eac7248e4515ea38846458e0b18ce2f2c6438951150629f473c8a7515d62a1455c8c7104ba34f46dd8cd101e2020c50d8c7917d2327c56c8109172e0c245d08da706ea33f275ccafb1a7a077c2b18c80962b2bd47108c8b1c16321c4a88b15193631dc6408b1d190636cc719856307562fa412e818703be286c6dd8d3d17da2bec53a8bc501e234b65698c7898b7316c66a8615075632d46ff8d2d18b6335457a8e21191629d457d8d3d03be158c6404c0795ea38846408c8a9a5b316c66a861507562bd47108c8b1c9239146338e9d121e321c7588c2113aa29fc5408a85150e31c46da8d3d1a5a31c469e8c8715ea2ae455b8a87150a316c66a8615075638846458e491c8a319c74e890f12a23ac45e5859b1b762d5c7438be914be2f947458dd517b63adc5f14d2d930605dc62b8bff14be144c6298be3012617fc6038d2c9d6f34d4585cc0d0d45316e5e58a7f14a2) (ReplayFast.packedGroup 6 0x2b8c6298c79098a1fc46774ae39a7a077c2b18c811cc2322c72d8e21119635445978af098b72a0453e8aaf1032378612c86eb18d231846e5872f1241310675d8cd5193630f45288a4f172e32ec6b486789d77335463b8b23121e37ac6418ebb177a31046458e331bc22d5464c4c4195ea36fc7108d3b135e26c472d8c410c16316a75dcc65192e38cc6458e7a988329fc53e8aaf188130566558c3d181e3052568c94510d22b42607caaf1846303c37582a51d75305666a8cab187a305469782590806304463b8b23113a37ac6418a7f14fa2b8c6328eab179a3a6c5e58d0c95c72abc5714e9b947233a45f4894515dd30566088cd518ee2c8c48786ab1bd6320c60a8cd11cc22bac4f58acf14363a6c6f080f916862d045f48d511cca2bba60acc1119aa31dc591890f190e2bd47108c21191638cc5678c571b6939565e68ce694532ab4749cb9d1bcd3b066358c789ca73a546294c6b9822335463b8b231bd62a0c53e8c6b18ca3a345f68ba51046347a6f0cc1119aa31dc591890f13d62b3c6ea4a4b9a7a321c4a88af501061fc46dd8cbf18f12b8e5cb8cbb001231141ba83029437304466a8c771646243c5678dd2957736d469d4e8d8c0e28444a28e8c9823335463b8deb178a34b46084cf999f2320a746cb651abd39f65408a7d1cfa29da608cbc51822335463b8b231d1a2aec5ff8d2719362c741d58a1b15c62f145578e8d19aa31dc6f58c9b0d2a07d46328a4b1b7e322c6f08e8d19aa31dc591890f1bd6320c64389511ca627546b889f31cb537867198d2f059e378461a8d4a943731e469e81df0ac632046458e7a95772b8c5e28cd519362c345408a7d1576304450d8abb178a3a3466a8c9b14a2293c7608a6d04b1286e69e81df0ac639846408e5b191627b46df8a1b147a34bc12c82cf14ee30d47494abb95c62f146088aba9617297c5f18b0b1a652aee66a8c7716463a346938bc50d56326c58e83ab15ea2aec1d18bc4957731e469e81df0ac639846408cd1191606fc3b08dbf1d0635ba525c9b1135e2bd469d8d6f1496396a64bc9eb13a92b8e5e28e8d19aa2b8c64b8d3d03be158c6408c8b1cf52b8e5e28e8d19aa30f45718cd519361bac6068c610d462c1455d4ae39d8234f40ef85631902322c73d4ec1955e326c58e83ab18ee2c8c5408a7d14ee20644d28b14992f31dc5918d271346326c58e83ab187a2a0c53e8b15192e31e267cc2a9045e39ca696cd2d1905378601b8ba51bc1325e6898c97193d316e5258d6e94373a345e28cd518ee2c8c4878deb1906275450d8c5a9a4f268c6934cd19cb627b472fce5f1cb53a365e28c111d1934b642488b91ce5304666a8c9b14a2293c5408a7d1a8629b46d08c4518222c146a54c098ec22fe274ace9f012605ac6008d2a9d1b321c4a88af51d1a38846dc8e5b177a3a52746cbc5190e254457a8dbb19aa1d847464e938862352a697ccd5193629445278a6c94370b5c6324c4186ea0c0c6588d069577344c2188aba9d2b1bcc64c4e7d9616344a752cc810ac6077c69e8afb14ea2adc55c89e49d0333dc3918c52987b30f44d889ad135e2bd45fa8bbd1d0239a464c8c5e9d0330f47408bbd1d4a39247228e7b1cfa3a546458e791c16319c75a8e9d1306243c6428c41187a3a047528e7b19163a5473c8e491c8a382c6338e7d1d6a260c6428e9d113a18541d58a1b11d633a42898a5f1a5e3842620cbff13d637545aa8c989c232b5c6298e10990b26cc702cc810ac6077c69e8afb14ea2adc7024e81987a3a945288a4f19aa326c63b8b231d0232145938e6d184629b412c4c859d02335464d8b1d075631dc591889d121e37ac6418c3d1d4a286c73d8c8b1902158c0ef8d3d1d2a38cc5678e9b19d233bc2628c5313c23a7c6428c2293c3243c7368b47168237546eb89e1148a38ec5684e95990e2bd412e8e709d03335463b8c3d135a26cc7528af517ea2f1462f8c8b1c1629445278e811a8a3a546208aba987b2bd47108c8718423a9461e8e791b6a254412e8dbb1d262ef464c4e63810a055c1848e749d2726dc4da8e68987b2bd46108c871b6a30f44f58e92987b2bd47108e93191639247228e0b18ce3a7448787f91b9e2d545de8c989d273a9452f8bff13723a4c57a8e211916382c75a8c3d130639247228c671d3a227430a83ab143632042b18d2f03be34f457d8c5314ea0a6c2898ab71572398c67b4e059572398a61ecea514be29fc53e8c3d02ce090472e80af14de343261ecaf51c423a9473e8e93030e39e46438c211b6a297c30a83ab196a37fc6458aaf14fa2ef4640856303be34f457d8a7517aa1bac6308303187a27bc64c4c3d97a626dc4da8c8b1c9239147058c671d3a04ec61e8c9895af18541d58b0d15ae314c7024e9f94fe2a040498e9e9a5f29fc54080930b4e33646048d2e9d1f27ac5ab8dd49847297c5408a7d18453a4e7498bbd190e254457a8e21184236ec6da89b5136e39a464c4e9399aa31dc591889d121e326c58e83ab1bd6320c7528a1b190e2bd45288a4f0b36097473d8bc51842350c6458db518e632047198563159e077c62b8d3d17fe297c749851319b2024c6294e9399ee33a42e48e929d4b3a944d889ad135e321c57a8db51a76396c7478d2d17fe321c75289ad1b6a34ec72d89ed15ea2fd462f8c8b1c9239147058c671d3a1aac72f8cd11366))))) (q (q (q (ReplayFast.packedGroup 6 0x322c74e8bbd1cf63ac472d8c8715ea1aac4d28eb11cb61aac55d8bff133a2ef473d8c23187a321c4a88af5136a26b4726800916b636ec64c89f11c9d26966da8c211cbe27c464c4e4d994e39344f88c9895773ac472d8c23187a321c57a8abb184236d472589a5133a316a758cc871a7639bc7584b3d9d46326259fcb3f167a354a55dcc87135a2aec6684c239846382c6458e7a9847308c6458e7a9847308c71089b31c9239146338deb1cf22a0c5ff89eb1d3a32144878dd51ba62d0c5a080f91cce3a925b6cb2316da2fb2611ce21135a26cc7248e4518ce37ac73c8a8317fe27ac5b08c871cf636d46458d3b1d6a3a744c1890f1846396c4cd8d891bd62a0c7108e491c8a319c73d8c8b1d3a321c4d68db51a76308c5408a7d1366396c4cd8ebf14ee303435186eb18c217fc6be8c3d17b639f4699843d155e2c147158aa49b1337546e98d89167e03e40838d5314663a92611ce491c8a319c6458e9d121e2ef45418e7917fe27ac6118a8317fe30f45ed8c0e984737545aa8c989c4339247228c6715ea38846458e9d121e321c6108a831cf22ffc4f58db5177a1fe46118dce992f2a145438d3295072a0c7058c8b1cf52a0e7248e4518ce2a0c4878c971c9239146338deb1cf22c747368bbd1682364c6428dd51cf627bc64c4d93991639ea541ce9d191639ea702cb55181530de5088c36963b2c74643895115ea38846108db91916325c6f58615075630f46438db51c0a21742898e5b14be3a547084e059bd639e47248e4518ce325c57a8c870c2a0eac65a8dff1c0a2abc44e8c3d150629f46c98e5b14be3a5456b8a85156e2ae46388d1117aa275c69e8ea5015e11bc63c85c918aa33dc5e58c9e95af297c6f58a8314fa2b5c14d8ce719ee2f342378bcb1ca22f8a58ec90f192e39247228c671bd639e44f58b1d1cda2d046ea8c85191639ea58ec90f192e39247228b1d18cd328665e8ca106052c7657a8e21191630846f58e790c2a0eac65a8c871bfe36d47028c56992f39247228c67192e3a746458e7a992f325c6f58c3d190e2bd40df8e7b19163ad44c18b1d135a3a0c7388db51a7630246f58ebc9813396c52f8c08963b37ac6458aaf0c2a0eac65a8c3d190e254453e8db9163a321c4a88db915ea30846da8bbd1d46326258ece5b14be37fc58e8bd504b2300465e4ebd8ec2301c75e4c2396aa326264bce491c8a319c64b8e9d191639ea686c8b91092279253fca7f14fa3432726cc8712a22bd472689d51b75325e3558deb1cf218541d58cb5187a321c57a8dff1cf6322c75a8983192e37ac30a83ab196a37fc5de8e7b155e322c6438c3d12a229f44d68db91846396c52f8b1d17aa09646008b00992f36d469d8c2113463afc64b8a5f1cba09646008b009617297c72e8c0d0d4617fc6be8b0b1a2610f45524c979cb627cc72f4b1d9bd629d457d8d3d03be158c6404c23990e25444d68db91d46326275fca8514ea3afa71dca111c75275653f8a7d1a1b1d846864e039422380a526cc83063e13fc5264ebb93de2d545814deb99aa37ac63b8ebb13aa30466418157010a39ca4eac9d51822335464d8a51149e308c5368258982327546088cd519362c741d58c3d15ea325c3c88513161a297c27e8eb914be3aec5ed8c1119aa31dc5918351113a243c6f58c8314fe29f473689e1168e2d046778d5f1bae2f2c5778bed17d22afc3638a4117c6319468280af17a629bc6834eb99d723882586cc11192e1e4466a8c9b163a0eac63b8b23161a2bd451e8e3303be322c69e8dbf1c4239b46938e83166631e46b7882318d620246538aca992f33546f58af518ee2c8c6418c111d762f6c64b8c151c42322c640856303be34f44ea8a5f1842326c58e83ab187a3a546d08c52992f38cc6458e7a93ab27545ff8ebb19aa31dc591890f1bd6320c73d8c8b1c6627ac64b8a1b18ca03e43988be893ab30444ea885d1cb634ec7548e6093ab3aec5ed8c1119aa31dc591890f1bd6320c64389511cf6322c7198c151b72396c4f989d51c1e31943638bec9d77304466a8c9b163a0eac61e8ebb17fe2b4442e87910a2639547298cd51d762ffc6088ad10f22326c58e83ab18ee2c8c64389511b7239847368d271d06158c5998d7103be34bc69e84591d81394e72d8a5f1d7231dc5918c3d15ea36fc7108e831ade2d6c0048c731979395666a8ebb17fe3044568851319362c741d58c3d1caa297c75c8c11187a3aec5688bff0a26335472a8a5f1ca62b3c3c88c77164622746f58c8315ea38844f08cef17962fe272acebb17fe3044568885d1cb634ec7308ea99b7e3aa45754eb99916320474a856318a63ae2729ccd519362c741d58b0d147a077c7298d3c9b43297c6088cd518ee2c8c44e8c9b190e29445278d431b6a368414d8e5517c52b4675d8aaf17fe304466a8c771646227464d8b1d075637ac6418af51a5e11641678ad11a5e0b3c557837506052b466328e8d15a22bbc5f68be91242169c7408bff1822335464d8b1d075631dc5918e6d15e22ccc2e78e469d0338846458c810ac6077c69e8a4b1d012bc644e88eb1a4e339c3918af0988336e472d4c15913a23ac4f08ce69d7730f46558c0f187a32ac75d8cd51bd6304460a8c77188231946978259150229f453b8bcd059e320c5688b23113a326c58e83ab15ea2abc62d8c35124226946a585a70b9e) (q (ReplayFast.packedGroup 6 0x2a1e5438a851a662c0253fcbb1030e29fc7194b0b9936396c58d8db10dbe396c64d8b1b1b62101c72d8c9b163636c45858aaf00952c2e5358a69059e206c6c68a6f15353a16598800d1d092a5e64e8ab9156e21a474689e49d0b2da43f88e8495370b0468549dd93ba2a6c67e4a7d829a3a3a53fcc9d121e2ae455b89eb14fd37fe5458a8514be1d5a6e4c9ff15d129c673b8bf4993b32747228ab9156e2b7c5388c669c032a842b94c9f93d20b0c7504c55955a24826cdcd9b18aa31fc64f4977962625da663cc7518ee15c2533cbf118562bfc70b8cb91b7939264ff8e491846396a722cc9d1c8a396c5338b1a9477306470c4afb92a230665de8c18993b327457d8d3d1476331c700498192fe25ec49b89811b9136ee5f88c2b1b7537066e084e09b87370c0574bd59b4e02f2712c9ff1c492f764d88bdd137529d660e8cc11479308e6db8daf15032a345f34d33980234ca70fc29f0452387a744ca111d1138d66a981d115112d3e5a78e349af317246bc4a91969e2a4257ccc1d15f1348e4e68c329d472edc6e74e5b9cb63a8c57d8d3d17e230ac6488d231c2d3ac65078d529cb718541d58cb51982396c2b18eb112f22a044bb8c2314ea1cec52f8cd912d606d46008c0d18c22f5253ac615075632d46ff8a74950318541d58cb51982158c5f98c8105a6302a53fce7516b237545818a7e9c6327a45aa87f91b9d2c1e6518d149c97392c6718c5f160e2bca72dcafb1a7a396c65c8e069b77385c648499b96aa39aa61ecb8114f12f565578bd50b7e351c20386df0095308e30a83ab196a37fc53a8a6914d6275670b8afe99ab1cec66c4cf38856218c6794d23997236f268ecd1d1a4615e463f4bc5997236f2646cb951919382650e8e0894ff007c4f24e7b9cf62482750cb511d4139e661d8be09adf288c50f8d0c9cf729cc6e64ea190ee2a2262ec229053e38a2570c435079638a269fcaaf080e012a538ca1d144229c469f89ff15c2299c62e4a558e521afc7144a9186f62a4452a498398fe346a751c615075632d475a8a7514d229ac6488e171d6233042b14e179c2e26046144eb59be6322c6408cc10ac53ac65fa8eb1135a32046458c5e9d63320464589ba98bb2a3462e4c4194be166c5804be194be09745808c73172a00245f04e5b935a32e472d4e079c0e2b32612cc25159936f65fa8e071b79396e6128cb2978f24dc5e34af596460a0c6668cd316d23192643ca131432355a6e2ca2d1b892b366de8af2951f373c548c6871ba1385e70b8c2892ef385c4bb4e01984a3802724ce4915222a3c5664e699cd230146438af51cb630146438951135a13ec6204e5b9b6a34ec61085d31cb539a66028c8715ea2fd47348eb11cb63ad47588ea31cb53ad675a8c050e52260c7508afb1a7a077c2b18c81191639ea75acdb518be322c75a89830d7e3082751cc051762321c57a8ea31b6a35bc61083cb1cf224945ad8009194e29fa734cc05190e2bd47348bc519aa326c6438af514a2293c7388a6d080627525e2cbc50e521afc6da8c209cd3321c4a88e5b1a7636d44d68db89d473ac45de8e7b1d463262705ca0f19c934ce23f8d32980b30147058c8b1cf537ae5078e0c980b30146438af51bd639ec5de8e691cf630146f58bbd14be308c61e8c8712a22bd45288a4f135a32644cd8e311b7539a66da8c21135e26c464c8e6914be308c61e8a51149e38c2734ce691ce138c65ca8b0118e638c40048a5f17fe308c61e8a8114fa32345f0843b1a9234ac5428a969bd739247228c671bd6321c57a8b0b1cf62ef46458eb51d3a3a544c1879119323a0c6f58b0b1cf6322c75a8e951306144c7088e491c8a1e446338e9d0c2a0eac65a8dff15ea321c6118c05187a29445278b9518e232a474f4c718f2e00246278c7118462e547248e4518ce3a7444e8deb0c2a0eac61e8b5b17b6398c7468c811d4a158c71181df17961fc469e8acb18f22f442014c719b6a350c6108c711a4e2e6a741ce711d0630846da89b5136e39a25e8cca3189d266e4db89b51cd1304e6098b5a961739247228c6716163a746458e7a9af323146bc4b0b980a30f4585800918e632f2585cc0514be2c2c44e8c23187a321c57a899b180a297c6f58e7b191618541d58cb51bfe2ef457a8c87161626d44db8bd1113a308c6028e491c8a319c6f58c3d16b62f6c7318e8d1d4a172467b8bcb17f12f467388e691931266e6da8c2111d63a0c7388b5b17b633a45e58bf8973731e469e4b0b9bd639ec6458eb513063a566028c3d1d2a00246398cbc9d2b30f452f8e95184624945288a4f1b9632ec2548b8516162e6c5428a6d1a953016602899b1bd63ac472d8bd10c2a0eac65a8dff1cf634c464581df0ac632024cdce491c8a319c4cd8eb11cb6321c57a86ab1cf62ef472f8bbd1cf63ac472d8ea31931397e6da8c211cbe27c464c499b9d3a322c73d4e118c2a0eac7084c059bd630144c18eb5191639ea602ce491c8a319c6028e9d191639ea602cc05184624944cd4c059bd63ac472d8af517ea301459e8c23124a269259ec9831d6a322c62f8ea31815266e6f58eb11cb6308c30a83ab196a321c57a8bf513363ac472d8bbd167a39ea4cdcdb518be322c75a89831bfe30844cd8ebf1bc206fc7418d6f172a1d846654de1955e308c61e8a8114fa2ffc6f08a76934b39247228c671cf6) (ReplayFast.packedGroup 6 0x347258dcb1b199238944ff8c651bf63062563c6f5165e334a664ce5b151a31b46648beb1ced264e4d989b91325385e4bb8e1705a607bc5634b779cd232046458bf513022c4c4bb82d303de2dda666cccd143e2bb25d5cbab14852a464f58a90978f28c45e34df1943237c259cc9a9167137a650c8de89bdf28646f74de5943237926f6c9a91bd9297652e8bc0964b285c4fd8b249b632c6c63b8db09cef31dc2b84e0599023812717c6c71c5d35ae52f8b00982709746094b4f93d62d3a608cc110cd128a63638a289c2b2c4c70a4ac39cd2182c3988ac3155609b431a8531103635ac65b8e76958739a45cc860b0e62311c5618a69185d39de28a8c9495871cc40f6819f0d1a2b0c64a4c478e6223d428a868d188e32525face7717e92b565318a6515a92a0663a8a811991326663a857117da31da663ccb3159a32046054cb3935a32046058cb296372c6c72dce691cb5293e5ac817115c930165ac8dd09d632cdc7584e69980a39a2528c4311a95264e6da8c20932f265c4c98d5299432abc6504e7399061cc43638e729537283c54d4c05980a2ec465e8a51149e31cc6a14e2f973a2ab47174e7f993627fc73f8cc69833326c6634e1998323862662cc9b13720a7c6624df5993618546628e411b5d332664d8cc89c8b37d47224a6d993629b26a1cc9b1a8535fe64d8d7e9b6b30646da4bbd977a32626a4cc9b1a91353664d8d4c9a97326c6a54d81993636026a2cc9b1a892bee57d8db89ad3326c6b44c75993631d2633cc671c8938260ab8ade9cc739147318c66982330440ab80851c112f8e50e8a211bf12a164d389a91aad37ae4b38dea9937326c6028bb11cd22a1452f8be3180632f266ec86114f12e9e5d38cdc9937326c72d8b1b1b622ae436f8a6a956f08e46e64a9b96ce0b0c1af8ce49d4327a47504a6b880e2abc535804a9b83370467e4a69973e2aac7174a6b94d629a4167881b1b1a29bc54d4ab99c8a306455c8ab71936396c6e48c67193a39d45858a71175e27b47388a3a94e339145de8ab9156e326c72d8dc918ce327473a8b0b14d629a464c8a71130230a44bb8c910c162a1a5d7ca6b14d22604614897705a63242738c8e90c1639c251dca3b14d629a449b8baf192127b660c8a6b14d21bcc1698c910c1639c470b4c9d9c8a2ef460c8bcb1616326c72d8dc918ce32741a88571147629ac53489ed177a2f2c72d8c9d0506326c2b88bf31902158c6608bc316ba2d7c64c8e1b0ec236bc57f8e85104631f25e1cbbd19362f2c5f98c810ac6396c5e18e4519362f2c72d8dc918ce312c5744bc399322f0c6ff8b6715d137fe7228b0b14e225dc64d8cc1196a2f2c72d8dc918ce32741a882830ae22ae455b8dff1b5e3a147468a9718fa2f946758be90c021d7465781591c3527b649b8c911c2e2ebc5388c8b193232045ae856319821bcc7388761104636bc63e8b6913da295469249ed95722adc434894513c929561618ae897872c2c53889771cb6326c2b88aff1b5e1d843ae8e1a95ff2ffc535897b14d229c46148aff161625dc6608bc314aa27b44cc8c9d0d56392a5e1c8cb1592090c5e18aaf153937fe5858a7112ee1d84543c75d1c352fce7228c9b1cb637246338bf31816312c5744b0b9c8a326c72d8dc918ce2fcc55c8ab714d629a45858bcb150e322c5388981185232446ff8e7518162ba4625cb5d193a0d4455c8ab716ce0b0c6928ced146a2fa45f28a2d131233926ffca871616322c5f98c0b14d629c44c08a6918523244474860b1c3536760c38cba950f29ac5348a871b3a02bc5578dff1896396c64d857114fe36bc52f8a8b14d229ac5438d9d015e2a14557852f1bfe359c298896b1902158c6608b0b193a31f45748bbb141e38345e9830302ce2c0253fce4514d2326c5358a871b3a02bc5578dff14be2a2c542852f15fe385c6b3853112d63504640856319822c2c5e58e5b1b92319c55c8ab714fe391460c8aaf193632042b18cc11796396c6e48c6716362f64699830300962f6c7318e331c3e30fc63e806f080e2a4a53fce75152e312c63e8c3f176232f2625c141161530fe60c8c9d113a2ae455b846f1d12349c5f28c2117d2388c6da4a87926e326c640856319822c2c5e58e5b193a0a0c2b88a871b5e30fc5ff8c4b14fe396c58d8c9b1902158c6608571150e36bc61f8bff189634cc5578b9f0b7e370a53fcc6d14fe14e463e4c3f99561cec61f4a7f86be2cc42378b6f19a5370e6e18dfe9897391449b8c9b1cb637246338b1b193a0a0c55c8ab71cea3a1463e8c4b151a36c2625ce4515722adc64d8e5b1b92319c73a8aaf126e2c6c64e857118da2d9c1af8e0b1b622f4c14982c11bfe312c66d4d33993634ca543ce45193632042b18cc11616396c6e48c6715722adc52f8a87161611c47228aaf14be326c640856319822c2c72d8dc918ce32744878ab9156e2a2c5428e7514fe2c044b58c73181a15342978c9717b624947198b5915ca2fa45f28e89074631f2543cbff150e11c45854a879cea2a1c7228ab9156e326c72d8dc918ce39d45ff89371902158c6608cb516162f2c64e83510506061c7198b5909420e8c6578c7d16622da40068cd307f62f945f481711d392a1e5438bdb124a38cc5ac8cb5179632741a88ab9156e12841d18caf18fa2da47448ceb17ca18045f44e9d8c0233aa699c3e91b61))) (q (ReplayFast.packedGroup 6 0x27946288a47149235a433c8a791c2d31464ff8a81075632d46608563198e38746378c51146225da53cc25d1975348e4ec89ff151a2d845aa8c869463385c0f782d31461272e4ff8a8d0c3e286450a89cb1a4531464f28b9913fe2a041d58cb51982158c12e8cbb12c631a46288b19196e29e412e8b51176e2f825a8cb5113fe2a3430f8a19142a30cc5d68b8294f330e453c8b75173a2df442a8d4a96eb258c65b89e514f6277472b8a9516e92df65be8b9f0d4e395c54f8ae694f333f464a8b9d0206352a4f2cd4f144228742ed857513c92e8e25c83e91cad316672d890f18b13606558867d12d606d46308b051b0221245d14a5b94b6295c53c4db99572084c5fa8a991c360a9c5af8b2b0eba28dc70a4dcd948e29246a14c5598aa36c2587cb0f165637da6f3cb7315ed2e8e5d184311bcd38962c68c551b612ab65d28aad0b9e38946f8cc451bbd380e6228ca7073a2a8c68549a999723072560ccfd15823482722cb231782319c5388e451352380c51349bb95720eac65a8cc10ac6320464589af137530de61b8df11b2d38e65cb8e389307358c5fd898298772ae41d58cb514ea30ea51acd25146a33b272dccab14e12f767348bdc94cf39a45334c239846396a53ace6914e93ad67348eb49c7b39a471e4db79b6e396a6c6ce691b1936be6d78e5a998339a46604d479cd2351a6cfce691b3d35067348d4098db31b472d4b719cd22dc26b3ce691acd32e67348cb8987731bc70e4a6b9566379a646cb230dbe36c2618c7f119d529c67348a711492291c55c83ab196a33042b18c8119162fd46a18c73198e292470b873b14be3362538ce6915720eac65a8a71186239a46468b0b15720eac65a8cc10ac632046458d5514d6300a618ca7518de38725bacb7518612b7e52e8818991b39a455c83ab196a2ffc5918bc11982158c6408c67172a32345e98c03155e330c5398adf18763734397839d103632dc6dc8a8d17a62c8c5e08c67096a0b0c56c860b19f936e672d8b231cee2f0463384b517462e7463682c315b130ee61d8008991b12d45918bc118ce323456c8b95155e330c6dc8a7315be2e7461d86830c1633f261dccc3155e2c8c622839d080e36c2539c26d1c7229cc1ce4c8d9cd22c8c70e8c6f172a2ae41d58cb51982158c5e08c67191a30ec61c8db10c9630b47348b2315720eac65a8cc10ac638746378c8d187236c461d8a2b0c962c8c5ca8bc118ce38242038dcd0012258c1a18da318a2312456a8d7e985b30b40c88cc31b9a00244b18da318a2312456a8b70986319e46188a6114ca2e32646ca8d1cd2396c5918ab9075632d45a98e77191a22046d78bff1982158c6408b67199e21a44728d05106636b47508c02999f2c8c5578b951782319c6678c2c991b2c8c5e08c67191a2e544b1834316322de452b8d7f14c2298c5ef4b7992c62c645ca8b7914c2298c5ef4c8d991a38245ad4b799cd2002433c8b2314f62ae41d58cb5178233042b18c8118ce2dc452d8b79171229e45598adf13aa300a5bcce6915720eac65a8cc10ac632045bc84a9180639a455c83ab196a33042b18be116ed2de67348b2314f600245b88a5b1b62296433c8b951782319c56f8ab314f22de47008963163234244b18d9916322f7c6ee8dda93ab39a42548ab9075632d4660856317c22dda700c96318a200246d182390c9638045734a719cd22ae41d58cb51982158c6408c03164629c436f8db094e339a472d8c7716462f0455c83ab196a33042b18c81191635546df8d3b17e22ffc5358b0b14e2275470e8ba91cd2396c55c83ab196a297c5ff8d3d1982158c5918bc11cee319c63b899113162abc5d78c431ad6310404982a5176236bc629804b15b614c44cd8d61181a35940998a5d1aea35dc40c852f13fa0a4c6ec89a9025a1c8c66f4ba9978e261c4c28a5f16aa27645b08d3d1cee319c5578baf188635ac6208ba901260a945d88daf18a6012c56d8531133635846068d65026611f46ca8a5d103214bc2df8293179a37646368c7919ae26a45b78af301f204b43918d731af233842e68dec975f06d46308b231a7e36c2538ce6915720eac65a8cc10ac632046458dbf1a7631dc16981ef178d2c2e7348ab9075632d466085631902322c70d4a6b9cd22ae41d58cb51982158c6408c8b1b7e34ec63b881d14d539d64c48bc6978b0f2c57949d59cd22ae41d58cb51982158c6408c8b1531315e14f8c569857024c6214bf19cd22fc46158bc513a9330e5918bc118ce02147044a8197d62a02721ce431cb52fae72d8beb1c852a3672d8b23151a39dc6364a259cd228944ff8c811502330a64ecafb15ee308440e88e916262f1a6e4c81d14d723a45e34ab99646391460c4c03981632cc5664e139b7e35b47098af69aab26bc4da8af29987330c2b14d4f8cd22f046334a239cd229d272bce571cb52a665fa897698ab2f9c5f58c749927324c5fa4da59cd22abc42484311bbe31146d28303153231524bcc97b12f2288c14f82291a9d2bce62f8af29bc7378c6aa4db996460fa46d84a6994de366c22e8d06985f0fa46234a8d96462a346d84c779cd22c8c7228c19075632d45ee8b12937726ec4c04bc19cb627fc721ce771c8636c24d4cab5185a319a50fca1f1d1a2c8c60c4a439cfe2bb650f8a2313c938965568157060533266b08c0d14ba1d5a68ec809051a) (q (ReplayFast.packedGroup 6 0x2b8654c8ae119ed2dc65b88a611a112dc66398b711a53295c52c8d2894d70bfc5354b1b9cb6243c6418c65149e2fa2587cab517d9319e5878c6695db2bb46334a439486319a739cd4f1ce5398e6a78e629adf35bc6334a4d9a9e29325b6cd4f16d933e66a78cf895b72b6c6334d2d9a9e34b25f6cd4f17d9309e6138c669ab3353c6ac4dab9a9e36aa500cd4f140135ee6a78d7a9b23353c6c84d5d9a9e3572641cd4f19052ce66a78b389ab7353c6ad4a279a9e289a6fccdf918cd31966a78c64989b01dc6264ddf973a2acc2188dde956f2e3c55b4c3196d230c267bcb5913e63752711c5c91c461e4467b4b178b3e2d9458b4df19be20e726fdcc671bf62c6c5f38c749933353c64c4c6798ce353e6a789a717c628946458dbf13fe2a341098d5516a2385470e8e57144a387470b8a19181632cc5e08c11059e263c5e9847f1c2e353c4d38be313fe2a341a88a1514262d746768bcb1a262c145284e579846395c1678a191762288450e8b5f010628dc5938c9d1815395e5e08cb31822263c36f87af1cad28665128c8b1aaa2d4470a8bc1196630446348cbb16b6286470d4b519a9e28946458d55134e2f8c6df89ff15020eac65a8cc10ac62d446dd8bc1196630445108b5b001231cc6b54b5196a22d7c5d18c9d1805385e70b8cb3144a322c0c38a989b7727fc54083ab196a33042b18e17192625da50eca251916386c510ce1719662894645825d1531385e4ff8a81075632d45128c8b1aaa385c70a8cc10ac607bc6014e17944a27fc54083ab196a33042b182d318052e8e59a89ff17462a3250cce1d18de353c4d38be316be32cc4ff8a81075632d46608563144a2a3430f8a19142a2e3c61c8c0b0f76385a659c9ff15020eac65a8cb314ea31bc70e4cb3996627fc54083ab196a33042b18a25144227bc6014a21944228746a78a25191636ec62e8e491a1a353c4d38be316b226046438e151c3a2aac6318bb118de27fc54083ab196a33042b18a251916263c1678ca31a462ccc4e08e2913961d8461c8b911a1136ee6a789a717c62d644ff8a8d121e37546a789a717c610fc7248bdb18c6321c6dd8e1d130238545ac89ff144a322c546890f0276373c5978e1d18de27fc54083ab196a33042b189d1039230e45578c631722353c4d38be316b227fc546890f139e10fc7248bdb190e36ec69e8e1d130238545128a810b7204ec50a8a171816348c584899116662f4c59d830312fa0b3c3b0803f19463452597ce291816348c58489c7165e26a45e981f5131e14c440d8c4517f6153453789ff15020eac69e8a8d162a0a4c5bd8d351b361b6c6834aab944a27fc546813b17a62c24605498f860618d4555898e98c7321c70e89811c2a28946458e13103a302a4c7c4071cad321e5b08d4f134e2f8c5ac89ff151a2cd44c38c869c6327347188bdb176232825d1c9f5165a321a4e6c9cd1ba9331e5cc812919f9269e4d38987198d269e6638b41134e38545d189ff15020eac65a8cc10ac63874637898f187132ce5128c8b17e9263e4ff8a8d0c3e286450a898d131d38565128c8b1b7e34ec4ff8a81075632d470a4ba3974632cc6318a251916331c4d48af313fe2a041d58e1d196a33042b18c0316822a344878bdb13ca381c4f789cd1cd532ce6598d69172633f464a8b9f1b7938565e38bdd1c2927364e68dd098c732cc6b48b93198e2ccc5d08c6319fa2b04690828d1012352415b8c7f157e346a659ccb31ad22e4c6638b33000a328c68a89ff15020eac65a8cc10ac628946018cc718a226a453389ef1652381a533c005198e27fc54083ab18a232cc3158a671a7a31e45988e3d007e25f44d48a2519162bcc5d68da7106235a45a08a8d0b72243c50a8a1713222cec5e7842b139e3924703879511023462628cc51198e2ccc6b48005194632cc5c984e11742358c01f8d1717622ca43418ba71cae1cfc6c28b4113fe2a041d58cb51982158c5128a8d121e2bf46378a750c96300c4f78ea31769358e5fd8d63130631fc2458d1e965300146348b9313ca2ada659ccb3144a322c7098cc7134e36fc69d8b271c5226dc5e389ff15020eac65a8cc10ac6289440e8c0298c72e846b48b931a422e9c6dec73f1cad32ce4c38cc69ad3331c4ff8a81075635a44d48cb313fe0b5c61180511ad22f2c66389a7144a322c6df8d3b15020eac54685b9142a285c6de897d18f22cc46318e289b7b331c69e8cb91b7a261c6dd4cb399662ca4595893718f234f45334cb3944a322c70949a993fe2a041d58b2f18f2387469e89a918dd35a66638d69130e24da6b4c129198e269c5128c8b16a22ca45938af31ad2299a663ccc716a232cc4ff8a81075632d46608563144a23a46014b51944a322c70d4d038b9e29aa703c9ff15020eac65a8cc1147a381a659ca25191635546df8d3b19662bcc4db8bc713fe2a041d58cb51982158c6638e13103a300a659ca251916331c7098a25191635546df8d3b13622f1c4ff8a81075632d46608563103a32ca4c7c98f1a05385e1a08d029ad32f2c69e8a25191636fc69d89ff15022a342dc8a15142e26dc5e381950c7226445e4897c998f182c6634c63936e10ac5e3835918c5331e5128c8b17ea331a691ca2513fe2a041d58cb518de302c6918a7498a319642c68e56998f2e644ff8a81075632d466085631c3a331c6378d231446) (ReplayFast.packedGroup 6 0xa4c55e8e1d15da2f6c6b78df5183239cc57c8bff15f6315c7198dbf1a7637ec5878b6316ca2a045068b3718152af673f8abd157e315469f82cf0a6231146b08c0d1a3a1a2453b8a6114ae29747168d8c98af37ec62b8add1c512bee57c8bff183239cc6fd8d6f1bea2bb46458e3316c22c6c56e8b0f15f62d945408bbd141a2cda50fcaf917fe30647398d6f1bea2bb45ed8a1f1916320471985631636330455a8b0f18fa1d7c5b68a0d1501287e70e8bdb15da35bc6fa8c191ce62be45ff8dfb143e330463e8b691bf6315c56e8e2896d338cc5b48b5d18152da670e87f116d2349454082c31815287e6378c1d147a315c56e8af2945328a46268af2947f11bc3f88c3b147e33c257cce1d18de30647398dfb1ade37d45768bdb183a2be460c8e731bf635bc6fa8a1f19322afc55e8c7517e22bb45ed8cc11ada322c5de8e3316ba27bc6718a8f139a290461d8de718f935b670e8c191ce637ec6b78df51ada2bb45ed8dbf1a76306c67b8d551c66302c4ce89f095f3158c51e8af9190239ac645829f04522bca6f3c14d045236d41498de71cea34724cec6bf0e522bca4f8c9f1133a2c8c16981ef1329306e60c8e731bf635bc6fa8c75183628a46268af2983728dc6608c191ce637ec6b78df5143e326463a8bf11ada2afc55e8ab317b62bdc54c8c1b18fa11bc3f88a3919e22ec43918cad1591306e1498c1b10462ff46874d6d9ce635bc6b68e1d1bea144c6fd84fd12be317c6fd895f09fa0b3c66c8a8116ce33941618bbc99b337d442e8cd91531317e5648cc10ac632045408b6719ca0b0c6054d6d946e34fc62a4cd99802297c0498cd8985730046154d6f9ade34b460c4a4382e2290a679ccb518fa32bc2378cf295ef36fc57b8d6d135a317a4d8c9b1136e38a24cac995178d2cfe5488b1097b32ffc5278b5913d62d9c5ec8df3183231d44cb8bf1139a283464d8b3f1c51334e6698b2b1c25374e59881b116de334a6e4ce19136226bc6e44dd59baa374c5a18b4101f22fc405a8d5113c6326a5adcc1116b5296652c8a5719b1351668a8d44996330c467e8683188a32c462a4c9f90d22fc2637cc6f1c3928a60758a2897df101c31a4d5f941e2dac3038c9a9453287c0418bf110d2330a521c01f17e12be65ae8b5915f1311e55787951862311c64a8a4309c210c45144c3187d23152711c6c70e6233d24dcc9b91832293462b4cb187d22abc1814e2d821a38b46588cda946f1b7c62a4aed9822055c0428aed183127461af8e0a984b2d8451e8c249ceb31546228a858dbe34fa4cbcdfb1636007c5874ddf98aa377c28a8cf4966f2cdc4f482c316ba2c244cb8ce5150a39d2601c9d1180532366468a3693e72fd44f94ae197ea2b82661ccc31c4538c65fa8e30939b2fd44e64c3b987630c255ccab91abe2f6c00f8a73147930165fa8c04989b31346014a35987628d25a7cbf5169d25f64be8bee958f31dc5634a85950a300a527cbf5149d315e5fa8c569d633ac46014997932e300a744ce891805382e7058c0295372a6c6014deb9bd6300a585cb0b193d29f65fa8a7c9d432c2c750499b97ea266a548cbf5152133ce6618cf299c72fd475d4e6b97ea39aa71dce3b18053a367468c029cdb39b46014d279a4e300a747cbf51d1d3a467488c0299cb33946014d519aa2300a63ccc7917dd2b965fa8ae496072fd45814d579aae300a64dcd5f1805354e6a98c0295bb2fd456e4a8996162a2251cccc3147134de63b8d3696132c2c5844d4f9a9e326c0b24dd797ea375a6eacbf51ba9374e5fa8dd29a4b30ec6924dd197ea37426e7cbf51b9d334e63b8cd299e3330c6784cef998633ba60bcc77182d33b661d8cec99d730ec6754b239646338a734cd4f1cd21e6a59fcbf518062ffc4e489c51ba637540838b3e93bb1e5c3418d091716277258bcc0317b22c6c587801f162d35361368d4c941732d456483ab0a2637d25a2cb43168a282a6cacc7716862d046694d3d8ec236ba57cca3d15f12fbe69e8bee959b2f4c6504bf197e239da71acd7b0cae3402505cc031616282c5038e3499732c2c6018b351ab6357459c8d5719722a2450081d11416354a65cca0714012a3e5fa8a8e97df2fbc65c8acd183a31ba62ec4ff1bf12b6e608830294e3319473b4cf797ea125c67b4e7f9cfe2a025f8cc8313eb2c3c5f44c2593ea3092702c407155e0e7436387311a9130ee1a88c02998722746014a6d8b72300a63bc28318052fd64878c02961704ec6014c8d8426300a591c6ab180534565308a631a292d2659c8b489807300c1678b23191a34fc6d84c0395720eac65a8cc10ac632046018b0b19162fd46008c7714da330c61d8ab9075632d466085631902300c4f789d91c3a38145b08b0b19162fd45f88d3d1802328c5918e7714e236bc56d8c5d1cd611f46ca808f1462297c6158c530a26336452c8d8d14c2298c72d8ce919ce2f2c3918d151732391263bcc411461396e23e81331cb629c463b8a5299872c2c55c83ab196a33042b18c8119162fd46348cc314f228c46014b0b95720eac65a8cc10ac632045858c03191636fc69d89bb18ee23a440e8bc699ab297c66a4a6d9492291c5364bc59ad628c267aca431501274648782130fda375c4e88cf497ab2f546874a3798d238f465d8bb1146d29e65ca8a78946328c44bb49f396b227cc67b89cd1789)))) (q (q (ReplayFast.packedGroup 6 0x31a45ff89f3181632042b18cc1177a28dc5578bb915da37ec4cb8e33156e2c445a989b516b62e544408a731bea33d45f48c9f155a239461d8c7c936b27cc5de89b5153226c45518af695bf2b7c68349f393e632042b18cc1177237ec54082c316ba2d9c62a8bcb146e2bb454282cf103631a45378e0b17fe2c2c4c989e9162238f46878ab7131226144c382931c66339463e8b61149e283465c89f713f62cc469b4e0b903629bc5dc8dfb15020b0c5b38bcb146e382c5dd8d0e93e72ee46fd8a8105862d9c62a8bcb146e2a1440d8a6f13e6315454282cf1802328c6308531191636fc69d89b513622ee46fd8a81179628dc5578aed13262f1c16988e915322bdc52f8bab14b2351418e8b7f187927ce5ff8e0b1776343a4cbcbb91bf638dc54c8c19132e27ca5e5cbcb14062a025e5ce1d179628dc5dc8dfb18aa2a045b38b1b17fe34946058bbd19022a142b182cf198231a465a8caf1c3a34946058c810ac6330465a8bbd16362ffc5408bcb177237ec7468d9516362ffc5dc8dfb1d1a349462a8a850a622ef45768e37174a32626cacc7d08de259c6ca8df319a631d44948c9f173a2fc2657cdf509421d841d18caf18fa259c6338cd318ea0fec6238bf11c821804719817119d52e965d28d029a4b2c6c5ff8bb91bf62a045b38bcb16ba0b0c54d8d251bd627e46378b1b17fe2ee46fd8a8116ce0b0c705872b1bd62d745e58d25146a33b45078a37155e307425083a318fa31e46608eb5195e158c60c8c750dda320c5f88c3917d2007c55c8b8f14e927e66fa8c9f18ea27e44fd8eb5137a32d463e8991104615e46fb8caf0cee29b469c4b1b979628dc5dc8b1b1c3a2a0462a8bcb17722bb46fd8a85059e31a45758a7d177237ec5408b6716ba0b0c6928a35128a2fc471b8c7494fb302c71b8c1918ea29f45ac8b5317b929f664f8c810ac6330465a8bcb15d62ee46fd8b6715da34946758a0514fa2ee45768dfb149e23945ee4a7d97e2326c3af80b518fa208c2bc8a7d195e38cc37689ae963737d4250876107462c6c63a8c6718fa33042b18c81191638da58dcaaf15da311c58d8e7719062ee46fd8a8116ce31545578aed0586264c51a8d2517e22fa451688f519ca0e744c48e2696372c6c0048c4506052c6e70e8e77177237ec5408c0b177a32042b18cc1196a31f46578e411c662c6c4cb8b0f1d122f62720ce77188e39045dc8dfb15022d9c5578aed15b60b3c6d28bb915da37ec5c78d9d19762ec46dc4da596221bb46768ceb1412334c5178c991b4a2e146ce8a991c361d745958c8c988f2ee46fd8b5d16be2ef457b4bdd9c6626be55b8b10993f2ee46fd8945193d2bae5dc8dfb16ce2bb46458bbd16ba0b0c5858d25162210fc55b8e32973b30ec3008cae97732bb46378e1d17722e747198c0b1502315457589af17ba322c53a8c471bea389429c8c7d1ba62f344fb875f19322acc74985311509389662a8e25150a206c65b8c95154e329a6e9cdbf1a762f2c3058dd31c2620745e34b9d973a389462a8aed172e33f43058bf719ea2acc6d98c47150a101c1678e7b180231a46c5843b1976310c67d4adf90162b7a6d9ccfd1c4a2e5c5768bff155e36cc298881b18aa29bc65b8b9d19b62e5c62a83e9155e29ac1818cf51036145465b8cfe99b733fc5538cda973b2bb467e8aaf1b660b3c6348c45173a38e46a44cfd9c4a2bb45cb8cfd18aa1a0c6228a84988f2a047128aed18aa11c45578c471c06377a5dccbb908e22ee46188aaf15da31545408c471bbe2a84622839c993b32746108980977330c45dc8df5149a322c5de8c8113de2d542b18a8f19822edc6f88c55080e34fc167897f1b0a2cfc5888bff039230bc6da860b0a7231f46938c9c9b0b360c6c28b930c962b546248d8c9be329346458c810ac633046fa893718aa2a041608ca7179614e463e84071be1329e62a8c311a1602f46538c611c09331604f8bfe949b37d471b8c1918ea29344dc8bff198a26e45ff8e371832293463a8c31189a08a44758af71cda2e645a38b411c76375c5f88c99148a38bc5e58cee998b2bcc6628a2b17e2357c5404a2b97fe30645268aed145611246618e7f1bae2f2c5ce8b4b196126e671b8c19149a31d44f589b915e608a46ea4ac5902a2b144d588b694d30e8c27c8a68954736fc69d86910eba2f1a5fbcb971c7214545fb4eb3930a354a67ecc55192a33f428a8b9d19e9389e71e82ce96df22bc579499393d22d740c0899299a72dbc6694bf797ee33fa53eca4d14fa389a6f8cdd318622bb45e689f70ebe32645598b9d1be130be62a8e2515da2abc6178cf5173a3acc34184e1188a329c53586351546341a759cc95154e2a8431a8531103629ac7594d278452349a59fcb3f1c6525ee60e8c6e9c5326bc6608562935f26d46408c8a936b26d44d78e2892ff25fc4bd8e3c97bb26c46408c8a96272f745894aed97b62bb46b78af91c4637ec6788aed143e38cc6b78df516b233dc4f58a8f013e2be45408993185533c65408df513ee27ec6788b67190238cc2b18b59198231f43f88c1714123492678cc8b1be530ae5de8e3693270b0c5444cf7943e32042b18a37198232d46b78df517b62bb47198cf715f227dc4fc8bff0526315454282cf103629bc4c989771856282c6788bcb0ca2341c22e8cae943f2be46458df295f32be450f8a37155e) (q (ReplayFast.packedGroup 6 0x38646608e6312f628f459a89d1140e32d456649d19bd6309c4e84b6b950a28c65388e191b8a33042b18c81191638dc731897b147a2cd46ad8a3116d62f4c5038b99176232825ccc60b17a62e646718c651c762b0c7178d4e98cb2f4c6328c8315862fa25b5cdeb13a231e45b58cbf198e2fb42c68db0946328c45388d5b19822cd4731897b147a35ec5e9860b15622ec46b58b1f16e12ac65588cc10ac6338c4cd8c6d17e213fc5088db69af738646bd8dc514e22e646608563166a398c4bd8a3d184a182c5588c9315322ec45e28c73180227746a34a9993de27645aa8b09178e26846718daa98cb39dc508c59b1941356e70c8b3512ee0b4c0f78bc693a327bc5aa8b0913a136ae6d58d5b1422378a538ccc10ac632046458dbf166a372457b4d7b9b8a386466085631902322c59a8e63146225ec51e89ef16aa35ec5388c6515322c1c57b8daf1b6227a45e98a07196a33042b18bef059e31146308ca3180237f46948b911a8630e45318a911a7a2e0a4f4cb0913d22f1a6d7cd7b150932d65388b350b3632d46d78e3b1bf12a6654c8b349af7371470c8cc10ac632046458e63146225ec51e8b35184a35ec5fa8a989af738646608b351cc625ec51e89ef16aa35ec6e28cc1166a398c4bd8a3d184a23a457b8b99177e182c71a89ef13b226845aa8ea1151228046ac898703a237946a98d9713ce2d344e94d7b978e2c242368d7b0cae34025facbf515ee33042b18c81191627bc5248dcf0ff2041c57989a31d61373e5e9860b173227bc5aa8dcf17622dc43cb8b19188a38bc6a6863496e32e645b84cc78c16331c1498bd496e32dc468486831d4d29264f78b55161227a45e34a999c3225dc54c81ef178d371670c8cc10ac62cd47318a3112f628f44f78b55184a2ffc64d89771b8a2bdc52489911982158c6408c8b1b8a2bdc5ff8e3713de2d544cf8bff13de27645cc860b14be281452381071d65297e52f8bff13de2d544ec8a89130a33140e88dcf1aa62ec44f38b0112d6004458c8d151a12359c5c48b8714b5267e6328db10dbe38c46508af31762267c5968d5093232f1c2368991161226345e98a071412281462e8bd315ee33042b18c81191638dc4f78b5513b22e6452387f906f603e40838af31872354c4e189c71392266c6ab8def17ae38a46f44bd7967206741cf837d1aba2f5c27f8b2518ee3332592cc79164a31ec5b9897d14da2f224bec03f12f931765388c5c948f2f4c4f78b551b9e2ec46504c5d99422ec42cd8cb5133631746d74dc5903a23a45e34a499c322cd46608e6312f628f44f78b55184a2efc5248bbf1c6a2ffc4f78b5513b22a244c28cc503a237446a98dab1b8929265e38b091af6195c6804d519aa2266a64dc1ef05a62f1a613cc7916d632fc6134a9985a62a626adca0117d6356a4d9c9b3138a356c5b58c9a946328c45248a4719aa35fc33e4a319982158c59a8c93146135465ff89ef16aa27646718dcf1aa233140838a2f1512354c6ad8a051b8d2dbe3f68b6e9bfb34a46fe8d40960f2c1c71b89eb16ae31647478b0315e63a446268ca5144e15ea583cc5916dd25de6608563192625da5b9ccc702522dcc583800495632ac45cf8b990c1619646e04e639cc633042b18c8119162e8475d8c93182628c275dcdbf1b922bda609ca5f182527464e88bc697eb23a45fa4dc18b7e37025fac81d178d37266e48c9c98df20744748bc6996b32d46378bf51762097475d8a2292fb27cc4be4de39626378a53accb514ea31ba4cdc99b1c3939e673c8c6e93b72c4c4ed4c79977a31e2660ccb51981302e6058e1c978f2c4c7148bc6987330e46374def9c5237ba6f2ce291bc926fe5898e29137d2cd665a8e1d1982158c6408c0a9743387465a8cc10ac632046054e779cee36ba57bccb51982158c57b8c811915331e5d08cc693d327a44d08b35168a2742542cc651c8538a665a8e2896272c4c65accb5177b0eac4f9ce1d13e62ef4542881b14de0b3c6348c01132e302c6408563198231545e58a37155e2bb46558a791c3a32ac52f89f3177a38dc60c8a8518ea265c6058c810ac633045dc8dfb15022d9c5578aed14522d7c6fa8a7b1c66341c5dd829318fa0a9c5958af5158e0fec5798bf102e2300a53ccaf714f238cc6448d0b1a1e31046508a0b08ba0a4c6fa8bb119e631f46938af29a0f3874542881b14de14c44cb89f3181632042b18cc1150231545e58a37155e2ee46fd8d0714d2202c63e8cc912ce0a9c5958bcd15e929ee1678c69180214c453d8d9d030e2e046958cdd1b9532ae70e89f3177a38dc63a8c0b177237ec54c8cab1486387460c8c83150a0b3c6348c75132e27cc6058c810ac6330451b8aaf17722bb46fd8ab716b62e54588888114e62d4c6fa8cf517d2327c42e8aad147e31f2521ce3314862b82655c9971956315420389f3177a38dc5428c451b9a15340f68d7d103629bc1678d871b0631d45e58a37155e2ee45768dfb15ee28a46448d0b1a1e37d4554845d1c7e2b145524a85950a31524cbc9f3177a38dc70e8c55150a0b3c6348c0117fe27cc5de8c0b15da30644cb89b91c3a27cc6058c810ac633045578a371796315454285311ac2303440d8a6f14be2b7c1498c7d17762ee46fd82a716562bd45e6852f191229724dccaf714f238cc62089b91be9265e70e8c19190631d462a8a85059e) (ReplayFast.packedGroup 4 0x302c70c8c0517b610fc6418e77188231bc57b4c059936302c50089ef16c2398c5ae8cc10ac6266c60289cd176226146408e6919162bcc6508add1c8634b461149a197fe2a6c4d08dab1902390c6c88ce312f2322c5b78c2315ee34b4620cc410b3632840088d810dbe367a64dcc0b1c32326c4bb4beb9c862fac64189cc94033304500897b147a3a846058e631cb22e5412e8c13197a304400882c31bd62c646278c789cb333042b18e591816372457b4ea19982158c72c8c0b1cc63a841618c111826372457b4ea197fe302c70c8cc10ac631bc7508e7915ed28064bb8c0b1c3207bc1698bc69cd31b7c3d78e68981733042b18c811815320e00f817119052fae7318beb1402390c58b89be990727d46414c119822390a731ccc10ac6398c6128b351ab62f6c53a899b1902322c5428b5513de37444e689d915e638dc4e189c1138a283c5aa89ef1ba227645a78ae5198a3ac44888a89140e355c59c8e29186d2ce659c8d5c998b27646628107140a2a22507cbff141e3ac46f189db1b5226cc5a4850d140e2c245d98a88969326cc4e0850d169126164f78b5513b22ffc662810715122614502ca051aa52a165428cc10ac629d46ad8bdb166a2d544f78c81191627344cd8af30452308c67c8e4294eb398c53a4d5b9ab62dac5188a711b8a))) (q (ReplayFast.packedGroup 2 0x2c241618c8119162f4c64d899b139a2ec45798229184632846968e4295ef386460589a1178e207457b8a011982158c73189ef16ba2c241618c8119162f4c64d8e3115e62b746118c411a5a390a4d0cc9b181628044f78b6113b2398c66085631342302c50089ef1cc62d746028a9b17d530167318a011936) (q (ReplayFast.packedGroup 1 0x3864660856313422f1c58482c31902322c6df8af717fe2f4c5ed843f02e2308c6d58c41134632725e9ce191982158c7318c0b140227bc5ae89a1178e) (ReplayFast.packedGroup 0 0x326c6058a0113de2d847318b5d13b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000012200040181045000010000010440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000012200040181045000010000010440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b56 : plus l z d 56 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j20.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b104 : plus l z d 104 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  exact peel_all [9,34,58,66,102,106,112,136,156,158,162,168,175,176,186,201,205,208,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b56,b68,b78,b79,b81,b84,b87,b88,b93,b100,b102,b104,b117,b120,b121]) rfl
