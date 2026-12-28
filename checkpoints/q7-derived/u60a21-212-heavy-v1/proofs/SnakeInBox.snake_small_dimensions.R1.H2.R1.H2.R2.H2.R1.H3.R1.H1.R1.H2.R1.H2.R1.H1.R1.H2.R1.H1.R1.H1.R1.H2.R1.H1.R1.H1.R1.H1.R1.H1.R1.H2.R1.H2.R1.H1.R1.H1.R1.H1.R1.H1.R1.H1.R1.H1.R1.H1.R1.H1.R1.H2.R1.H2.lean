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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 44531361898505)) (leaf 4587977)) (.fork (leaf 1129066605497276867736515969096) (leaf 4424141))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 54843921)) (leaf 85218258313243)) (.fork (leaf 141303956250817) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 827006209981051255601953849414)) (leaf 51944013910)) (.fork (leaf 1247920940039705221736103870584) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 70925010280529) (leaf 4506063)) (.fork (leaf 1059748007188411278803332268172) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4358445)) (leaf 56171187)) (.fork (leaf 124802288099427) (leaf 4571545))) (.fork (.fork (.fork (leaf 54696447) (leaf 70926889590881)) (leaf 139104127393965)) (.fork (leaf 55073325) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 68726792429613)) (leaf 103915996995637)) (.fork (leaf 127007083520135) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 52617515) (leaf 58384727)) (.fork (leaf 615) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 20 false (by decide)),(endC h 42 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 438945358537)) (leaf 134705812644067)) (.fork (leaf 4473317) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 141303419248833)) (leaf 69827243728959)) (.fork (leaf 132506789388457) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1049843277800703140339202981928)) (leaf 140200686117039)) (.fork (leaf 57105189) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 123705863905425)) (.fork (leaf 1129071441495703231432567619656) (leaf 2698708711537573147103288501221146424141955106))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 127005338443943)) (leaf 35737953542169)) (.fork (leaf 106113677861009) (leaf 55990941))) (.fork (.fork (.fork (leaf 4309357) (leaf 56924943)) (leaf 55433817)) (.fork (leaf 101716973494325) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 643)) (leaf 841863303177095435342177665044)) (.fork (leaf 4325697) (leaf 96218744414351))) (.fork (.fork (leaf 53017886822) (leaf 26941189365777)) (.fork (leaf 4301323) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 846815668756377456688769843222)) (leaf 137997233119347)) (.fork (leaf 54663675) (leaf 52074687))) (.fork (.fork (.fork (leaf 475054334761) (leaf 414246281987)) (leaf 402299445987)) (.fork (leaf 100617059360903) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4522395)) (leaf 822024830477183337389646970892)) (.fork (leaf 688339998553290462583100424198) (leaf 70925010083873))) (.fork (.fork (leaf 4571523) (leaf 15976151900248694787)) (.fork (leaf 35737953558581) (leaf 4260151))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 67627817787491)) (leaf 4587989)) (.fork (leaf 4334095) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 42145980485) (leaf 30239724199943)) (leaf 4301323)) (.fork (leaf 841863304062539150880236142612) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 58039191)) (leaf 56892171)) (.fork (leaf 53332555767837) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 35738356211743) (leaf 5021748)) (.fork (leaf 44533509398537) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(monoC false 28 10 (by decide))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(incC false 20 40 6 (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4211019)) (leaf 35736342749201)) (.fork (leaf 851768033450251791294590943256) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4260113)) (leaf 1138976170883411369896696709196)) (.fork (leaf 861672762837928402911926845516) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 53025075)) (leaf 101717107974313)) (.fork (leaf 443643552467) (leaf 58384657))) (.fork (.fork (leaf 4571585) (leaf 56859399)) (.fork (leaf 72019286728707) (leaf 119311441666247))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 891386950410702958152473182248)) (leaf 4325661)) (.fork (leaf 4440475) (leaf 57826173))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 50042823)) (leaf 1064700371882249584611865968782)) (.fork (leaf 136905372803273) (leaf 52058301)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4465183)) (leaf 452368769771)) (.fork (leaf 52212482138) (leaf 440556167885))) (.fork (.fork (leaf 397735486167) (leaf 4235779)) (.fork (leaf 53778831) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC false 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 140204444672215)) (leaf 464718308107)) (.fork (leaf 876496006111077417330701516834) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 402433680099) (leaf 58384705)) (leaf 136901614280857)) (.fork (leaf 1188499817268455153417153937504) (leaf 52238547)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4563499)) (leaf 436126442177)) (.fork (leaf 4276565) (leaf 4522489))) (.fork (.fork (leaf 53926305) (leaf 476799378221)) (.fork (leaf 52883652708) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 42334217674757)) (leaf 1143928535060736335292688089166)) (.fork (leaf 113811198697607) (leaf 133))) (.fork (.fork (.fork (leaf 51809779796) (leaf 871577492225609516479219892256)) (leaf 46440415236)) (.fork (leaf 4424105) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 46173003905)) (leaf 52231030431771)) (.fork (leaf 48731943) (leaf 57252663))) (.fork (.fork (leaf 18143082831881) (leaf 50735906884)) (.fork (leaf 39033266823171) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC false 29 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC false 10 4 (by decide)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (missingC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4374835)) (leaf 34638307680279)) (.fork (leaf 53205321) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 53598585) (leaf 51129505521691)) (leaf 455590388467)) (.fork (leaf 53959077) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 125908377215173)) (leaf 4407799)) (.fork (leaf 35737416622125) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4538755)) (.fork (leaf 792339658304644129070137081888) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 53332287348821)) (leaf 4530727)) (.fork (leaf 4530727) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 4407779)) (leaf 435857973953)) (.fork (leaf 47797941) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 57629541)) (leaf 4596271)) (.fork (leaf 47834326425623) (leaf 132506789404873))) (.fork (.fork (leaf 17043571204103) (leaf 681)) (.fork (leaf 4407703) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53286355050)) (leaf 98)) (.fork (leaf 1252872095844639916863203786938) (leaf 4276579))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 112713163448397)) (leaf 473980461859)) (.fork (leaf 70927023611969) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 990414902064898750246649167888)) (leaf 123709622509769)) (.fork (leaf 53332689936415) (leaf 4276531))) (.fork (.fork (leaf 17044108140551) (leaf 85221614641283)) (.fork (leaf 397601252055) (leaf 4489647))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16084304263614980227)) (leaf 4407783)) (.fork (leaf 53795217) (leaf 51140685))) (.fork (.fork (.fork (leaf 395990442709) (leaf 4243805)) (leaf 4309293)) (.fork (leaf 49527799858) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4260223)) (leaf 55056939)) (.fork (leaf 4456905) (leaf 54319569))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 48142047)) (.fork (leaf 4407759) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC false 9 18 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(monoC false 23 8 (by decide))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC false 7 1 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 58384671)) (leaf 123710025179351)) (.fork (leaf 4227437) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 56679153) (leaf 931005867666333557036501762104)) (leaf 136903762026697)) (.fork (leaf 56908557) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 57219891)) (leaf 53942691)) (.fork (leaf 58022805) (leaf 4440549))) (.fork (.fork (leaf 134702591025205) (leaf 55024167)) (.fork (leaf 51138609226) (leaf 4260111))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 649)) (leaf 58384685)) (.fork (leaf 127008828317795) (leaf 431025546033))) (.fork (.fork (leaf 70927023808577) (leaf 123709622067353)) (.fork (leaf 35738356211759) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 464584073995)) (leaf 18144022437905)) (.fork (leaf 437334549187) (leaf 400420168417))) (.fork (.fork (leaf 123709622493337) (leaf 1005262323854377006304043515926)) (.fork (leaf 68725718556749) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (missingC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC false 31 63 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 443375084243)) (leaf 132507192058031)) (.fork (leaf 56548065) (leaf 61028197523471))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 137997098901595)) (leaf 56138415)) (.fork (leaf 423508435741) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 123708011454617)) (leaf 454248047345)) (.fork (leaf 58384725) (leaf 451160662759))) (.fork (.fork (leaf 4407775) (leaf 1242968575382764907674482425974)) (.fork (leaf 69827243729007) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4555237)) (leaf 45501833335)) (.fork (leaf 70927023349823) (leaf 4227345))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 136904835899561)) (leaf 14844816416771)) (.fork (leaf 50026437) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 106115557138605)) (leaf 4596271)) (.fork (leaf 52232641437767) (leaf 53328528777233))) (.fork (.fork (leaf 57056031) (leaf 742796666782183246296282071052)) (.fork (leaf 434515632827) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4489713)) (leaf 53332690001951)) (.fork (leaf 623) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 119311441666201)) (leaf 53152120936)) (.fork (leaf 655) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 72018481422339)) (leaf 931005867666333555936184696888)) (.fork (leaf 66526426865689) (leaf 463107498759))) (.fork (.fork (leaf 122) (leaf 68725718491165)) (.fork (leaf 56531679) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4366867)) (leaf 1138976170883411369896697167948)) (.fork (leaf 68725718556701) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4456857) (leaf 4276581)) (leaf 41877512257)) (.fork (leaf 593) (leaf 48715557)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53762445)) (leaf 4325755)) (.fork (leaf 408071512821) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 135805190037703) (leaf 460288582399)) (.fork (leaf 54494462076) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 51 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC false 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC false 16 33 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4522453)) (leaf 48934106603603)) (.fork (leaf 58384665) (leaf 56711925))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 633)) (leaf 140204444672231)) (.fork (leaf 11545476112387) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 1109271653573455062323789299776)) (leaf 4456879)) (.fork (leaf 50601672770) (leaf 470624609051))) (.fork (.fork (leaf 52228882915343) (leaf 55827081)) (.fork (leaf 437603017411) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 141304224686305)) (leaf 127008023060679)) (.fork (leaf 132506789404841) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 473711993635)) (leaf 72018749874179)) (.fork (leaf 47830836371463) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 4211031)) (leaf 1109271653573455062324326301760)) (.fork (leaf 136904298930329) (leaf 56335047))) (.fork (.fork (leaf 4424097) (leaf 53002939)) (.fork (leaf 5014110) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 792320313167227029817276104736)) (leaf 57088803)) (.fork (leaf 4227457) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1188490447982663666200514658400)) (leaf 470758843163)) (.fork (leaf 101716972740661) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 48158433)) (leaf 4456927)) (.fork (leaf 403507553001) (leaf 4243757))) (.fork (.fork (leaf 4506083) (leaf 57731139264581)) (.fork (leaf 940910596906454227163330347068) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 136904835915945)) (leaf 4260161)) (.fork (leaf 99515801968661) (leaf 39192829977))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4555257)) (leaf 35737416605713)) (.fork (leaf 871577492225609516479488393248) (leaf 906244044492249402425136169006)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4506057)) (leaf 599)) (.fork (leaf 95117218521101) (leaf 4538829))) (.fork (.fork (leaf 67626206978075) (leaf 53957525620)) (.fork (leaf 57645927) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC false 13 27 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (missingC h 57 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 76424849481731)) (leaf 54876693)) (.fork (leaf 792339658304644129070137147440) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1158785629363652716749034913876)) (leaf 671)) (.fork (leaf 405386830573) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 4407755)) (leaf 67627683438675)) (.fork (leaf 95115071037453) (leaf 58384765))) (.fork (.fork (leaf 139104664330421) (leaf 50944053)) (.fork (leaf 455456154355) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 767577834835439091427274276902)) (leaf 58006419)) (.fork (leaf 100617059377319) (leaf 54483429))) (.fork (.fork (.fork (leaf 55450203) (leaf 33538661785629)) (leaf 4522465)) (.fork (leaf 130) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4260135)) (leaf 131407143362735)) (.fork (leaf 57613155) (leaf 141304224751857))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 452771472107)) (.fork (leaf 141304358772929) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC false 22 7 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 107212249784323)) (leaf 965653078595662189055595044870)) (.fork (leaf 469013799703) (leaf 42414448713))) (.fork (.fork (.fork (leaf 48682785) (leaf 132507057823917)) (leaf 31339772813337)) (.fork (leaf 473577759523) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 69825364418639)) (leaf 85214231765019)) (.fork (leaf 56187573) (leaf 49649559))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 132507191861423)) (.fork (leaf 54532587) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 70927023808609)) (leaf 136904298930377)) (.fork (leaf 47421063) (leaf 4260175))) (.fork (.fork (.fork (leaf 4587983) (leaf 95115071037483)) (leaf 48317141)) (.fork (leaf 4432411) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4588033)) (leaf 4555235)) (.fork (leaf 1158785629363652716749034520660) (leaf 4473271))) (.fork (.fork (leaf 140202833862871) (leaf 475322802985)) (.fork (leaf 70925010313305) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 10 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC false 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC false 3 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(incC false 8 17 1 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 55630449)) (leaf 411427365627)) (.fork (leaf 412769706753) (leaf 4358465))) (.fork (.fork (.fork (leaf 53420589164) (leaf 1228113899115955198962762645616)) (leaf 4440493)) (.fork (leaf 85214097530891) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 137996964618331)) (leaf 4473241)) (.fork (leaf 53330676293663) (leaf 51878055))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 400554402529)) (.fork (leaf 123709622493385) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 673482905652448238364382052364)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4587981) (leaf 4227433))) (.fork (.fork (.fork (leaf 4407727) (leaf 4227381)) (leaf 51541311568)) (.fork (leaf 4473315) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 54091759734)) (leaf 1049843277800734667185996464168)) (.fork (leaf 464449839883) (leaf 125906229502117))) (.fork (.fork (leaf 69827243728991) (leaf 8246941245443)) (.fork (leaf 99517413531813) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨(incC false 19 39 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC false 27 9 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC false 11 23 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 48934106488855)) (leaf 51320931)) (.fork (leaf 461496689413) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4227393) (leaf 7129)) (leaf 4227357)) (.fork (leaf 4424129) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 141304358904033)) (leaf 134705544077493)) (.fork (leaf 4489725) (leaf 24740957921293))) (.fork (.fork (leaf 40132468775) (leaf 4276563)) (.fork (leaf 55401045) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 69826975031351)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4292907) (leaf 466194883345))) (.fork (.fork (leaf 4571543) (leaf 5218911)) (.fork (leaf 141302345244833) (leaf 46977351692)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 47380054034)) (leaf 96218475782191)) (.fork (leaf 1228113899115946189564484649072) (leaf 139104933028021))) (.fork (.fork (leaf 424985010975) (leaf 43085619283)) (.fork (leaf 4497955) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 11] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 27 54 9 (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 35738356146207)) (leaf 47235773)) (.fork (leaf 130307497500845) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 737863646672391243276268879882)) (leaf 132506789159081)) (.fork (leaf 76425118900227) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 139104664461493)) (leaf 131407277777123)) (.fork (leaf 1049843277800734667185862017064) (leaf 4424081))) (.fork (.fork (leaf 43756789853) (leaf 49436541)) (.fork (leaf 4424149) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 51675545682)) (leaf 4260193)) (.fork (leaf 42686259806) (leaf 56498907))) (.fork (.fork (.fork (leaf 4489723) (leaf 85218258296859)) (leaf 463241732871)) (.fork (leaf 935920755438411884356153589818) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 1010224360840251973481320742936)) (leaf 99513654485013)) (.fork (leaf 53823291506) (leaf 53188935))) (.fork (.fork (leaf 112706183635021) (leaf 172)) (.fork (leaf 767577834835439090877182820374) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC false 14 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 1138976170440675999679115264076)) (leaf 98416693764227)) (.fork (leaf 42334217707533) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 455724622579) (leaf 99517815234611)) (leaf 118211393167559)) (.fork (leaf 136901614297269) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 415991325449) (leaf 58384737)) (leaf 1188499817268446144018875940960)) (.fork (leaf 131403384741935) (leaf 139104127590573))) (.fork (.fork (leaf 58384741) (leaf 4522419)) (.fork (leaf 132507057627309) (leaf 49485699))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 58219437)) (leaf 439079592649)) (.fork (leaf 57662313) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4489665)) (leaf 24740957888517)) (.fork (leaf 4325725) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 66524279119897)) (leaf 95115071070253)) (.fork (leaf 137997098901619) (leaf 141304358985967))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 1010224360840251973481186525208)) (.fork (leaf 141304358985975) (leaf 95110776004621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 21 43 8 (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC false 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1257824460501553204927940493436)) (leaf 408474215157)) (.fork (leaf 49665945) (leaf 4473289))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 118207768879239)) (leaf 53331750412365)) (.fork (leaf 58399683) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 56875785)) (leaf 469282267927)) (.fork (leaf 117111747322053) (leaf 64328208916533))) (.fork (.fork (leaf 52418793) (leaf 136904835915977)) (.fork (leaf 123710025162959) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 469148033815)) (leaf 69827243532351)) (.fork (leaf 54762930304) (leaf 478410187567))) (.fork (.fork (.fork (leaf 435992208065) (leaf 1030033818471898054197563752480)) (leaf 58384669)) (.fork (leaf 140204713140347) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4268551)) (leaf 30238650343447)) (.fork (leaf 4522497) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4588021) (leaf 139103053717709)) (.fork (leaf 139100905971885) (leaf 48722395174))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨(monoC false 15 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 23 6 (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 63 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 46574649350)) (leaf 47978187)) (.fork (leaf 141304224751841) (leaf 48502539))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1105924)) (leaf 4456945)) (.fork (leaf 583) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 35736342732825)) (leaf 653)) (.fork (leaf 1143928535577249675705230868558) (leaf 95119232573485))) (.fork (.fork (leaf 49796268086) (leaf 1109271653573446052925511303232)) (.fork (leaf 4227373) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 15971647750865510403)) (leaf 46843117578)) (.fork (leaf 464852542219) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 841863304062557166928214392852)) (leaf 141304224751809)) (.fork (leaf 101716973658265) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 47961801) (leaf 426595820325)) (leaf 103915996749877)) (.fork (leaf 128108608643271) (leaf 29140078338053))) (.fork (.fork (leaf 4424177) (leaf 415857091337)) (.fork (leaf 4506061) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC false 9 1 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 6 1 (by decide)),(incC false 28 57 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC false 21 43 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 57990033)) (leaf 46732801122309)) (.fork (leaf 7194383321030331514884) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 141304224768237)) (leaf 871577492225609516479488393296)) (.fork (leaf 931005867408065628105368862776) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 34636696870927)) (leaf 53330676293649)) (.fork (leaf 140204578660475) (leaf 4456873))) (.fork (.fork (leaf 400822870753) (leaf 141304358985919)) (.fork (leaf 131407143526567) (leaf 52078248024))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 625)) (leaf 4538785)) (.fork (leaf 4489679) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 4588005) (leaf 657)) (leaf 792339655980340863884071403552)) (.fork (leaf 58384761) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 443777786579)) (leaf 47601309)) (.fork (leaf 4588017) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 136901614280873) (leaf 117110136316053)) (.fork (leaf 1064700371365736244199323451438) (leaf 47596229))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (missingC h 43 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 119311307448473)) (leaf 139103322218701)) (.fork (leaf 53330676293661) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1129071441495734758279226654792)) (leaf 5218380)) (.fork (leaf 1030033819615609698666218127392) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4440501)) (leaf 58383297)) (.fork (leaf 4407767) (leaf 4456929))) (.fork (.fork (leaf 95111044505613) (leaf 428072395559)) (.fork (leaf 4424161) (leaf 131403384971407))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 96211495673871)) (leaf 53332555767885)) (.fork (leaf 52254933) (leaf 442032743119))) (.fork (.fork (.fork (leaf 54352341) (leaf 4456849)) (leaf 35736342700049)) (.fork (leaf 57039645) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 53332555702301)) (leaf 49930502200)) (.fork (leaf 4588027) (leaf 55810695))) (.fork (.fork (leaf 42682916941) (leaf 49272681)) (.fork (leaf 668530540958600925356459376646) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC false 29 58 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC false 29 10 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC false 13 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 127008828350631)) (leaf 4440531)) (.fork (leaf 4292909) (leaf 47245819920))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 66528305913909)) (leaf 74225826193411)) (.fork (leaf 51124299) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 55040553)) (leaf 423374201629)) (.fork (leaf 53008689) (leaf 136904298930389))) (.fork (.fork (leaf 48453926946) (leaf 440690401997)) (.fork (leaf 1228113899115955198964373258352) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 461630923525)) (leaf 43432789811215)) (.fork (leaf 55528894341157) (leaf 4407751))) (.fork (.fork (.fork (leaf 57285435) (leaf 585)) (leaf 4268551)) (.fork (leaf 55530505150469) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 50780193)) (leaf 4456953)) (.fork (leaf 120406926319643) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4440533) (leaf 467805692693)) (.fork (leaf 49305453) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC false 23 7 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(monoC true 13 4 (by decide))⟩,(incC false 26 53 8 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC false 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 72019286745091)) (leaf 70926620958785)) (.fork (leaf 1010214688548219814063071363096) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 127005338427527)) (leaf 51894441)) (.fork (leaf 30238247673863) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 12644987756547)) (leaf 53332689952847)) (.fork (leaf 4235779) (leaf 55417431))) (.fork (.fork (leaf 4342109) (leaf 4309291)) (.fork (leaf 4424165) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 85221748859011)) (leaf 4522491)) (.fork (leaf 990414902064898750246514917392) (leaf 390084141765))) (.fork (.fork (leaf 128108608430249) (leaf 56351433)) (.fork (leaf 402165211875) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 51304545) (leaf 29139004465157)) (leaf 112707257376845)) (.fork (leaf 68727597867061) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 107211712913411) (leaf 55777923)) (.fork (leaf 99509627953173) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(incC false 12 24 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 1143928535577249675704961974350)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4374801) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 408339981045)) (leaf 26939175854089)) (.fork (leaf 4538777) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 577)) (leaf 629)) (.fork (leaf 44) (leaf 139105066262651))) (.fork (.fork (leaf 94018647187587) (leaf 96218610196615)) (.fork (leaf 414380516099) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 454113813233)) (leaf 443509318355)) (.fork (leaf 141302345474209) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 106115288703129)) (leaf 125909315919971)) (.fork (leaf 4497955) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4366867)) (leaf 52435179)) (.fork (leaf 439213826761) (leaf 4334095))) (.fork (.fork (leaf 136905372803241) (leaf 125907840344261)) (.fork (leaf 35736342732817) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(incC false 20 40 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 67626072694811)) (leaf 40669405231)) (.fork (leaf 767577834835412069279418597398) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 42817151055) (leaf 423642669853)) (leaf 807196751205625974773244248070)) (.fork (leaf 112711552868493) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 68727732084829)) (leaf 405252596461)) (.fork (leaf 141304358969569) (leaf 4342033))) (.fork (.fork (leaf 4571561) (leaf 38655893521)) (.fork (leaf 80814775779332) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 49616787) (leaf 105015105904783)) (leaf 48699171)) (.fork (leaf 575) (leaf 44025258081))) (.fork (.fork (.fork (leaf 56367819) (leaf 55531042086981)) (leaf 767577834835439091427274276886)) (.fork (leaf 138003407855771) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4440525)) (leaf 411158897403)) (.fork (leaf 58384693) (leaf 54628696190))) (.fork (.fork (leaf 55614063) (leaf 4342113)) (.fork (leaf 136905372803303) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(monoC false 10 2 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(incC false 18 36 5 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 127007486189767)) (leaf 1247920940039705215139034103928)) (.fork (leaf 130303739125805) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4538837) (leaf 437468783299)) (leaf 4456865)) (.fork (leaf 122609976533143) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 64328745918563)) (leaf 141304224555201)) (.fork (leaf 1079557465668652625655670014100) (leaf 13745036271623))) (.fork (.fork (leaf 4538779) (leaf 43488321625)) (.fork (leaf 68727329169461) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 128107668906181)) (leaf 53554823278)) (.fork (leaf 647) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 103916265447477)) (leaf 4407803)) (.fork (leaf 4555201) (leaf 1005271996146404661023355322390)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4555261)) (leaf 48588161060)) (.fork (leaf 4432411) (leaf 5014111))) (.fork (.fork (leaf 4424109) (leaf 18143888220177)) (.fork (leaf 54303183) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4538849)) (leaf 105015105675311)) (.fork (leaf 422031860505) (leaf 470356140827))) (.fork (.fork (.fork (leaf 4292893) (leaf 54499815)) (leaf 67626341195803)) (.fork (leaf 52615425) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 112707257475149)) (leaf 111610833232003)) (.fork (leaf 136905775308983) (leaf 4260119))) (.fork (.fork (leaf 4538769) (leaf 48185458718)) (.fork (leaf 50370543) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4538775)) (leaf 4588001)) (.fork (leaf 48051224604) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 4473257)) (leaf 119311441764553)) (.fork (leaf 665) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 120406926254107)) (leaf 123709890928845)) (.fork (leaf 631) (leaf 66528440148023))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4211015)) (.fork (leaf 4407731) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(incC false 25 51 9 (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC false 19 5 (by decide)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4489645)) (leaf 4210987)) (.fork (leaf 4489697) (leaf 4440451))) (.fork (.fork (.fork (leaf 4522401) (leaf 70927023824991)) (leaf 69823350956087)) (.fork (leaf 4473335) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 112706183602251)) (leaf 396124676821)) (.fork (leaf 70926889607261) (leaf 437737251523))) (.fork (.fork (leaf 123708011454609) (leaf 891386950410734484999266435112)) (.fork (leaf 635) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 53221707)) (leaf 4440573)) (.fork (leaf 58203051) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 53975463)) (leaf 54680061)) (.fork (leaf 4555177) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53331750412305)) (leaf 4571547)) (.fork (leaf 22541129293829) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 44964896879) (leaf 69825498701855)) (.fork (leaf 68726792233005) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4243741)) (leaf 52822711)) (.fork (leaf 1064685864255900868649226977326) (leaf 53401953))) (.fork (.fork (.fork (leaf 4506097) (leaf 56515293)) (leaf 53582199)) (.fork (leaf 99517816021045) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 5021876)) (leaf 55958169)) (.fork (leaf 45636067449) (leaf 136905775554793))) (.fork (.fork (leaf 4292987) (leaf 4489627)) (.fork (leaf 4227449) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 50960439)) (leaf 955748349207967563039883952259)) (.fork (leaf 140203907735727) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 140204577906811)) (leaf 57269049)) (.fork (leaf 85214231748619) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 99509896421429)) (leaf 4571537)) (.fork (leaf 70927023825015) (leaf 43354087511))) (.fork (.fork (leaf 53565813) (leaf 4522493)) (.fork (leaf 645) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 66524279136309)) (leaf 124808194449539)) (.fork (leaf 51407077454) (leaf 58384695))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4276569)) (leaf 4473301)) (.fork (leaf 16079734143533146123) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 1247920940039705221737177874552)) (leaf 461765157637)) (.fork (leaf 112713566101581) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 49993665) (leaf 136905641074869)) (.fork (leaf 80823433846787) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 53331750395921)) (leaf 639)) (.fork (leaf 136905641205941) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 138003542139035)) (leaf 4506085)) (.fork (leaf 4506001) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 50223069) (leaf 4260167)) (leaf 250)) (.fork (leaf 29138736029701) (leaf 476665144109))) (.fork (.fork (leaf 50599947) (leaf 141304358969537)) (.fork (leaf 58186665) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 18 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4440571)) (leaf 128106595147973)) (.fork (leaf 106115691372719) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4563499) (leaf 53332287348761)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4227429) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 51484791)) (leaf 473443525411)) (.fork (leaf 693292364427837485998026178580) (leaf 41743278143))) (.fork (.fork (leaf 138003407790235) (leaf 1247920940039705221737177612408)) (.fork (leaf 24740152582149) (leaf 49059663))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 400688636641)) (leaf 413038174977)) (.fork (leaf 137997233119323) (leaf 4456897))) (.fork (.fork (leaf 106115288719541) (leaf 54335955)) (.fork (leaf 473846227747) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 125909316690019)) (leaf 70926889394241)) (.fork (leaf 4227417) (leaf 4440499))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53746059)) (.fork (leaf 52229017165851) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC false 25 7 (by decide))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC false 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(incC false 11 23 4 (by decide +kernel))⟩,(incC false 19 39 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2de6133870296ef12f455a4b75831a2ad25b9c88315692dc62cf8ab496df097c55a4b6d8dfa2ad25b5cab507a6170a52aca5515692da62848ab496cf072c55a4b6586e62ad25b1c02b15692d864a38ab496bf198c55a4b5d86462ad25adc4b115692d660bf8ab496af0a5c55a4b55956a1cac5594b53956a13cc5594b51956a06e45594b4f956a0d845594b4d956a255c5594b4b956a19cc5594b49956a0cbc5594b47956a13045594b45956a1b742e14b43956a0f742e14b418b962ad259fc64908de0d3259ec69315652cee1cb8ab29673012c5594b3792362aca59ac63115652cce17d8ab296632acc018828693b327645594b2f956619a41434b2d91c62aca595c75f15652ca62308ab2964f207c5594b258a5a2aca591c39115652c8655a867715652c7e55a833515652c763e38ab296372acc2618ab496332acc3828ab4962f2ad41fd8ab2962b2acc05d8ab496272acc4778ab496232acc3058ab4961f2acc4918ab4961b2acc12d828696172acc379828696132acc13a8ab4960f102c5594b05818e2aca581c8fb15652c0630b8ab295ff0b7c5594afd8ef22aca57dc8e10bfa034257cc5fb095e141411e882b02912bde3ac829495eb0d1c24e4aa7954e2a8c49e80370a320ae4161824f02ea194c5554aef95a62b3425c87bd01662aba579c8190c2a13445728a6b14d214d41fa8af3154624f45538a6b049e05d4571865305e22aac20482c30672146421a826302622bba579c2b9006e0dfc13182c302622bc64f08ac587122b140f04aef89260782572c7f714d62b92576c2570dde296452e87fa95d716242264ae9845a0782573c7f715cb214c0f04ae3954624f450089fd049e05d43298aa895c3239456fc52f122d2b762b7853507ea27841bf82c295b7221c2d3827a95b322c456c897912f620cc2398079085d2b6655087f301de1ccc03c883312fe11ca56bcacd097202cc56b89a704ed2b5e2ff87bd0b6d2b561bb802f150a0bf2569c5ff159b07bc568c793045222c45678ad112f625fc5664ad195a20a6c361879305f208a447e8079145211ca568c0ef085e1fcc55089791066288c512847311fa175417c86c2959f25f44c08acd92662a844198acb8e661fca564c9c112052b1e15c837f07e92b162498736958708343924abf957e0fc2560c7f70ade214c39b8ab6957f253c019859b157b16dc4d3827695770f142394ab982b610d42ed8493156f0e2453381e0956b22bc5584ab38ba22ac636b83d4955f16dc4d38276955b0f944fc86e6955727ec4ff8aa987ca2a343734aa791a22a964318aa3927a0c4a550c6490a912a7e2c584de953b1b8c26f4a9b87c6137a54cc03b09bd2a5e48584de952b188c26f4a938432137a548c4df05160692547c4df0fc20692546c4df06a60692545c5410b852a2610185c2950f1a8c2e14a858746170a541c05b0b852a0649685c294ff206c38d4a7d83ca1c6a53dc38b0e3529e6021871a94ef18a438d4a7585e61c6a539c78d0e3529c6241871a94df108438d4a6d8d021c6a535c71b04f21062534c71b11fe1062533c71b0efe1062532c4df037e035a531c4df06ce035a530c4df0032035a52fc4df12be035a52ec71b0e460d3252dc71b083e0d3252cc71b01c20d3252bc71b0fce0d3252ac8c50b85294e1c085c294a3170c01c8286949f170c3108286949b170c10b82869497170c35982869493101c06b4a4781ae23dc3ee4a4581ae0b6c3ee4a4381ae1c9c1a64a4181ae108c1a64a3f81ae03941a64a3d81ae1fb41a64a3b864e170a51cc34d096e035a51bc34d030e035a51ac34d10f6035a519c34d0b32035a518c0ed069928be3f8834c945b0d34416800094570d340fd800094530d341cf8000944f0d3402b8000944b0d3431f800094470d3418180009443114c0d24a1f8232069250ec5210349286e0ee81a494330e140d24a17807e069250ac90f0349284e31381a494230bbc0d24a0f80da0692506c8a70349282e14781a4941306944b784de940f069434384de940b0d0c0d24a03834a227426f4a01834a09fc26f49ff834a104426f49fd834a241426f49fb834a0b8c26f49f9834a1e0c26f49f7834a1e5420c49f5834a123420c49f3834a055c20c49f1834a214420c49ef879e0a1a4f6c08f050d27ae460828693d3225c20c49e78b6a10624f2c4190a8e1c6a4f1c2090831278620c82410e35277e0d288270fb927760d285370fb9276e0d281f50fb927664a6828693af15d414349d58bc20a1a4e9c2a9050d2746143806b0b85273e2e28286939b0a1c14685c293970a1c3f185c293930a1c27185c2938f0a1c0d585c2938b0a1c00385c293870a1c4b685c293830a1c06785c2937f13243ee49bd832a1f724ddc88b0fb926e61ff87dc936f02fc3ee49b592521f724d9c7dd0a02035a4d8c7dd06de035a4d7c7dd0042035a4d6c7dd1286035a4d5c7dd063a035a4d4c7dd0f5e035a4d3c7dd095a035a4d2c7dd0a8a00024d1c28705ea170a4d0c14f050d267e4248286933b158c143499b84460a1a4ccc6bd050d265e1df8286932b0f240004993810600024c8c8bb0001263e2ee8000931b1954000498b862a00024c4c7a90001261e000880d06992616000851b0699260e000878506992606000883b069925fe0008555069925f600083b1069925ee0008069069925e600088a50699) (q (ReplayFast.packedGroup 6 0x8dc18285250d3a29bc47985f4990310f432c886f11b6077c6408a25168a2a144fb888f13b22d4c0648c470426293c1ac8b47016e320c1fb891905ae3122641ca25168a27dc4f08b4b016e0fdc16b83bb0f6a01ca640cb53188e03241098a4f06b229045a380b707ee168c16b826903ae1c1c5298a33167d31864408ba718c22bec502874d143e284c5ce89e30d96279459a8b270fa22e940cd897b1382240c20782bb027a320460587010b4a26b455382c304c6313c0ad82a112c2320c63c812318da0814062827306720bc421a8c690add320e5428b43050625dc1fe882500a1320663d829498ff13143204c67847a319c0a482d911e2076c63ec90d16aa189263dca5914ae2a14028882507fa184c1004c7993b2211c5af8ac298ef01943f48c75828231ce39484d9081931c6206814100c931be1b6815c98db2a1437586610882127c0288149104a31ae14983fd0c2624aa634ca8f07ca2b1e40c8aa3158e14d2633c0450bf612bc28286d5047a1ffc0a487b7015214a414a829314b20e82632cb6b14aa07da631ca4314ba298c0d64c6197361c4c469809f081e0aec17f895d13e227d44fb8b1d0e9a2c9c5ce86ca988703d44494c45950a0ce44d68a69168a0a5429480a90f6e1ffc36a892f0eee31143fb8c5f05e223e4204867d1885306e4f08aa704c6313c55c89ad0eee224c07a8c1b0eee224c07a8a85067226b429480a90f6e1ffc62f82f111f21024268867d074a1cdc020885b092605240f0840514ee29fc028882505260e741fe86130741306e14a8a6b03c2206424988530a6a1cdc60d83f498bf2a3c54883e50dce20645d88589089a19c41fa853510a621840f04c5d974a21c262dc6d50ffe1edc0548c0b0d7614a414a8a2b145a312a62cc15d06da07ca62bc9a70b6e1fa45d780e7088e315644d8c538db203342a7893698a31cdc2684c4f82622062626c15d06da0cf2625c9a70b6e30dc3f44c4983ae294a527c7a307b61f2c00d80f30bb205641cc876510fe1444084809b03160c3416480e303e2293c247877d116a100c219826d06d219ea5a9c56d009a119c2ce89f713e227645aa8b4916a617d41ac80e311e60dec34e85eb060a129c04686ad087a196443788db03be311c109830d0136144443f8765073205642ec80f30036132c13684030efa246414f85c907721574483847f083a0d12623c5c70aba172423f841301be25c2622c0a90f6e1ffc5a28a8509a21f3430a8c4380820e9442d814900e22ddc3da839d188301cc4958c310d712b4e56984f10fd1306e268867111f211341788a8f1522306a61fc9791706041261ec52b13b220bc35a8c3b83fe22dc4e74ad38b722404108864d07ae2b4a61cc933106530de5d784470db224dc2a780cd1136039c35d81e70a52158439484d9081a0504032857f056219ac472852f155e213c56788fd122e08a45f58294986b13140d34c338b5a041a618c74f05b130be1d48724984328ec5328a5f184130b61908a81168a279449985c705fa01cc495892116ee2e740208149160e003c2358b2112e530ae5fb805098530d1c4124c2788d204ba612ca3b0339308e5f08532984314c45ea819c983f2d0c0d04c1d94d6078260dc3e50dce2ec42c44c19847e305e3f481b30e521f5a60aca070769304e30a84d10fee1b2434a88e912aa113460886e717622edc2c4856f07ca10d4547833908120bc2608ca8d15220f941788aa308120ae419c837f086a0fd429a856e981f2d14534833d0cfe0b5c478876f0a3a2cfc5198a3714a530364ec8b0311d607fa605cad7088e1b6449b854f019a226c07387e898132f0447e4c0791ca12e42238c058db21fa449b80e70a9e226c0664c03944611ca600c52f0de209da5ffc0e70fd12f2e5e5897697fb2e7c21582770082276458186c503fd2fee5cc829310562d040a24bf996862d7c0bd828297d30d3c5f4819c97ef2f944124bf586da0d225f9c35717e304fc41b4bef90aa16b448e4abb96ca1f6a567c98315762b3a557c3290c5e14bc47286f10cd62aba5f6c5870fb52fae5138a2b15b12fa644481b697cf28ec545842b0ec52f961a3897697c728ec52d8a5711322f544114be18e9e239a5efcb6b078e1b1439285b3092e01025eec12f08d215325edc68317b30db41ec4bd78a562ac25eac8e70e9e25aa5e9c4c509dd2f463978ab0979f1d3c0ed4bcd8c262f2e1a38012979316cc5e3c977068e258a570c9a7135216dc47e866b15c12f16472852e97872b3425c844703352f0648b822895a7066c402818915a52efe5348a6b0712078442980f4977b0f941618aa317770ae41bf4bb997621b9a562ca6914d62b125dbc24f05720dfc1fa853510312ed6226858907c92ece0f380a90f6e1ffc36a892f11f213442b78ae5086a0ce420483a50af6110433086eb02460a525d8c93d0ca52a8e5518174954b2a9404e4baf8f7a2b4a566c0b315992b464108ad09563090c5584bad812e23225d5c5e9055d2ea639f8444974f14340e74ba586ee00ba5d1c94b0ccd2e8619287ba973f12cc0c14b9d90f2165a5cdc2570ddd2e661f780ae972f23842fe4b9588be049a5c9c38f008d2e4648a862c971f0bdc3c74b8d890e05425c5c84b0ac92e2611286be970f0f0403b4b8581d61fba5c1c4f503792e061b2801496ff256c33a4b7d86661f125bdc8870b4d) (ReplayFast.packedGroup 6 0x1dac4be870111d616945cf86070336302c35d804514de311449786d50ffe1edc05481e70a52158414a8c9d145a2fac65688fd04522be460d4a6f92f62704481827d07c218644f189e512f21c4c46986b70ed62df44d3897d0522103c15d865d067e1c0447585a5173e270c1678607131a2c2c0068a6f059e1dac3038503194529be5378b19164e32943e84a6f93862a1408e897b1382240c13e83e10c32278c4f285bb04a213944d685a5140a28240cd8c0b0d7625e438988d30d6e1dac5be89a712fa0a44390806f17362e1c46c8791081e0aec19f895d111e070438088eb173e2634585878b14de29ec0f08c49174a01fc3e8855d1622213450b82530cf2064c38487710d3a0c14046843d0cb221bc0518c8914ba210c1c3821d16a5322614a852901521edc3ff86d5125e1ddc55382c314da098c4b48011189e0b5c4788493075612d421a8c8905e223e433e8b47008131260f0881913ca066c60586bb0c0e321c50489d9135a181c4c5898d16162a9c1618263189e124c21a8c67125e1ddc44981c5045a1a544748955189210a458e8b3518f62a145308a8f18d20f945728aa30f9a17b402080a70f360bf45ee806298f70bc447c84d10cfa2b94020853519060fd43cd8c84989327945048b87138626b43a9884d175a2c443e88c4914ba295c5168a2b189631a40548ae50f6e13443ff8615074a216c0a48c7d022e293c56a4c4985e2320c6244a6f93862a1408e897b1382240c13e83e10c32278c4f285bb04a213944d685a5140a28244bc871311a61adc3b58b7d134e25f4148872100de2e6c5c381c1066e131c3c8840f05760cfc447898d1616115c5378ba50fa22c444268b89010a12543cc88f107fa106c008830f18c6210c53b8b0b0db623742d5877103fa126c45f80fb063616342f98911076e2d4c5364a6f93862a144bd89c1120609f41f0861913c627942dd825109ca26b42d28a0514120b3c0cd8c0b12f21c4c46986b70ed62df44d3897d05221c840378b8711b21e4420782bb0cba0cfc3808607131a2c2c5378a85171202140ae82d703e60142537c753109a2eb4588839b0fa220941fe897714de2a141cd81f305ae26b4553826318f6313c14a8c8102b6048c62d82f094df163c0bc8a6e9837245c231870e988b27845538263189e2ae44ff8c0b0d76311460d8388995b2784534838914ba295c4ff8c0b0d7601142fd84af0a0a306c497823d029231f4655c1db11e20b641004c8d935a28b45358beb191a23f40f0822905e2124c48b84351932079c2b08c9d08c61c3c57c892f11f219f43b6804099530ce420483a500b21dcc16c82d711e2036c0ed8c63188d329e60586bb0a52298c6348c8105ae0e0c62383a50c2a13444308ae6988f02a43db8c470ffd32965d2858e992f18543e68c96994726b40cd8c0b0d762a9c1318c4f05862794022897d194629ec40c81e1092610d465289ad145a2fac64688fd04520bc448b8c9903ce158462e88f9125e2be43878c9d08c5329614a8a6d0a5213b464c888905e216a45228a470b0e2cfa651c9e50336302c35d89ad154e098c6278ca3150a295c648869e99470a542948ca3150a320416b81f300a1328e1788c99086a124c43081e0994315ec0918441193f19843754c9d87e20ca41588c7798ee15fa62ecb43150a134433e8ae5008214d41fa837f05722a8c1f28b6b10aa0bf4299882511e20ff4227897718b9326e00e8040993302a43db87ff0daa24bc47c83390cfa102464bc041074a216c1ce8148992b19841d28c938af61102648c051191f30a43094c8d945a28ac6258c6901522b94645c7b709a21ffc30a86d5074a24bc42d877702921f341ce804099132984634806315ce1f340204c8794da25a416b877300b132161bf8aa5014d312647c867d0081319e52e8a57008a17ec2578c670a09320e54282fd03e604bc16b8269030a15345a3c0b100c5293e4448766988f216c0a4829318f92d4e52b8a5b0b920ee45a180d509ce135c275819f0ada0b943198067025a160c37c82b50f7d316e1508c6d12c209cc1024a6f908e1c945a18b5f050532064b4876f148a291c59f893b14d931764098b510505318616788010b4a1d44447897b1382240c38988d30cda16ec12884e512f22de44d387b907d62df435b876b12fa1c84148806f17362e5413e83e10c3216f404f840f05760cfc17f870111d6270c4ec89ad0a0e181c4c5898d1616318416788010b4a1d444bd89c112061c4c46988cd0b760944272897916f2269c3dc83eb16fa1adc3b5897d0e4230fc148840f057619744ae870111d627644d685070c0e262c58588ad140a27844f889f7163a2c9c62e8c81033627845538263189e2ae45378c450712306c4978c5a94df1aec6054c818fa625ec4e089030b76094427289ad0b4a28144bc871311a61adc5be89a712fa0a444c589f71616276420782bb12ba27c458e8b27170e070419b84c704d6270c542800d023a32045378a85138226b45538263189e1ddc44980f516a61b2454289c1151e2a441f286e710322ec434a858911d211343e186710e920fd4053853510a6078420283e7079631640284b5385e223e426887370926078420283cb02ba1ba416b81f300a129be4978c5b0335320654289f713e2278444789d9131626344c48b0b071229a45a284d71902184429d8927011a))) (q (ReplayFast.packedGroup 6 0x32b263cc74f0d5532f656b82950af6110433086eb024615844f289d9131a2c2c0cd8cbd1816111c5d288470db21f4449b8b190a9e20d463c8ac3019a295460c8921045e313426a4cb1972a2e6c45681d914322202624c40514ea0f2c6378c48995b1aec605819a98eb15842bf8c7500c92bbe5318aef05ae0e0c62383a50c2a2b9c2684aef92d21dbc5318a47148a29b459f87550b8e1ed42408543188e20544958cbf84d223d262ecbb10a6a16241fa844d0ce12f7605487b70ffe0ce420483a510b62f740a44c4581521edc3ff84d10c2a0e9442d8c470292076c47882d917bb0a4c1004cbb8d2a1b22640cc4f052a26b464080a90f6e1ffc65d89e113ea27fc55c833917ba298c5478a9119120f943738819074a2ec430a858909a21134560867118bd2f761788409074a216c0a4829304021dcc16b815d07962e9c1378bdc997726b44be8afb140a278c5048a85135a263458580a90f6e1ffc65d89e514c62a3c64483e5058620641d28aa318d2185426887f715ce1b242028695079623a40ae895505ae17b46228c4899770bc4653843506722f742048ba7074a0f2c644885b02ba290c0a482d7197618045198a3905261d8a62fc3f50a69320629486bb1816066a653cc4f13ca2a1424981e1080a20641e58add02ba2a9416b81f3188a01425eecb9512f20ce420483a517ba2e844408b111736078a622cba507ce1f4459a80a697ff2ffc44d4cbb867210241d280a90f6e1ffc42d8149052608043b982d70e1a2922518cb6b10252aee5a18aba97bb02a43db87ff0daa216c497814911f20a4c33e820100821dcc30982d707fa155c107806310aa2a4a633cc4f12f61d444e08903131607244c489d9081e0aec29e81ff0e021694606827d07c218644d682cf18ce2f7453f8a3119760bc40f08493086a0ce420483a5052a181c0cd8c0b0d7614a405487b70ffe1b544978c4513c627942818cbc97bb319c3a8898b039226244ec897b1382240c20782bb0a7a07fc44787010b4a30345ee8c4f0336302c35d82950a5202a43db87ff0daa24bc4c581c9131227644bd89c10ea2240c20782bb0a7a07fc5cf89ad0c0e329c4f089ff15720ce464080a90f6e1ffc36a892f0eee224c5318c5f0fee03d42688c5d0711320617888f9081213441d2885b02920a4c10082d911e21ae443081e109261cdc1c48b4515122ddc6404ca783360a544bc8b79134e25ec3a889c112061c4c46987b907d6262c0e4898913b2103c15d853d03fe2e7c2dd825109ca09f41f086190b7a1a6404f866d11be1e441d7833f05fe25744e189ad10021dac303897d15f628144f189e5194e32fc6058ba715dd32fe4d6819b052a279465382f118161aec2948b9512f232fc50d888103c62e6c6568409074a2c4265fc9ad03360a544f28ca705e2302c5c18b9513b2262c4c68b0b12fa25e465f8c7b189e2a1413982050d7614a45ca8979170e32c455988811712285c28781e31736044c3658bab166a2c9c49c8ba5195210d424981e1080a20640428c6d15ba057409182b905ae211c55181f30e4a0f940af839a997f32fc6278c0b0d7614a405487b70ffe1b5449789ad194e0bc447c8ba115de29ec0f08493086a19f40208c8714da01fc2768bf100c532fe44081e31736044c3658b350fa205bc58e8b0f0c7532f605487b70ffe216c0a4829312561dcc16b896914d932ee5228a47167e1dbc2d482d711120d241dd84ed14da171c4f28b45151200941418b5100e532e61b682aa996f1fa42e68a47148a161c1268ad9036608a43428ae1081a32ae158814100ca15fa640c02500e5317630a83a510b6311c0a481db00e223c416c8200962302a43db87ff1912216c52181ad0292036c16b877316212bbe4d682f10d7614a46568409074a2bba656cc4f067210d4249886103c12bbe54280a90f6e1ffc42d81490526080430983fd104a140c0284ab3970e2aca653cca70585319e167897916f2269c4bd87511382240c38988d30f720fac4c581c91312276420782bb0a7a07fc44787010b4a2e7c60685bb04a2139413e83e10b7a030c04f866d11be1e441d782ff10021dac3038a5917ba313c40c819b195e2b945358a69135a25f40f084930e6e0e244f08afb140a0b0c63482f115e60e943f48c6703362e9c57784470db224dc2a780cd14b22e0c3ba8cad143e28641618c5d14b228b45158c4b18d232046554c5d95e60e9465581e70ac2093455981b30fae1ca43f44c67989e27841618a6b03c2124c21a819b15de111c36c89370a9e033452c8c0b0d762e0c5ca89791956079c2b087290fae09340d98cb11102078c5cd887d1566044c50b86cb17562cd45938939174a319c62e8cb2996b2e6c0894cb391f224ba658ca1b14422aca657ca2d1456312c62dc4d10c2a0e9452e8a5914ae311c0ed88f105b2080255ac57f05612ace1e186c1156604cc55a4c8195ca0e94268861497bb2e0c4bc8b79134e25ec3a889c112061c4c46987b907d62e544c581c91312276420782bb0a7a07fc35b88010a0e1dac4be8b7d0e423184162883d05d218145374c7b92c22d1e1508aa782b6313e6278aa704c52d4e591854a991302a462387b703b61ffc478885b05b20524588c29304013126542838303e6311c1d2861509a22b9c20280509837291c522876f0e6210b459f4cab94ba295c6558c4694df) (q (ReplayFast.packedGroup 6 0x26b44be8b9f116e223c4e783b3043611e415d83e109561c543bd800912ca2bec6338b9b115a2bac05487b70ffe1b54497856f086a0ce462482f111f21024268867d074a1fdc02086c910a6078440c82c30d2a2c444744c67935a319c1788c8d01521edc3ff86d5125e23e426887f70ade10d419c84090d4a120442981e108aa21846404a6f83fe14f423882bb04a21dec2ac89cf13da278a554c44d07be16243d38aa8997b15fc1588051104a0ff44bb85b70cd62394568870f16862d941414c5985860dfc15c8aa307ca2dac5f7885516e630fe097881304d217ba620cb451881285e5c986a0989b22a46264a1f98f62a9c139820501521edc39e857b074a102419c85db071202a43db873d093e05244548c4c99132edc1614bdd81521edc3ff86d5125e23e426887f7172a15bc4298435067210241d286a510b612040a4829303c211545ee877305b20b5c478888d11ce1c2c3b14cb193b214f41d98c3a9587323405487b70ffe1b5449788f915ce134264bca5f18cd2bae5db82c296232554226858907ca2c445048b9514ea21546414c4981521edc3ff86d5125e1ddc44981c514c62a3c1f282c310321624226895511d21a54364822d0fee31140f08a7f189132365db82c298cf02a43db87ff0daa29145238a63151e0f9416188190b1211344aa88e90d2a1b243fb84d1188a18541d286a5188e12041c182d70ede1d5459f49c3938628ac516819b1896313c4e1881914d629a4633898b039226244ec897b13821d44481840f057614f40ff87010b4a30344d680a90f6e1ffc36a892f0eee224c64689e113fe0e2455c81e101ea326442982f10a6a2a3c54883f507ca1b9c3388bb115d5323662789c30336302c35d804518ce262c0e4898913b225ec4e087511206103c15d853d03fe1c042d28c0d0ed625f464682c29387313c633898b039226244ec897b13821d44481840f057614f40ff87010b4a30344d68295195a02a43db87ff0daa24bc3bb89c313c227fc55c8c9905e22a3c54883e50dce20645d88589089a19c41fa85351582134464b49c3989e2de4167876b0a0e07244e0875112f6240c20782bb052a32b46338b9d12f2269c38988d30f720fac5ca898b1312276429e81ff0e0216945cf8c0d0b760944272827d07c218642de809f119a0cfc4e189ad1002181c4be8afb140a2b0c4bd89c10ea2240c2dd825109ca26b44c581c91312276420782bb0a7a07fc2d28a0512fa1c0413e83e10b7a2bec633888f12f22de44d3871311a61ee41f58c0d013e19b44008b8f1962322421a856f143e2d1c05487b70ffe1b5450b8c7b04e6150c3d88480991302a43db87ff0daa322419c80c50a861ec42404ac395862e6c61f88ad18b218144f18cbd14de044c0cd887d143610d424981e114ee328a50dc9ad0672326406282f1040a32dc0b38a1b029932f64f18295195a26b44c68b0b197a31a41788c99194e10d265ec9ad158602a43db87ff052a269c2b7843519320bc454785b70fd20f945518cbd135a15bc21a8c9905e20b0c40c88ad17362e744bc84d10cfa1fdc02086c910a61a5447489550bda11b4053860302262df40f08c1b05ae0d245a1817b034132f630a83a50af6216c22081490cc21bac091856110561ca438784d915a210344728141156a066a50dc2ad0eb200a42ca4aef893e052262cc751131607244c489d912f62704481840f057614f40ff888f12f22de44d3871311a61ee41f5809f0cda20046584ab58cd6019455a4c61856219aa561cb4701521edc3ff86d5158610d42b78c6905e2285c63d8b4704e60e942a18409090200746304ac381521edc3ff86d519120ce406283a50a861854240867d18c312640204cb198c232c250fc2f118d331a41614a1790b605242bb839d09020104352801d0811322642d81490aee0e7424080410d4a19f430a4af1893e1102633cc4f0ea2262c0e4898913b225ec4e08903081e0aec29e81ff0e0216945cf860718ce29a4535819b195e2bc40cd8caf15ca28b452e8a591456269c1618c6915e60e943f48c89186e16da633cc4f18ce25ec4e08751120625e45bc89a70e26234c3dc83eb131607244c489d9081e0aec29e81ff111e1c042d28b9f181a16ec12884e504fa0f8430c85bd013e19b43c888cd067e04f44ae89c3135a2004283876b0c0e2dec5858295142e2e3c6308cad01521edc3ff86d5125e287c4f089f113ee27fc55c8b1d06722c7c56182f111f2102426883a510b605246278293150a31341c48737092607842028a75079631640284a1f859e0a546568b8f135a181c4be897915f62814658810513c6287c1618c690ade10d419c80c514c631245774a1f81521edc3ff86d5125e26b417888f9171e2e544c68b0b194e10d419c867d081201041d286a50902115450f8a1b144228545598cbc943f220450f8a1914262acc65e4a1798ce25ec4e08751120625e45bc89a70e26234c3dc83eb131607244c489d9081e0aec29e81ff111e1c042d28b9f181a16ec12884e504fa0f8430c85bd0cda237c19f89c31002181c6404c4d968a2ddc3da8c40958702a43db87ff0daa24bc3bb8a45148e29845318a8f15220f94373881917621624226867107ea14d456084d10f9a185402083a510b6311c0a4838303b60b5c478876f02ca145c3558063126a0df401a8b41012228bc59f4cad8a52) (ReplayFast.packedGroup 6 0x1b5449788f909a215bc5738435099a0ce420483a510b60524542805118d62092663c4ab01521edc3ff86d5125e26b455b89ad19960e942bd80a90f6e1cf410f8aeb0ade10d45cf87ff0daa24bc5858cc705a2332405487b7135a332c1d2857b0e7a087c3ff86d5125e1ddc44981c5161629845328ad3045a278c4f28b3d03c21f442668817174a0acc5ee805899930bc447c84d10cfa1fdc02086c910a6278c4f28b3d03c21f4440b8ba510320b0c02c86950c2623a41fe8955104a11342c483e510aa2b52663caeb0ade10d419c80a90f6e1ffc36a892f135a331c17888f9081213441d287f70af6214c39e8cc9043d293654886e7058620643d3869507be2932666c4ab049e0ae41bf82c2994710d4651856e943f02a43db873d0af60e942048339086a2a1450f8add1031332e575856f086a0ce430a840909a20bc43fb8ad30d9133265a181e1102e05ec4308059191a0682654c29307122a245bb8ca8998f02a43db87ff14c6299456986c90fee134430a83a510b6311c0a4851f07fa02d41498ab988ca29440954c81973232025a3cb470039313e6278ab898f731ec1394aa7954e176a662cc4f0925330e17e8cc197ee0a0a64ec1e70ac232744be8ad108c6301c35d8529052a28b46048bea977f27845df4ac5989e27845624bf191d225541614c87987624aa53dc29518db14a435d4ca9804a3102509cb6b15162dd44098bfb057a28661a3851e95f311a40014cad9746199450a81cc956b322c05487b70ffe269c63485b70fd215bc572843503360a5419c80c5040a312c020867d0c2a0e942bd885b0882052433086eb024615844158ab4976f1c940bc83a898972bbc09185610eda2ad6394870f09b22b4420688e502822ad2577c6eb0cc211041ce8aee99470b0c559c81906fe317a50bc9ad131a26244bd8c0d11d614f423882bb04a220c40278a17092130ee2008c35114132c619c86d5125e297c17888f9081219f41d2804110b613dc0a44ad3951e0f9416188190b121a54526c44d138725544744ca1874a3282537c921185d329e6538a6f173a2c2c4c4898b0a0e07244e18a4d13b226b43b5898d03362b4c1de8cb113e230ec55b892f15662e643808c9a99632c2c4c4898b19620aec3bd8b9d13b226346518b0b1312262c65882bb0ef6312c4f689e298972c2c4c489ad0336312c1788ad3077a2acc49788f909a227644e7847909562edc6568294993725cc0ff82890aa204da61dc9d918752ede5728bb705852ace0f38561193a25f45598529071a1aec57c8c9a95670a545168beb181623f411486bb122e01142318af90e1d326e6038ad10e1d312e5228a471895316663d8b4704e608140b384410bca15ec10f83a518b2326c2044c8b991602a2653c0a90f6e1ffc36a892f14de2c2c4c4898b0a0e07244e18a4d13b226b46538ab71877154c23c8c3a994f2c2c4c4898b19620aec3bd8b9d13b226346518b0b1312262c65882bb0ef629344ec8ca7135a26242ac847904a212ac238824f181a0ae44f18ab301521edc3ff86d5125e1ddc54783e5058620642c4844d12aa23a434a86c90fee13443e6861500820e9442d839d02912ace1788c99086a2b7440c4ca7939e27b44f14ca397321c040ff813707c20a244b98b3d13c5286e3d386de94df2c2c4c4898b0a0e07244e189d9131a29bc5cc870103fe14f409b847105760f84128877b051215644e789ed13c632064f889f5000932360608c49827e0d3a537ca6f195a0a545158a2d1896066a5eecbd90ee52c4620483a495872e5c6314c5b884e15f40f54a6f961626244c585070392270c52689d9135a02a43db87ff0daa24bc5378ab70aa611e40ff88b7139d29be58589891316141c0e489c3149a29bc1618c5b103202a43db87ff0daa24bc3bb889314d227b41c480f50d921a544748955089a29ac4ec89ad116e07fc2a984ab0b122b0c1f28a8f05e132261a3861298bb27fc5478a9107ca1b9c62e8818956f1ddc44989e1156e27fc64484d111f20bc45478a9107ca1b9c40c87a70d2a311636f88e910161f0a55bc1c50d9208b407a8ab69913319c226867107ea27845608c978a6a2062633c4ab07be16243d38aaa98b7262c0e4898913b22c2c28389cf0ab2094423881ff173e11e42558607176e2b9462d4a4d93b227bc2d28a4b939e07fc2ac86c708e129be4e189d90392141c4c48b0b14de303429e8471057609443bd8559139e27b44f14a6f94de109c2be81ea94df270c4ec89ad134e072440085070c0e2de44c58989161625f44bd89790e5e2ac461e88d30f7219b41f58cb105761c543bd800915f628145378a371496293440c8c67173622b464b80a90f6e1ffc36a892f13b226b45cf88b7111e273c23c84ab191202a43db87ff0daa24bc3bb8893038a2e545318a8f07ca0b0c2c4844d12aa23a434a86c9045a1fdc2688c450c2a2e3c1d28881188e2e9c0ed81e111e229d4299805099130bc447c84d10fee1b2434a8c8911d202a43db87ff0daa24bc47c84d10fee15bc4298435067219f42048041074a078458882c2992f07fc23882510ab2273c4f689e298cf2c2c4c4898b19620aec3bd89d918ce27644d68b9f116e223c4e784790956325c1788c8917b9319e0ff847104a215644e789ed13c529be5858989131627645378b0b1312262c3978ab1187a234c33688df13b2)))) (q (q (ReplayFast.packedGroup 6 0x336467081e1198a10d419c8409074a15ec22086610dd6140c2d689a700a220941fe861300b2296414a81230ac232f40328141081a136439487e899b326b417880a90f6e087c39e857b074a102419c8b47086a010466281e1080a1ba440c82c319b22b746088825025e0ae41fe82691546184c2a683e500b2215422a80631742320a4f4c9d10da208e415d877b13c533fe2558cff173a02a43db89ad19960e942bd873d043e2bac2b7843513a21ffc4ce8b0313b227a43db89ad19960e942bd873d043e16b422087ff10b62bac2b784350daa1a9412789d1125e2e7c6758cf905e223e4268867d0fee1b2467a813d08ea187415d88d310ca00244ac85e7140a2064161869511d2255422685ed0b12287c1f282d100822fbc5a88cc093d307fc29e882f026e11c415d88d307c20944004847508860a240b08a050da232b44f48cef1a0232c267fc9ad01521edc2558ccb074a15ec39e821f08822bac4e88cfe998f066c4ce8b0b13b2141c653852b15621cbc3a889cf08f212ac12782b9160607242ac825108e207fc10d83e112ca0ecc15d877b0eb62de41678607131a26b46638afb13f227ec05c826519161fdc3648a4d05e2328c64c4afb931a181c167876b16f2141c40081c9194e14ac558872f0eb6267458589d90ea2273c23c83b305761dec10d83e112ca2c0c2ac825108e207fc66384ab001202a43db87ff0daa24bc3bb89ad156e2bac5028ccb0ade0e9435284350af6216c39e821f15f626b423c84ab19960e942bd84410cc21bac40e814d07660aec0048a05160626744ec855904a211c40ff83630d6a234c2218893038a02044d3897d148a2a3c56985b711fa1fa41f282c310321b242e6858900a61fdc1a082cd0f9a1c4419687810e920eb40b588cb157e287c16880410eda1c3c568846311ca245c335822905622fac2bf8c7305292bee17888f909a219f43fb885315f60b440208b431422279459e87d103c22e94266881710c206841a4897705ae0ff41ec8825100e040c56a4a1187660aec3bd89e295f7181c5ce8b03039226744ec855904a211c40ff8b9f06c61ad4469844307660aec46a87150bee329c2958ab10e5e1d6c40089ad12fa25e41988afb02922e8c2bb848101d22524508874d171e149a687c55303fd32760cd8c9d0e1e2d945a1850305060d3c44480c11a1a0a5429486bb1815343652b8a590d3d342e66683f50a6a2062684ca5f19d5341e30a840909a20bc43fb8a4d0d9134165cc83509557093c5518bb1155531062e38c4099ab278462783390c2a102426882f118ba2b02648c5ad19220784662873719aa0e22681c9e101521edc3ff86d5125e1ddc44989ad177e2b0414a84d10c2a23e41d282f10af6110439e8661043e1bac091856117e934065cc897299eb2764537804105a233d267fc7b70ffe1b5449789ad19c233fc52f82f111f22b9c2684cff8f6e1ffc36a892f135a33842d68cf90ac22fd417888f915ce134266ac5c719a933f626281b099f712143924cf98cc21bac091829514ae296452d8ab9199e112267bc5e50e7a19842bd86eb074a048c579829499eb0524415870f15a2301c4238cf3987e33025c9c2d711e222344738ab914722e4c3854a6f93b21db43878ad1180e211c5a18c3f0a060a0c4bb83fd104a29bc17e4c3b9686205c430817b18761a7a660cb430b5a140c660805099e32b942684cef8ade10d44e880a90f6e1ffc36a892f13b226b467789d119d533be17888f9176619f4020876d0e1e2b446038847187e2d0c2d685031982336261fcb1f16be30fa676c56f086a19f43e6861515ca3286650829494df2eb45374ceb94ca29842d6810707b20b5c30081f31572215c0284ce98ade10d40b389a70bca1cf4330857b093e1bac1d2861509a219f457282950b6e1fa409185610e521364206814100ca15fc158866b11ca2b44387882b0eda0524168804099cf031463d833905e210d4634856e99cb15ec39e821e95672a9455982c298bf317c40c4ce3924222142514bf397e616ca670c4cd1921337e3f4872909b1337605383e5154617b264bc67107ea325a66dc06306fa24d266cc50300a131065b7865f188133563da85ad19aa014266bc0a90f6e26b41788b03133a27642a981ff173e274466b873d043e16b464881e1198a10d419c8409074a334c1fe88250a060142648c8170dd2324402c4cd798f608142bd849f074a05242048293067210d466281e1080a1ba40288cd5991e24aa669c0a90f6e1ffc42d81490526184c38f851f0402311c2918ac2987f152c3924bef96d6215461f8bee99a3048c14a8a5714b22ae43a18ccf97b218025fac7e9134e16dc5328a61148e291439484d9081a2fd25eec0a90f6e1ffc42d8c470292147c14983fd016a2ae25fac14100ca15fc1588ae10cd608a44728ad915a2046c2c3870f0e862aec5fa83d8999301440f9882505ae0ff43b78613167e31ae16080589867147c1a380b498e7019409181410ac231ca50fcb9d173e0cc40a48ba30aee14e424080a701d221b44a44cc7973e331c4fc89fb04ca283466683f50956093c15c89ad1616287c05487b714c2298c5328a910dce0b0c40c87a707be11344aa88e90d2a1b243fb84d10c2a0e942bd8c470e7a0e0c10f82d707b230ca50fc2f1143e087c4f189e50fa22e946358535103131ae05487b70ffe) (q (ReplayFast.packedGroup 6 0x1b6449b854f019a224c3f48c5714c2297c5238a45193a1dac2b088470e521c9426c87d713ae103461e814100ca15fc1588ae104522b6467f8a4d0eda30b2564c6071496134430a83a50af6110433080a90f6e1ffc36a892f0eee1f34020876d059e066c4d688f905e21bac6348d0f168620740a687e915222a3c5228893193a27641f28aa31592048c14a8a5714d62fac66b8bbf15d208a42f68ad315c212ac5d882b112121b9c2bf80650282103426c8729090a1c944eb8c3d16a604045db80a7196e1ff46434ac9935a292c05487b70ffe1b5449784d111f20bc430387770f9a01043b682cf033631a468789a70b6e2ebc22386d9126e153c06688930fd2315c5308a5f148e291464e876b0ac2211c394872509b21f5c4eb840d187a0504032857f05622b841148ad919fe12ac55b8ad3185b2d0c2c387db069e22240608ae918d705ec6354cff8e4a275c5a189d912122d4c0d981730c561f6c1a4897700060b5c1fe82690156083c3cf806301222eb45a48c2f171233fa62eca4b01521edc3ff86d5125e1ddc4498c9d13b226b41f28a050b12113466b82950246211c39289d7063230f40808c2e98d3206429a8c6907e9343e3038a4b09a2343c3b68885015226b43db87ff0daa24bc47c82f114be066c3bb8893133a2c0c4ec8c5d1496134430a83a50af6110433088850dd626b405487b70ffe1b5449788f905e21fa45308a5f148e29140cd82cf0246158439484d9081a0504032857f05622b841148ad90eda2e8c2c38abb034e24d4262847698bb0a545358bbf15d231744fc8cae98bb26b452580a90f6e1ffc36a892f09a223e41788b43059e2b4c255855318ba140c1414d0f89a226b452580a90f6e1ffc36a892f11f20bc43bb87cd1126267458189d90082343c52580a90f6e1ffc36a892f0eee1f34020860709a218541d2857b0882198437589ad11f20bc43f48a47148a216c0cd82cf133a048c2b0872909b210340a080650afe0ac4570822917d62b645fa89d50e5e2ac42c3852b157630341a4868b12ee0d3c09b82d711e20ff444483e112d21ae441280c10512140c6168a8515920142687c29514d62efc5748b9313f202e46878a4c995f29342a981ff04ca32ba5c9c9ad149602a43db87ff0daa24bc47c82f10c2a0e942bd8ad317de12aa679c9ad156e2814396802d0a062a145d682fc956f27ec55b4bf5935a292c05487b70ffe1b5449784d111f20bc45238a4503361fa439484d9081a0504032857f05622b841148ad9059e1ddc3e680410c2a0e942bd873d193a1dac5bd899d0b0e2aec34588f103b633dc41788d312622174467821f04922fd261fc36d015531a65488c6897df292c05487b70e7a154c3588c9d059e2dec4ce8c0d0a562ac439789d510ba233c10f8a85198131665a0882b0bc531a663489f913f61b9c1618bb119f30dfc12782b898bb134405489ad0f6e1ffc36a892f11f20bc45308a5f12ee0ff4107868b11e2076c67b8ba30eda24d2634cc5d18d133de581899d13b207fc5cf80a90f6e1ffc36a892f0eee26b426887cd0c2a23e402083a505e20b4442d8a630292311e4158c4694df2a7c54949c38fee1b2440c82c313861a52673cb37014d30de59d897299d32dec4ce885f181a2174417855b1261292e0cd8a4b19d230dc3f44ae995d2071261bc9a7186e16da525ca2b149533a65168a4b94f6302a618cc3111cd2de622683df0b121e9c5564cd7903229ac0e2867107ea14d466b4ac9880a29b261ecb7b133a2c0c4ec8b0b12f61cbc558852b187a2b2420782bb0c8a14f45bc4c3d8a562dec4ec8c3d11a624c442e81c309f6292a66bcbbf058625540f088e919231a541164cf58daa03fa5a9cb530e49340e56084d093c70aec0048a0493d71fdc2684cff836618ac67f4b5386f22d4a67fc75d0365331e2958b7b13b21ac42a98b7990ba070c0ff4bd18a562f42653c115139d32763b582cf0c0e3274653852b15621cbc435875b039220042838b790ed60b3c303898d133a2c0c4ec8cc719fe27ec4f58a0f03fe14f415d877b13c533fe4e88cff033602a43db89ad0ffe1b5458189d9125e2adc4ce855303fe27846278339135a02a43db87ff0daa24bc55b89091a06317417888f90812134433e83a5158a15ec42d829508821cf4330821f0dd6048c67a8c9099ff066c67f899d160627642a9890903fe335c0548ce90f6e26b463482f1173e339c102816713a229bc40c853507ea33dc10f85ad19f211042bd849f074a102419c8435198a31641688149028e078440b86e90d3e323c0284c59888215ec1d28409067210d45538b4713a23164020838915ba0ae455183e517de2d446604a6f8f6e26b46348ce7040a27445378c3f13a22764605884719e530fe4d682f1173e276410f873d0af6127c1d2840915e62d1c02082d10292051c415870f15a2301c4238b43187e140c141834917261a2a674cb9f135a339c10289d101521edc3ff86d5125e27642b78435067233a410f8cef05a233ac17888f908122ecc26883a510b605240a3882b0e1e2b446038847187e30ec5734cd799ae2c0c4ce89d90aa607fc5cf80a90f6e29845328cd118d21fdc5728853148e29144e881e1080a1ba46644cd189a218541d2857b08821cf4330821f0dd62fd4668856099af2c0c4ce89d90aa607fc66b82d1135a0bc45cf89d113d2) (ReplayFast.packedGroup 6 0x2c441328ab3014e2cdc5a9884718152d4e48482e7160627644d68b0b12fa1c945a98b2b0a962c740808b0f140a18ec0d785510d312b9e68782cf17f333dc5fc897707fa20945698ae6985330a43ec4ac193c22b02653c90908f2282c5078ca7185d33864d682f1149602a43db87ff0daa24bc67089ad05e231ec1028d0f149602a43db87ff0daa24bc4c6899d160627644158c9b196e154c0ff82d10292127c5f74c9b90561b5449789d9135a15bc21a833908120e9442d8c9b02920b440ff855309562adc12785ed138533866708ac9196d33866778d0f0336292c05487b7193a181c4ce8b0313b215bc5d98435067210241d2857b0e7a338452580a90ade10d419c8409074a1edc3ff885b1a1e2e8c67786d5125e1dac5bd89ad173e02e4168814917f623ac2958ab10e5e27541688b9f149632743b5860716f62674358885d119e334a5fdc4ab156e270c226858907ca2dd45fd81db11e2059428b832b18b133860ff882f11a624c46708ce913ae1c944238c0a962320ac3b681490082216c5a38b1098c7296c52e8af3074a2f725cbc3e515460ae41bf8b97052a048c3758661088215ec1d2840919aa328c19c4b97958a0b0a671cb470cfa10246508c1d886a331460e4bf3910a2e2c52a892117e6338a53ac6e717162954250808904de135448e8c27001533863fb885316f614ac558872f13aa2174467821f150a3382521c447175e16da670cce103c12bd657a896299a702a43db87ff0ade2b9421a833908120e942bd885b0e7a052410f82931056334c1fe80b5157228e4521892b040229d45734a4396821dcc16c88f505ae23c4134876f01b6076c3cf8c7d0122290c5cb8b3f1226318a67fc82b16820d243458003069e0b5c47882691112036c0ed879f018231f40488201172e05dc6314cef9a1e0b3c6778d0f149602a43db87ff0daa24bc3b582cf0c0e267458189ad05e233fc62e8cb71a1e2c0c4ce8607059e1dac52589ad05e233fc62e80a913b2154c0ff8c2d0f6e1ffc36a892f135a0bc447c876d105601045a3867d081210d41d28cc510b605241328c4f195e10d46628aeb176230ec4bb83fd104a0d2416b8557141207840bd8a931516057c17e4c3b8dce2a341f28aa30572328a616cb03133a27642a981ff173e26b41788a4b01521edc3ff86d5125e23e41678607185a010433e8435198a30ac0608889069e32ba675cae5168633dc1418349069e0b5c444876f01822cfc6358ae699df31a45a18cf7050625dc1fe882515ce2b4e542840500a129362558ab7149a27e45694c87893e2fba65bcab71a1530ae0f0817b00b229e45428c2a976f00942e3892a985b2d0c6168503050530b64bb83fd041e338a657cabb17eb21840f04c4f93c2313a5fec68b11e21ae41a482d70aae2d0c1c480251512171c5498b7300e5317605487b70ffe1b5449789ad05e223e45a18b8b14aa15bc21a867d0082221462e89d90aa607fc5cf876d110a2e2c52a8bf9069225dc001834f17fa0b5c1fe8269111206144b1820f0f3e03043e78cdb118612845d080b1062e33dc02c4c5d89562adc4e1844d07be16243d38cf7050625dc1fe89630b660f3424b8aac99ef05ec5734bf9957621845734bfd910a2e2c52a834912ee000c16b83fd04d20fa43868963041e1e7c3e78cdb118608fc1c98a3f16fa2924511812099ff292c05487b70ffe1b5449789ad15922adc6858d0f159212ac12789ad149602a43db87ff0daa24bc55b88f916861fdc167898d133a2c0c2b78bb310a6270c21a8561089a17b419c867d07be10243d383a50af6216c39e8c9b19fe27244ea83d10e5e2ac42958c0d11d6285c29e882f0576234c004844319e627e43738503150a02241418977068e209417e4cff895616244d385b7193a0b3c4ce8b0319fe066c64e82cf16f626741f287e915161ca426c840d028201942bf82b10cd62b345fe882f11a624c442e88cf1982087a5fec2cf133a2c0c4ec81ff17fa0b440a48b4105262dd40a281db03c223c43458bf899e72e8c5a18cf3104a140c1fe8977050533fe5bd89d9017207fc41788d312622174467821f150a330264dc9d9173a183441580a702922cdc1688c9a959331ec10282cf0c0e267458189d90aa607fc1688bef093e2b240a44c2b9686218412a8c2b0fb52b265a1882b0a060a0c1a7888901820a4c4954d0f8336292c05487b70ffe1b54497877711261dac4d684d10c2a23e41d282f10af62a3c5488c57088219843758c691a1e2b245d18cff09a218541d2857b088219843758a4b0152066c4d687b70ffe1b5449788f905e2315c5488a8f0eee224c5bd8ba30656145c47881db19ee14f441785530576234c2558ab7001211d462e89f90dce1e9c1ef844d19ae0a540918561108e1c944eb8bf499ff33fc29e882f0aa60aec46984ab156e002423a8c5d13f21b9c3d383df089a335c14a81230ac2211c39289d717e933fe5d184d10c2a0e9405487b70ffe216c4ce8b0313b207fc67b82d103b60524478816518b12b263038a4b09a218541d2857b0882198437580a9135a1edc3ff86d5125e23e41788a5f0eee1f340cd8893133a2c0c4ec80410eda2b244fc89fb19fe048c14a8a6b195e2ba267fc9ad149602a43db87ff0daa24bc26888f905e22b244fd89f90c0e1ddc3e680410eda0b3c0cd8c691a1e269c2db8baf088e))) (q (ReplayFast.packedGroup 6 0xf1c56e82cf1a1e0f1c5c08a5514de24842d94add8e4a211c6054bfd808219f421a8aa7189e2b1c6628b4317fa07840bd881905062b744bb82b907fa2a8c4b183e517de29540af85b297df1c944238c0a97fb2d0c5fe8389004a0a0a537cb4312c60ff44bb850305052b9e05487b70ffe1b5449789ad05e223e4268856f086a19f467b8bdf108e302a5efcb430d8a01041e38b810e4a2954141834912ee0b5c1fe855712c62f7c5738a6f0b65343e0cd876b1a1e1c3c56888e5180e292c05487b70ffe1b5449782cf0c0e267458189d9135a269c4be8bef139227544eb83d10e5e2ac42958cef13f227ec2d281ff0aa6342c2b784350672341c1d2857b088219843758c751a1623e45d984d1108e270c392844d07be2a143d38a7498eb0bc452285b711fa1fa43358abf18ea0ac2677c72f156214ac56888e5033602a43db87ff0daa24bc3bb899d160627644d689a712fa33bc5228a5f14c231a42db88fd0fd215bc335843505620ce42bf80c500ca08140a08167081a0ab426c80290e5216542b08ced157e1bac5a18661088215ec1d2861519aa332c26884ab15ca33dc2a98295050607fc606875912ee1c04020848507fa2ad4392820f19b533be3978ab10a56066c05487b70ffe1b54497899d160627644d682f119de02a43db87ff0daa24bc4ce8c0d11d6285c29e882f0aa60aec4698009088633ca677ccef196e154c0ff870105e2325464c8435198a2fe25f7c76b1a1e1c3c56888e50336292c05487b70ffe1b544978777059e181c4ce8b0313b226b44d3897d17de27e44fd8cc7148a291c63485b711fa1fa42b7866b086a0ac419c857f018a01941028141081a1364394856119da2afc3758661088215ec1d286151a0e13442a98ae503fe0a5405c82650082312c6754cc797de292c05487b70ffe1b5449789ad05e2331c65b87e9133a2c0c4ec855303fe2e7c05c85a504ca283c50681a30c0e292c4d682f118c60a5405487b70ffe1b5449788f90ed6343c38782cf131a2c2c5598ce30246010463d82050dd62bbc33084410af6127c1d2814908120ce421a8aa7198a30ac654861313ca1f441fe81e1174a20945694cc78ed6343c3878bb315661fa2677cbb30ac233ba631cc1d1932318a677ccef0fd12fbe167819b0ed6343c3878bef12fa291447e87e915a223944d385b70cd60ac4634856f086a0ce4062820502ce0ab401485951606267464e89ad0afe01940a0840d09b21ca42b08abf0dd61984220857b074a335466584ab198e291c30a84d115ca2d0c3038cf705060d2416b876f167e161c4bb83fd12c61a2c47888e707d20a543ac848513b2292c05487b70ffe1b54497890910320b0c609877719da299452f8c3d12f230bc64e8ce917de1fa40cd876b1a1e1c3c56888e5134e16dc33582b10afe01940a0840d09b21ca42b08c690ade10d419c80c5040a299452f8a4b01521edc3ff86d5125e0b3c303899d160627644d68b43177e13443fb8cf70d92214c1418a4d0d160d3c2a98c8711e222240ff88e701820b446158ab9028e0522617c04103d630bc675849915722b9c07e823f086e306c5be8756957f2074091814d052a17345f5834104521c4448b878108c60eb455f8ae982d6232a5dfca4b01521edc3ff86d5125e1ddc4498615074a15ec22086610dd6048c14a8a6b177e2e4c5744bef97de26b452580a90f6e1ffc36a892f05e223e42688c970fd21dac687870f059e2acc40c8ce30a6a01041fa8b971516330a559c19b15a223944d385610e521364206814100ca15fc158866b0b6d2fbe5f78c97935a0bc40cd876b1a1e1c3c5688bb30ac223944d387e90e521364206814100ca15fc158866b0b6d33be56888e5134e1ca426c840d028201942bf82b10cd616da5f7c9ad149602a43db87ff0daa24bc1788cb7059e2fbc2bd83a508120ce421a8cc517f32d0c281828312ee0ff44128ad303c12b9e5c58a550f9e0df426a4d0f9a1e2b9c1678c6917f133861a387d895cf2c0c4ce89d9135a292c05487b70ffe1b544978ae7196e154c0ff8ce105e20b3c3038cef13aa1cbc558852b0e022c4464aca851686140c141834912ee0d3c16b83fd111225a441280c100a22edc02c8d0d14f229b257bc2f118f608140b382ad0052165440e8af70dd62bcc64a4cef9606267464e89ad149602a43db87ff0daa24bc6878ae7196e331c0f58c3d13b2154c0ff8b9f034633841788c7b040a33bc0cd876b059e181c4c68b0b1686325c64e89ad149602a43db87ff0daa24bc5738cb7168630f467082f111f233bc0cd82cf0c0e19f421a8cc5156630ac0608889069e2fd43ed4c9780821db46058c9704ca28345078ca718c6211c14a81230dd61984220857b093e0e940a4840905260ce467f8aa7050632a45d280250fa1325e5818c9d135a292c05487b70ffe1b544978cb7168630f44ec82e7192e0b3c3038b0b16a627844f889f719aa2aac5628b1d074a17b414a857b088219843758123108e1c9459580a70ffa0a0c4bb834f07fa222441280c1176e0e2439b8cc515a607825a9c9ad0f6e1ffc36a892f196e242417889d915d62ec456386e7185e211c40c853507ea2e5c5458cc39686140c42a8cc2985f2d0c3928101185e2eb4542850319852b1e54683e5158e0b0a559c6d5125e26b417888f90cfa313c6718b03133a27642a981ff0c1a) (q (ReplayFast.packedGroup 6 0x31563f48c551785261e4c386371031261e45c89869563190c0498af78a0a31b625785fb18d92b960a68a4d949a2b945758af697df2bac1784a4d98d22b924c3c36b0b6204e432180930a0a12bc2fd8c6d808a1aec5704c0b98161aec2948a2d05292b5e56b819a9817302c0cd4ccd8ce233342264acb97d60a525e0cbc118da2b2a5e0ca2b05292b5e2238ad69597302c0cd4aa195962a82661ccc31782261c4bd8b969987260c66d88fc972f24cc56c4cdb99b62e5c06b885906992e5e5cb87dd0f66035a5cbc00110e60d3266dccdb172e00042c8834c972f1f7418f80d699b7035c0b1834c99cf00cc3784ccb97560a02567cbeb045228b4515862f122e213c56788fc97af0a744eb83a9100626fc3978ccb17ad270e5c585b29793296c52b8bc899971cd442f802c99472e6452e8a57026a2dc43c44c4f989e328a62bcb8516862dec62b87d495bb17341a04aeb940628044fe8aea96232eb43674acd959a09da60eca35146e15c255ecb7f04752ebe597810113a608325e1c19b088e2f0c5d78abc97bf28ec542819d05fa293c0db4b3994be29943b14cb78da62d3c4614bb3922e15a2671c8d30d6a273a67bcb870acd2a963bb892e95df1b543ff4c85990a0b0a55fcb9514b2296c1594c4b970a2aea5e4ca850ec52b962b78435067203141028167055a00a42ca881d0eb21bac14a866115ca1104268857b0c2a0e924bcc0ef085e1fcc41989791541335e4f08aeb95d6319e5638bb8999b319c6664c7198e215fa622c3e50dce1e9c6224aad86521bc413b4bb194aa2e2c3e74bbb94b6295c54585d30ec52b8e5018ae317760b0a56fc1e70ac12b86605819a955f291c5228329155e2b844278277159e1bc456f88fc95472a44547824f15462ec45564c5581ce3152683c46906bd315e5e587da9583105c5a8889e95cf2e2c5978ae699db2a1413780891239301e542826f117a2472573c7f51652152a581cb430fb62f2c56d4bcd97fa2f3456d49b596fe264415f4c7998f2076a687cd0f0d8a26d41e38b810336292c3b582cf0c0e2634581897d15ce27e46038a45152231a447e86e70ade2ec421a824f067233b40628041040a2b044fd80a90f6e1ffc36a892f0eee224c634856f086a0ce44fc8a910dce315c4d682851a0e1e9c1d283df0af611342208cd70cc20a543758123108e2d0c2818725050629544908bc895832b043f48a4518960ac42bf80650282103426c87290ac22e743b6839d0e1e30dc5778abe98972e744d385b715c219ac11488e517d62b4414a870f189607e461b4ac1958231a45308a5f148e291449a83ab041e0b5c1fe876f0c262ff414a8b3f02461bac33084410af60e9430a84d10fee214c67b8aa4980f301c687898d0c0e0b3c52589b515ce26b417880a90f6e1ffc36a892f1606338c5d98cb7050a2d0c63d820516722d0c52b8a59040203044448503069e0a0a59cc29502461bac33084410af6127c1d2854308120ce4553850305060d241a782d7111225a4060892b00b22edc149838914da052461b8b3908aa001420a848099c7343c36282cf1496066c5c083c715ce338c020819b17be0ff460e8725108e302a66ac8470e492a9602c82c103c1326612785ec97bf2d0c4bb85030505307652a8963124216ca603cd0f0d8a26341678a4b03362e041e389b515ce338c02089ad05e22c0c1ce8c07173a02a43db87ff0daa24bc63d8205176632dc1428c371839301e0cd876b1a1e1b144c682cf14962e041e389b515ce338c020876d0e1e2b44603839d173a02a43db87ff0daa24bc4d682f111f21344581884717be32dc1428c37193210d46628aa497bf33dc5ef4ce381521edc3ff86d5125e26b417888f90cfa338c5038435198a2d0c66a896302862a4c56e8b1094df05ec3d288a096231c944238c0a954b281c4fd8b4319aa050c4b188190a6a0fd454982c306fe2a9456e8725108e301c568870f162220ac5374cd587fa25dc141817b03c12b7652a85b302761f3a573cd0f0d8a26d41e38b810336292c3b582cf0c0e26345818ae7151e0f945518ced00822b743f4897d148a23f44d385b7160626b45ce8c690ade10d419c80c5040a2a3c1f28aa30eda11b41ce870f15a2239433582b10afe01940a0840d09b21ca42b08abf0dd62bbc33084410af60e9430a8cd5199613444e184ab0bda0a146734add98d2298452f8add088215ec1d2861509a224d410783fd12ee2d0c67b828295bb1fa462b8a6114be291433086eb103a2b74091829517d608a457082b10afe01940a0840d09b21ca42428cdb0e492b9e52589ad05e22b9c68786c501521edc3ff86d5125e23e4671804109a22ecc40c853507ea2e5c54582cf19852b0662b8a6114be2b76423872519b72d0c66d83ab041e0b5c1fe896912ee184c56e4ced98d215bc21a87e9134e16dc5238a4501521edc3ff86d5125e1ddc4d687cd0cfa33b43fb8ac10c2a158436489c3074a1ca452685ed10b613641428b43081a0504032857f19ee0ac41418ae10cd6000c1a7822911ca09a44448ad915a21e7c060870f18b2052453788c3145e0162537cb9d0c1a339e673897295bb2edc56e88a11a1a016453f8a6c95bb05ec5368bfd94ae29641004c1d99322bbc60e812305292b9e4d68a4b01521edc3ff86d5125e0bc447c82cf0336343c57386c5078e2e045fe819b1a1e) (ReplayFast.packedGroup 6 0x26cc6bc8c01159e327c630856118ed37066388c9f1b81372651e8a3f1579371e50089fd1453326466e8a8d177125e64bc8a290c3618bc0a94a29944a28a456c4dc59af22b426e1cadd15d137062b08cde9b7f2d7c6cb4dbd935a2ab26ddcd8318012aa650089fd09562aa26dccdb9136631826dcc9ad15992a8602f8473106623f430d82590ec21a3c5504bd797162e8c5eb4b03970a2c0a5f9cba317e531364f28a81189930de02f8473106623f41ca8c369b6f017c23988330c3601245504a31965e2e2c1bc854a98d72e446354c2196f62a146104a07940e04fc46b8a309b6b2c3c06588290c7527064e085f1081e240a6d9ca070e9e113c5184db18e9e1bfc05b4a0d961a068c5064daf938209f44814dad940e02845184c2b83a630aa5f4cb8516ce28ec5a18b7b0ffa2fa41414a6f96862e145374a13940e174c5094b7d947e2df40904dab947e2df42fc4ba9975216126d4cba902e12e3e5c78a590dc92e865d08a610161369e4ed8b9f066136965978b8b0d51368e5978b8b00c136865978b8b0751367e5978b8b041936765978b8b0a95366e5c58a5509a936665c58a551129365e5a18b850fb5307e5c28c1e9b2b2e145a182829b272e145a182829b232e145a184dc984b2dec6124d8f80be11cc419862f186d2fe64f2813f108a2fe26c6c9e508d2157c5fc4d8b93ca0d1c1108bf89b1327943a786b917f1361e4f283bb17f136164f2814b17f12b963f481b315ca17343424add8fd22b9456e4c61833631842db4a439486066a574cae90335360e0cd82b1065136060cd8447097135fe13b870f0b36118a568c2770e1e1bc4568498784ee166c0944a1b85860f9405386e71436261c08884be930f1da44c34cf999f20b0a6bec2c3065a0b32553c38900821cdc3e64cef87120bc45538cee9af70e240208aa70cf9314662883889887310c1c44b4785e201045a3840895e30bc421a8cee996732cc1784ab195620b741784c6d8292087c636885b01fd2bde57b823d0291313e0a48c4f15e12a8e55185e5043d33d610f8cf518d9327e14a8c9f024535e601985b69aef0f9405385890e91326664c80a698f731ec2a184809aeb1a942404c91903232440f04cbb997620626b9c81900a602026b8c85303c1331666281e09adf010421a867c949b01043fb87cc99f7293467d49cf8d8e15644e74d6d8aa2008a6b5c551123d2a4e09f8787152529b609f84ed14d935a609f89749acf11a40da8a6c9acb11a41f94d63868e0d745364b3f868e02f459f4d61868e1c7a6afc0cb040d281646387e5140935764638841139d356e463861c94a713a43a58a52949313a42678a489ab313a40c88b3e9aaf13a43a34d5589d205f26a9c36d0aae2a4a6a8c36d08b2047a6a7c36d0e1a29224c2c36d0e6226126a6c36d0951352e1b681849a930db432d4b1d8ab6005c58e4d478ab61c726a2c70f04b20b1a6a1c70f07e2118a6a0c70f11ca2b425d9c8fd0c360e540a9497991fa186c5d989789a7f1d3c41f8a929a7b1d3c0088a6c96af1d3c4558b569a771d3c28e8a529a731d3c1388a489a6f1d3c3078b3e9a6b1d3c20d4b318d1a2cc2699c0dd140934c64ae8b1c9a5f0b9c58e4d2d8436273a695c479139d34a641c87c8982b154c60a4d2782862a4a692c2eb1525348e23d8a929a431fac5364d1f901e294a68ec1971491346e2d78a489a3322445244d178b522cfa68ac1c51125344e3db80a89a230fc40944aa189122a8261bc84f15430f145504bcd97222f32660cb8519812ede5c88bb697c72dec5f14c41972227945448c40970f2e1c59481d109a6159a62ccb7f18b12e665cc8c3697372e6c4084ad597320012508cbad03ed31ce5d1806299172e8c1844afb972a0aca658cb950891287e5ca874299072e043374c1196f6226265ecb7b0fa933665ce823093d32e0401a4cc997561292668cb9908f928265d5871698772e643c44caf97320512616cb9905d931765bf809099a72e8c2514bfb974624d2564cb9b0ff52ade5cd80f899372e441d04ac5972224aa555cb9104012d4e5c8805899ff2e4429f4985930a10b2653cbab12712fd65c38226992f2eac2df4b939756034a60dcb8112a5321e5c0832a977f2e8c4a44ce997460732617cba30a1530f65d1837498272e640d44ad397560c2a654cbab0c9d30ae59087c095672e8c3324c63974600b2506c9e50fa133ae5bd885c998f2e5437d4bf9968a01ca64acb910d3d33ce5bd819c98eb2cbc63a49c394aa270a5d7cb8b175d30564ec81fe9a1b2e446864bfd97222ff2632cbad18c92aee5c28aba98fb2e6463e4ac197562b0265bcb7f196d2cc65988c14942f2e643ef8b1b09c1336e66d83a6956b29545b089c2981b052442d87fe94eb11a42c04c7597160184122854a99472d046514aad959e14bc55682b1033532ae5c3875c955f28ec56d4ce7970e1172685cd0b06821c443c083ad02d6066c4658acf0a5e26ac4d8827719ce16da565cc550d761fa40f385290ac22b2c394822909b22abc2068cab03352fb65a18b8517d92fbe542882298070d1c3764ae79006274c5734c3989021ffc35286d492ff2cfc1b6876e92f3175414d842f12f225fc4bd8c3892f3300c4bc4ae98e221e041d68ae89547059c627c20518f731ec0628339189e0ae4551843517de15ba685cae50b9a1fa2677c3390811))))) (q (q (q (ReplayFast.packedGroup 6 0x397656e8ae915e60e945ce8acf145a28ac66f8dfb0ac209840c781e71a3a39246898d6915de32cc71080f7127e021c6068d75190a2dc44048b630bbe332a730cc5f19f227e45dc8ccd18d22bac5ce8acf1cc227244e98bd1150a397472f8def18462c847024e5d95ba2ba46668acf1ca631c466f856103ce344c5778cb31642381472d4e6198be2b745748ccd12122b3c7308b9f1cba368c6d08b19162e2cc44e689ef182a2f4460088031af1398662f8cf913f22ee456e8ae9199a24246348af3074a2e745678a2d14ba28ac52b8e611cc62bcc1d28a2d1456394c6388cdf0ac2079c4de8d1a9cc738842d08e531a9e3924638838307562ca466f8c7d1b4615845d681e718e6344c0f68aef181a1eb46ba4e6198d22bac6598aef1a26079c2b08cdf18e2394a72fc5a51c81308e5168a2b18e2337c2b081e71a262bbc6598e21180e293c68e4b2199f227e45dc8b211666321439d8b67038e37da72ecc5f19f227e45dc8add15d233346348aeb159e2eb427f8e5d145a28ac6118c7119be15840f38d1315de32cc7108d19184e301a611cacf14b6295c6f78afd182a268c4d0826f150a208c611891c9cbb394c6388cdf0ac2079c6898aef1966396e7108e558b4239224e7cb9d1c2238345678cf11bb218545f883a51926273c6788615074a324c72a8a5f1b86394c6598c7115de344c0f3856119bd273e70985a1031e370c7298c711aaa2b746fd8ae91c92337c594856103ce344c5778cb314c22a3c5488b79121233745dc8bb51b56368c5d6801f18e632642a68cbf06e2273a6d5ca5d14ae27244e98e3517a202d45f08a190d5631f46398c0d175a2cee1fc8b3b166133765ce8a5d14ae27e471a80b517c228643558c7d18e630343cd82a519b938d651d8e349aab394c6388615074a324c6e18a5f19662bbc68981e70ac2337a720cafd134230524dfc9091c7226fc6bc8c011c8236846d289c71c872c5c60a4e559caa079c6898aef19e218541d28c931c2238346ec8bf11b8632cc5478a9116f239540f38d1315de33c430a83a51926370c6598add15d22a445478a611ca238447068dd917e22e745678a5d14ae289c7218c011af2355472a81e71a262bbc6788615074a324c6e18cb315ba2ba45678e43180235e46ec8a91151e394c6388e111c1a2fc45ce8a5d14ae27e455b82611bf626fc06c8c0d147631f46198bc89aab2ee45da8aed19f6098472480f7127e021c6068d751aaa3262576c90915222a3c71c89bf1c7618245e84ab795de33c430a83a51926370c6598add15d22a3c5308e111c1a37645f88b9d159e297452b8a271c9203dc49f8087181a35d466e8d5598fa11441c18d5519722adc57682b71b55390e72a81e71a262bbc6788615074a324c6e18cb315ba2ba47288e111c1a37645f88b9d159e297452d8e4319f6098472480f715fa39145ee4e4392122a445478e391c8539665488a8f1caf392c67c4e558ac23942725ce4b1779394e5678e4f178939465678bc519be31c4727cc61134e37ba726ccdd1932392e4fc8bb89c93253c6bf8d431c8f269c6bc4e45934223ac60a4e439c8236846d289c713a62c5c60a88eb17a1390671c89091c8238e44518909134223ac60a8c6316362c5c5108da3177227247028bb49c832f444e981011b462ee458c8b17176a38fe05c8c151c7b27345984e3b93a6200c6d049bf9c72228c4848c630b9e26fc5dc8da11b4a2ed44e48b19166138e627f83191c6f2ee45da49bd9a262e7452e8a571912286463e8c0d0ff226f46424ce394d629a47114e3594b6295c5428762939f296452b8cfe937b296452b87fd19352f5e4d8899b13ae2cbc5eb89b1135e266c4eb8b2f137626f40f48da1041604f41708d5b161627044e785e71c692f5e67586450d4e24c46af8d5b012a368c5eb8b15116e338a71ac8b718c538ce6468d929c632ef464286cd16da071c6d984db1725335e6788a6b14d213fc18c8cd7198a3142717cc711b0538b64d889af145a289c70c8bd1133633ac3b58e2b931e30da714ca5b14ae2a143b14e27945a2fac5138db7976625f44c089831b6d38964f08cc5154d388e4f08cc518a138865358dd49c3f32fc5fe4e1d98e22b7e6898adf19bd386e57983a515c22bdc6068dd19ba232ca70cc9b1135e28b45138e15132e385e34b8c369c2b27540928cea9bb338445358a691bb1384e7088a6b1ae22932708cae1154a2ac45778dd09c1f297452b8b7519a1383668a8a6b1921382e1268d909b1b2a240388d8c956f297452c8ab69c13299c6284e0795d615ba702c60909fe2cc2701c4a11b3538064308d909bff26b44d98c61159937f61bc8d9e9bf733ec66f4df9951e34626fbcb9318520bf266cc5ad12392b566808ad5082a33626facc61159937ce5f88cba9be3173c61e4ce397a2270403e8ce29bdf360c6004ded9af230026f4cd831bd137ae5218d81134e2b326f4cad11bc235026f3cd11129e35e44d389869bcb25f44c08de39266363a6f0c9a718c12ac65528ab115de377e6898aca9bbb24244f7860909162cc458c8da29bb72cf45064b7989562de26ecc9e11ae2310a6ebcbb513fe2ee26eaccc51add374e5ff8c529ba3344c6de4ac98eaa2b22554caa914062fc26e7c9db13ba33a43488c2e9b9b26b46c08acc9b7b079c53d856118ee36f26e5cacf1a79370e4d68acd1b86) (q (ReplayFast.packedGroup 6 0xe946898aef196639cc709885f119e39fc6724e7d9aaa38447068bf11cc2355c4d389a9135a2e7472d8ae1159e28b452e8a5717d6394c6bc8c711a222aa45d989991cfa39d467d8e509cfb079c5658cd5196622147248afd182a2e7c70f8e7d102a39e463e870115ed387668981e69aab2e746788c69145a28ac70f8d189cc3398456f8c711ca5398673081e70ac2394c66f8c709cc3355c4d68e611aaa38747098615074a3a1c7088e0d17e22e7452c8a571a262bbc6598a5f151e2a445bc8cdd14ba295c5828e35181933767228c1b016a32245554e1d9cc239cc5778e1d1ca535567308615074a3a1c7088e0d17e2355c4d68b9d1aaa39547298b2918e22aa466f89090ac2079c6898aef196629845478a9119ba2ee45da8dab1cbe368c60d8bad13d139867438d57139e33c46348c5f1cc2333467c8ac71c622ef44848bb91ca631c466f856103ce39547108181015a346c6898af3074a2c145dd8c0c9a37391460a8bd1138e346a72ace5b1caa2b3a743cd571d0e273c55f81e70ac2394c66f8c709d1f26646388aa91d1a39f473c4e8d973e13dc60a8b0515ed3a2e0f3856119be31c2717cd1119be38ba741ca4f12392afe30a83a5134e26a44d68b9d1cb628b45f58d1315de32cc52f8a611af234445d98e8994b2295c7448d130216339452c8a570b5a2afc1258c8915553a2660d80b519122aaa721c90913ae26647218da29d0f33c46348b9d14b228b45158a571a3232fc5554c33973e13dc60a8b05181939f652c8a571cf9282e62f8ccd121233e44d48acf145a2fac6888d4317662bf459489d7133230546d18c751416319a6abce5b129e2b3c6f7898718e2355c56f8c331d0e33c430a83a51926370c72d894f130e355c5678def18e22b7c6198e871d12396c4a789871aae2b3c6f78c7115be30cc0c78cfb1d053a267098e891d0e33c430a83a51c2238345678def18e22b7c5f88b9d1cb6253c52e8a571ca232cc67d8a5f15222b2c1308d131afe2adc07b808713f230345dc8c7d1932045c5b1830116e235a41b88b929d132bbc68981e70ac2337a743cacf1bde31c456f8e5b129e2bac6348c5f19be2bcc67c8e5d1bf615841d28bb904c2063c0f389f91afe344c5de8aef1966388407b8e8197763032619cc3319e218541d28c931b863a046198cf1159e37bc6388cb315de344c0f3856119bd3a1604c8cf29d072b3c6f78cdf18e13a066198cf10c2a0e945678def18e238447068bf11552242472d894f130e355c60089cf14b2296c52f8a61159635e46898e811596344c72d8acf15222a3c5308a5f186633c430a83a51bde31c47088e0d17e22aa4484894f130e355c5ce85a11afe2ca466e8bb914762ed46d58da3175a27a45e44e819c26060471d8bd11476144c6728bc9013218045ec8a1e93d331cc734cbe10d5530ce5ce8a59145a28ac52b8c691a3232fc5554e359c6a30cc63e4d57959e273c6ab8e271bde31c473489e919e218541d28c93173a344c5778e5119f639d4709885f119e339473f8dc319652b7e6ec8ce31ce62bbc56f4e7f94b2296c52f8a61183618042d68bd915f539d66898aef0c2a0e94649837d1b8632cc52f8a6118e6387c2a649e9973a28b45158c691c3e346273ece7d01692f7607b8bdc9aaf2e2c5ce8bfd0802355c4f48b651ce939f66448aaa9cf3296c52b8ab89837296c52b8ab8939f273c60d8e791cf639e44d38e5b1af2344273dce111c1a2c845f88e2713ae38ac3588aa918e2394a737cc5f19f2368c63a8e6e9cd72d947354e799836273c5908e5b129e261c7138b9d1cef275c72d894f130e38447068bf1159e37bc6388aa90d6230046bc8e2d1afe2d9473ac5031cc939ce5758c69196539c662f8cf913ae38447068bf118e22aa44848b2918ea368c737cbb9158e007c2818c8516ce3992736cc6914b228b45158a571a3232fc5554e5b95ba2ba260dce5318e2306c734c1e70ac2337a60dcc1b19e22e747344c1b8c2a306c1d28c931b85306e6898aef173a2b3c7288cb319f6297c5308add15d2306c1be8c731c3e153260dcc1b1c922d8472d4e6b8a063992734cc6914b228b45158a571a3232fc5554e178ed6385a733c5ad1961396e2818e6594b2295c7198c9a9837273c5ce8b7f1836387c0874aa99c2238346668aa918be337c678856103ce344c5778cb3151e2a445bc4b21940637646718c6919662bbc68981e70ac2337c6388e529c5726644d589a9145a289c6758c9d1c55273e4e78aeb18d22c846718cb315de344c0f3856119be31c47294b21939e317c56e8ae918d22bcc1d28aeb159e2c845de8e5318e2337c2b081e71a262bbc6598e65139e2bac6348b211ca631c466f856103ce344c5778cb315ba2ba45678e311cb6273c5758c6918be2c845de8cf9158e2ee47298c7119be15840f38d1315de32cc66b8af3074a33344518909173a2a2c5dd8c0d01b21fe46318c8514422db46d28371163e1b346fb4e659bf609840c78e491c4203dc5dd8c0c9397272c60a49bd93a6346e0808da0977728ec5ce8a5d14ae174c63e88151aca2eea718caeb18d2317c5de8e5318e2337c2b081e71a262bbc6598af3074a2e745458e631c4203dc0438c0d190a174c5b38e309cc728b45158a5b14ae2f9c6b28d18939b02d470d8a1918f92c864e78c5f19f231a457589f91772398472e8c711ca5) (ReplayFast.packedGroup 6 0x2bbc6728cb30532144c5478a911c722efa658ca911c71374670c8a3b14b2295c6e88169048e38a405a8c89155537465678def1c3234a451d8615074a324c6e18c71150a295c66f856103ce344c5778cb316721bd4527850305f933d630a83a515c233d46728dd09a532b3c6788d291bde32c46788c7119be15840f38d1318d22bcc1d28e191cba144c6728a2d1456346453a8e669cbb33c46348aeb1c3228b45158e211a3a398c6118a92996338646348a2d145634646b28bee9ccf296452d80991ccd2f6e52c8a5b013216b46798bdb196134a66948e1919e231a45168a2b1a3235945f74e6193a62ca46d14bef9476296c52b8bee9a5333c462f8ccd1146338c67c8c691c323a0472d8acf145a28ac694818f1bde300468c8d1d1c4231c46bc8af91cc2337c2b081e71a2639745d68ce319e2317c5cf860917d62ef45aa8a83140d39766568bb9158e25046428b5f1cb934a66948cf118d22bac70c8acf145a28ac6f78d1d1a9e07546418ba31cc6308c5494e5d838e364a5f5cbad19e231a457983a519c6317c304846b177a30345ba8e0f022e2a0c5034d2999e2317c66688a3121231a457983a519c633e470c8e811cb62b3c5168a2b0b4209847298e21180234646388d791a0e337c6fd856119ae079c71d8d1317a228ec730851319e602646724e61977e2acc2e78e609c3338644d589a71352396c5678d791a22389c6948beb17a2396c70c89a71af2344471389d5159e2f146308c711c22383456f8bf115521ac47158e5d135a2c844428e7f03ce158466f4b2197d62f4472d8e19134e35e46888e2713aa2b3c5e28c6118e238447068adf17e22aa43588e2b1cba26b45168a2b16422fac5e88e5b1c32269c6bc8d111c4e27545678bc518c231c47088e0d15be2fc455486b11c5626b472e85791d1e26b45778cb31d122b2a747cd13159632cc7474b21990e39fc28b8acb1a7134a670b8e489c332f747138e5b159e30046bc89af136238646948b209c33385c7244d2996c2387a590cb211cba39445ee8e2717d62f4430a83a51926396c4a78e111c1a2b3c5168a2b1bde30046e18c711af22b7c5f88aa912122b9c6bf8d2917d62f446388e111c1a2b7c5f88aa9121238ec5d68e5d0af238646598aef1a26079c2b08cde9a53321c73f8517159634e270cca5f14c231cc7348c1a964339747288beb17a22f7471389d51cb6253c7088e0d159e296452b8def18022c846388d7917e239d44d789b1024a200c55486b11212385470c8e3b1b3a265c6bf8b2b041626446948a151cf62f7473b8e269cf7321c709810f09fe32fc514860d155535a6582870118292fae5f589ab134e26a472e8e5b159e2f146bc8c611a2231c47138e751ad22fac4d38acf178a318472d8d791a22389c4d589a91cba39ec64c8c711cea217c70985791d12079c2b08cde9933385c7244d699ca235a442f8e13110a385c7244d69934e2b3c5e28c611cb635e468889ab135235a46388e111c1a2b7c5f88aa9114639d44d68e81110a2d847098e4511d62c145598cad1932344c0f3856119bd35a670b8e4899332eb47088e0d18e22b7c5f88615074a2bbc6068cb3151e2a445dc8bb5128232640e38ca3026a2dc408b8d6917253a264d68615074a344c5778cb314be29847444aad88d634025f5ce5d17ba389c5f5810b10be18541d28c931cb6253c5678a59145a28ac52b8aad1cea384c6008dc31af226bc4d88e171afe15e455584010ee62f6457d8d1315962922556cc7115592bee30a83a514b2296c5778ce51966298450f864b15f52fae5ee8e2717d6396c4a78acf1a1630046bc89af1c2e35fc5b08e1e97d739745ee8e271d0239445f58e791cb638447068acf1ce637645f88e7d18e22aa448488a31b9e32cc5478a91180238e46bc8e3b17ad39e65778d1303ce15845568cdf18e12fae72e8e111c1a2fac6388adf17e22aa43588e751c262f7471389d71cb62b3c73b8c011c9238b46bc4beb9bde2b3a73ecdef159d394667d8e509cef15e473b4e759ce639d466f4bdd9cb6253c4c34ab795fa39126abcd9b178e382a72eccf118d228ac5168d19197e140c6864e1f8a0638ce7198d0c9cdf093457249899b26289e6468c949c2f28b45138e169cd7344c6788c6915e60e9462f8ccd1c8a2c14606882b1cd526f605c88eb158e2f444de8bb8954333c46718a0b1b0626ac4d48c5f199a242410a8cf91cb6253c5168a2715fa2ca44da8e711542262460a8e6f173e33c46718a0b1b0631c466f856103ce344c6348af3074a297452b8701181a0e7463e8e1f102939be5e889d3139e39bc2368c849ce333c462f8ce319f2333448489d7139e32142368e709aab18d45fb8e0a9cc32ee43048ac6939f2cac63a8da31772007c5634e819ca63a0456f8c709d033a044e78e611aa93a067088e0d17e2394c6388aa91d02397430a83a5139e39846ab89ad173a396c5678a5d14b6344c5778e51196639cc67d8a5f1c26098455b8e491cbe2f72740c1e70ac2337a72ec9cf1cc2355c4d68e5b159e33c46718c6918be2bcc67c83a51aaa38847298c7119be39746fd8561177209840f389f91c92344c5de80f71d0135560c78dfb18e2394a4e7c9cf15be31c472949cf9aae273c6aa8e7d1ca631c44d389a9135a396c5168beb1af234445d98e7f03ce158466f4e7595de38742b04e7f8c2a))) (q (ReplayFast.packedGroup 6 0x33c46348af3074a317c6668e4518da2c242e98e0e942737bc6388cdf0ac2079c6898a131c6531b645188eb1ad2318c3968c6c991f261c7134dad914623ac4e48c62937b397462d8be31cba316c4de8cf119c62f9c6d68c5f191e3214740825d14b6295c55c8b9f059633e46338ccd114631a457983a5159e2a146cc8ced123a268c69285ad0ba631e46728c0d09761fe461e4c799a26079c2b08cdf1c5e31c47138def119e30545828c6c9b33296c52b8a851046097437a8cfd149e366439c891c991f26f46788c691cba28b45158b63138634e433f49bd99e2317c666890919c633e44de8cf119c6317c67c8a85191e31c46fd89d31ce231e41bc8101163e2b945dc824d04de071c6c88bf71239323e5678d831bde34444d489ab1c4e323c3068a0a937b32146698dfb18e2394a741cbe719e2317c666890919c633e45708acf0ac2335466f8cd718e23a0c4de8dee9d0733c462f8ccd15c22b3c2b08cd519be38bc6388e271c8637ba647ca5914ae2a146474dad98b639745f18dac98cf25044368c6697c72a145f78be30dea0a8c7414dad99e2316c72e8dad1d0209742008be718be33344518ce319f2296452b8e59190a306c5cf8a05173a2aaa72cca851cb128166568ab3177225045634dad97ce33c462f8ccd12121ac46718cf91b5a28147178cfb13a6335c73889bd18f2040458c8b171772305471e8ac69b5b2f9c6788c5f199a242472d8acf1bde30046388dfb19ae38ec6bc4a93973e318a61dcca318192dd67338ce499472f9c6788c5f199a338c52e8a57194632146948bbd16ea20ac61d4c7997ce33c462f8ccd1212274c66b8da29427344c72d894f159e021c3fc8d7f1426303272ccb631386002c613837105f939c65f38cf118be33344848cd71b4134a630489ef128234a25f3ccf118be338c7108e6d17cd34a65998b309cd3296c52b8e6915712f9e7108be719e2317c6668d291ce22f446b48c6915e60e9472c8c79173a38845428d2919e2317c6718c690d3607e46428a931b0631c46d68d291c4233c462f8ccd1212338c67c8e5b129e2a844e78d4513ae389a6d6cdfb1d020b2c6d68ced1a4939666068d1303ce158466f8c711ca539c663c8e2119e231a45708a5b14ae39c45f38e591ce238846948cf118d228b45158c331492097272ccd1303ce15847178cdf1c4e31c44ea8d831cb23354740825d05962ae4676899c9ce331e47108be719e2317c6668d291ad238843588c6915e60e945678e71073a3882738cc0d1a26079c2b08e2f19be281463881c30eda360c7208d42952726ac4d48acf1a22350c70b8e2699a7274c4e74c799c4234a46788c7919a6344c0f3856119be31c47294c799c4234a46788e5d18f233c463486f517c2293c3558c07152531e66198d1303ce158466f8c711ca530ce5428c6915e60e9462f8ccd14b6295c55c8823134630ca669cc5f199a35a44d08c6915e60e9472e8a5d14ae30cc6698c0c9cdb39b467c4dad807a2dd46d64cd399a631e463e4a0b9c2e350a72ccd291c4233c462f8ccd1212338c67c89cf1cb2282a6b4c9a11ad1281671389d51c5738ac7134d299c422f9c6944e6d90aa22f47254be799e231a45168a2b14b6295c68c8a491aca309c5f38c071a4930463b68bcc9ccf399c04c816d17a63042694ce211a52396c4a78acf1cda37bc4c38a051ce2389a502ce191bf539b67108e5b129e2b3c6bf8cf10eda39b24cec42b1a493a066788c69145a28ac5244e5985aa3212647c37105fa323c67f4a9399a610ac5494e1996be387a694cc711bde2b3a734ce6919a53996281876d1cc9395666f856103ce344c5778cb3151e2a4471b4e33977e1cb46724e5d9cba38cc5e88e551c22383456f8bf11552242410a8d291c322bf472c89ab135227644d68e811652274c73089b51b3a28c463a8ccf04160454585899d1a5630545078a051a66278c0dd8db5046a34c46d38b371621397672e8e509c6734a470c8e551c22383456f8bf11552396430a83a514ba295c7208701173e140c7198d0d169e2d4416c8bcf19a2386c6068dde9cab31c47294e199a52396470c8e111c1a394c72a8e6318e2394456f8bf11cea2aa47098909199e38146948e591c32394c6388e631ca238447068adf17e2395473a8e13199e2aa44518615074a3a044758ab30a2628ec5ed8a209c0b2f444e98da31646396c5678ae5049a2fbc12e8c3518963922510ccf519ca377a667c9ad1963337c2b081e71a262bbc6598a8f196139666948e19145a28ac6788c6918be333472c8ccf15fa39145f78a4904b9333e72c8cf118d22bcc1d28c5f199a228c4848ce319f234a470c8e811ca631c466f856103ce344c7318dfb19ae26f45598c3d097633944e48e67199e2fba4e4c9091c8a2c6c58b8da31b4a27245108e0518cd398e72d8acf04c2392272cccf118be34a44d389ad1c322b3c5e28e2118c231c456f8a2d1456396468e8e6318462a4a694cd291cba39426e8c08902be0c047264e5d96be387a694cacf1802396c6bc8d2913a63972694cd29159e37bc6388e751ba2384c72e8c711c22383456f8bf1155224245168a2b100638ec6ce8319087613fc58f8a29038e364c3458af91a7237e46584e5d9c3228ec5e889b31a522b3c6f78c7115be39d46e88e131c2238345f88aa9114618541d28e8119be15845ed81e71a26) (q (ReplayFast.packedGroup 6 0x34ba535cd81159937966f28c0892f337944bc4dcd980a3732708ce1114d629a47124987930e39bc72d8acf1c4e39bc72d894f134e13e46474e279af2344460085d71c4d261e7378e5b159e2f144c38bdd1c4e39d45ee8e191c4d39d673a8e6f0e6a384c7398aef1a26079c2b08cdf18e2394a73acd7918c231c473a8e130d8a300270cce6f1702396c5678e191af2350c60083c71ca2248455a800b197e29624c3ce6f1cb62b3c4c38e2119e231a472d8acf145a28ac7248a49080226f2710ce210e6a1b146bc8c00930f396c4a78e271a2235e44d389869c3339bc2188e191ca128364f68a0c982b0b4460a4be788ee322a62cc9ed1bb531fe63f8c5896b32d645f34e1f989613f465e4e6f9cde387a723c50305f939be5af8e6e97bb396c6888e4717b92c5658a8b131a5539be7378adf18e2394a737ce6f18e2394a737ce6f1bde26b47088e0d17e2338c7288cb117a2274c5548ccf1212368c6d08b19162e040471f8e549cdf37bc4d389ad1c2238345f88ce31ca232c45e889d3165e396c7298d7918e2344473a8aa91c2624247378e2713322f8c6718cb11bde38447068bf11ca631c45548e5b134e35e46888e6f14b6295c4d68e2713323a3455c8be10d561bd452786011a9639745d68e69191610e45428c0719b22e825f1cda31b42390c58a8101022a34ac5078e549cdf38447068bf118e22aa44848cb11ca22f444e98e5d147639bc6588bd11cba2eb45f14e6f9b462c7c5918e6f160537be7088e0d17e2338c6588bd1159e37bc6388e75155224247328bef1c2539965678def18e22aa44848e5b180232c47288bd113a635e44018e651b39268652f8a61191532c66588adf18e2394a658ce111c1a2fc465889a11cb62b3c6088e4515fa39245b28e1e99632aa46388e529823304472d894f159e37bc600898718e226846718615074a397472d8d791962217c2898e271476399c5104cb199c639447088e0d17e226845678e5b0c2a0e946498dc319622a144518e5d14ba295c5eb8e271476399c67a8a5f151e2a445658aed167226fc6898e55016a11ac60685cf14322efc5ce8c7c99eb28ec6718a5d14ae33d414c8c63177e2e7c2358b9d139a2f22608c909134238447068bf119c639444e98c111c8a2c5c6d18ccf18e2394a608c909134238447068bf117df2b3c6f78c711802338c7288615074a324c72d8dc31af232c471d49a19c2238345f889a1155231c472949a19342338c72e8e5b159e070c7298c711cea384c5f789a71c8239246bc8d111822338c7454c119c4e28ec6084bef99c631c45428615074a324c72e8e5b129e295c4c38bef1cb6253c4c38acf180235e44d789b11c2e3a0c7244bef9c4e28ec6e18bef167209745e98aae9d171db47448e8a9ccb396c4a78acf163e2ca47328d7e934338447068bf113422aa46388e52955722f442a8e3694b3296452b8aaa93431ac46718e510c2a0e946498e5d1cb62b3c6e18e5318e239d470989a119c618541d28c931b86394c5428c711cb61ac472e894f14ae269c4c38e2d1c4e28ec5f78b3904ba2f4c56d49a19af2344460089a11d1a38ac51d8e2904ba2f4c56d4e2b9c4e275c7154bef99c632cc5778d1303ce158466f4e2d9cb6253c4d389871ca22b3c4eb8e2d1afe3a0e5b28e649d1b297c6598e8c937b296452b8aab8eda2aaa671ccf119c6317c4de8e831c9733e40af80891c952f9e11f8bb09d073a0c5f38cf118d228b45158bef149209725f3ce8317ce33c46348af3074a39745678cd30f2e144c5708a3b09f6387451d89bd175a2f9c6788c5f199a0d2c451890919c633e452c8a571c8a272458d8b17187a2cc46d28b9d158e2ef45dc8a990d9a28745e48c85194e02d45d28c8919fd387670e8dee95c32f9c669879719e231a457983a518be33345708acf19aa37ec0f38c711a26360c6f78e451ad239045848c0d1a8620ac6518815197e2ff2669ccf119c62b3c62f8ccd19f22f9c4de8bad19a636b46f78c7119be15840f38d131d0628ec6008c6915e60e9472e8e671aca3392669cdfb18e2394a741ce8317a226f46788c5f199a24246718cf91ca631c46fd89d319a639c464281010e762ee2741ce8303ce2f9c6788c5f199a396c4a789cf10be1e5c7138e6b130d273e4de8bad17ce33c462f8ccd1212338c67c8e5b129e394c6388dfb1b5a261c71389d7139e377464286cd177926f65f38cf118d22bcc1d28e5d137a2f44633885f0f2e144c5498b7519e226f45e88be718ce1e5c6348af3074a317c6668e5b129e261c7178e451ad239042b08b091a8a079c7408d1308a230ea5bace271476387462f8ccd1cba2b3c6c18def1c82350c55a800b1a0e2aba549ccf1137a2f445f38c670a2631a457983a51cba2a4c51d8e1d17ce39744de8c6717a2144c6788a9314762dd466b879718be33344518ce319f22b3c6f789c9187a2e745e64a93937a2f445f38c670f2e217c6788c5f199a396c4a78e271d06261c0f38e6b9c8239ac6a24e1d98e2337c733856119ca38725baccf118d22bcc1d28ae119aa079c5ba8d129acb28ec5f38cf118be33344518c691cb628b45158d191af2359414c8a931791319e4de8a8517a22f9c6788c5f199a228c6348af3074a338c67c8acf1d0211441658c671d020b2c542837105f9319e6428d2918ce2b1c5de8bb9123a16b45098bd117ce) (ReplayFast.packedGroup 6 0x337c6388dfe9aa309bc02887b50dd234f273acaef1a26290c53d8dd2963b2c7473a8aef1a262f046058b971aa23792518c9d314612c7630a83a51926327c58e85611c4e25ec647897916fe370c3a08a3b19e625ac0db8bd317c2293c59c4dc38c2a0e946498dc31965323e6478e190c2a0e946498c9f0ac22c746028a7b145e2bac6748e2716fe2b3c2c38abb186a0b2c23b834919722f645328a6314c2297c5b28d13154a267c45186b118fe343c64e8a1f19ca042c22d8bf30c2a0e946498c9f0ac22c747138b7f145e323c70c8c0514f633a45678b6514be298c63f8d0f193a337c2c38abb15f21e7c5f28963186a11dc200868b18e22a3c530834b16921cd466a8bc3195a270c7398bad176e31045ce89251c9a35d459b8b271b012fce5f98ceb13ae33546568a4d150a140c02884051ae1287e08d8249143d2b3e30a83a51926370c6594ce999d22d942b08e2716fe161c6cb8c35059610041a48cb90d162f3c5478a6314c2297c5c08d13180a267c45182850e321ac430a83a5159e311c672800f160e35a40858c9d1752116c4eb8cd5110a2fcc7398a850a062edc0288925161e2e9c6ba888f00ea331a674c615074a324c6e18cb297e70a642358bf319d235d45ce8ac8945f18541d28c93193e2c745178a3b0ac2389c5bf87410b0e278a517c97b0ac2389c4bc8cdf18e21dac6f44d818dee32a263ace4d1656368c63a8d80993b2b3463b8c6098ff344c6068c7f188d385670a8ceb18c232745664b1d95de344c5218a7b1ba5386630a83a51926327c2b08e19163a290c6898aef1c4e2dfa690cde5172d2c7670c8b1d1a421d0451d89ad196633cc4b581b717a62f845278b389a4338645778d1314852ce65428b390b8e348420286e900a131063068c41196e3484517859316a5386670c8d130c2a0e946498c9f0ac2389c58e8aef16fe1d0451d8cf312d6004c5f28587183e05ec0128dca96ff18541d28c931b8632cc5228a471bca2b624f1ccf31437004c5e98be5183e05ec50d4e1994f6374a537c74119e52c7658e8a6f163a26ac30a83a51926327c2b08e2712f238642b08cdf1c4e31c44d589790ed637a2537ca431a2639d45774e1996ca343a63fcc7f08a12c7658e8d1315de39d430a83a51926370c4bd8b1d1a262bbc30a83a51926327c2b08e2712f2323c4cf8b0b180a32cc5228a4714be29845318a65159a379466f8ad918e2318470c8607131a262c5b28a6f18b6323a537c587157629bc3458349186a2054045854d17b2100462389e316fe15846598cdf18e2291c7138a451bca2b645528c45151e298c5308c050c2a1914353893100ba27046a38d6b1aba2a3c5528c4514c6298452f861516c232b455387351abd357666a8b2f1692275c6ae89ef09f622dc6ad8d5f16322cac56a49e393c62bbc5528c451a2a35cc6be8a47148a379456c8a8f14c2297c255861516c232b4553873508d62edc5ce89250c1a35d45f984431a8e34045cc8b371aed278e66a8b4913ae2ea44f18ce49c33158466f8c711c4e25ec4bc876b1bd1278e08d8249143d32b63b6888517f5357e6af809508d632b45f98d751593244c5644bf3884a21a46744b6196c2297c42f8bf3154d311e6898c4718192fce3b68bf2963b29ec6e94a1b804a3482537caf914de36540128d66995b357c04a89311a8e2e743068d01195a2e6450d4acf8b0e2aec61a840106921a2c5678027176d356e59786450d4e24c46ad8b1d18ea278a621c68b1c262ec26cec4311b39354653d8a6897632f946934ba98216116c6754b0f973a18346808b371c99375e4fd8dd69b03007c71b4aeb95d631a46598aef1a2629ec5ff8c5315de344c6c08a431599323e6478b65161d284650089fd15552c3e5878615074a324c64f8561191e291c5228e271bca2b642c38abb186a23b416584010d162a445478bb7130a1db43068a111c8d26165238a451bca2b642c38abb17ca258c61a82cb08020d246a6868b17c22a445328a5f17a22ae45db85c710ae03f4492860d1a7a26141518a8500a126164c2862b004e2ea45d887391aa13896115829d1be92d2621883c71be92af65428b59880a0142622ca91151e32464fd89ff188a32425e1cbc318a6305c60c8b59157a258c5a48c031c49324668a89e1192232ec6214bdd8e6a1b146fa4b0f961e344c5778615074a324c5ee8cb2991f2c3c6898aef1cea18541d28c93191e327c70c4e13951634ea70cc56118ee37a2553ca91151e2de4739caa5149a39cc65d8bf113c22a9a616cac31859286e59b8a1a9ceb18541d28c9317ba32cc5228a47172e37947138c9f0ac137966f2898318112f766dc8c7119be327c2b04c8f961e344c5778615074a324c4bd8c9f0ac21dac71389791476323c6598a45148e297c5328de515b21d042c38cf312d6004c5f08be519122ae460f8857176d323e2b08cdf18e237fa713cbc51c4e269c66f8c7118c1389e66f8c711b7531ae2c38dbe9887299c6214bb7976e31ac6e54c05980a2f0a58ec9f113ee2c72587ca4314f6374a57aca3b0b422b6a521c9a714f6290a712c62b1c492af65b0823f0c562ec457a8abc9b632c3c6d84e47950a391a567c11b049226126e9cdd314d5396e6028a6a94d32f146e98d80948730145214c37926630da518cb23146138961888caa954f29342b78d7114ce2a9a697c9f113ee)))) (q (q (ReplayFast.packedGroup 6 0x29146048ad918d22c744f589850b0e36fc6b8498596be291c56e856119be31c45bc8981148a30245f38979172e1dac6f4898515ba158466f8c7116f2291c4c08a4518122b6448c8c6b0d1630d45f082cb16712ede2e38d889b1b2ddc6c64add948e2b745228be7176e36dc4be8bb315b2161c6348b1d13d62d6460f8c3505962e525dbcc69163a2edc638856f1c2a35bc5fd8c8b175a3054613882516b227ac5caca8518d201442028d70982b2a944848b1f16be37ec2458da2991738345fd8b1d18d215bc70a8d6f176e31c46488bf1154a24245488a8f191637ec71c848b1b462c7c61388251c8d322e5af8c27104a391a5fdcbb718e2275c6fd8a8516be309c4128c69163a2d644f58051080a35c270acbb718e231a458e8e1517f6275c6fd8b59150a2d7c17e8c2710492fee7068e1517f62edc6388c69163a32445f88aa512122a445478c8b1c2a2d7c61388251c8d322e6fd8c7516ce309c1078a6114be11b46394dc5950a0bf2613cc69163a2d645f28d949c2b38345fd8bb718e231a458e8c9117e22a944848a91151e24843cd8e151bf52fee5748b81176e31c45308a5f150a2fec5748c69163a2d6457c8c2705fa36544908b651b892fee2a68bfb19161db44908dc59bf615ac21883c71b892ede6348b1d16b2291c5bc8981148a302456c8587176e30546348b1d148e2de44c08a4518122e5c2b78b951ade1db43b58de8976f307c3458c3508022eda60ace0d148e2de44c08a4518122e5c6348c9f163a32445f8856f15222a3c60a8ac31ade217c4ea8de90c1a20ac7268aad189d27565238b7913022914604876b172d305660a8c3508021a2c5238b79130229146048bb715b130566348b1d16b2291c5bc8981148a30245cb8ab10ed637a2556ca4716f226045228c09172e2c1c4cb8aa5050a2ab460a8bd1159a275439a8c609c2b275c63a4bdd8e8a164c5604db795ba291c52289331b6e2e5a5cacbd1148e25f45228b7918122b645f38979193e2e545ee89d593aa265c55286b11c292e564678aa304922e545428d08982b1b1460a4ac397ce2de44bc876d0ed637a25f3cc69163a291c5f38c7116f226045228c0915b227ac5ac8ac30d1630d45f282cb002629446348a671ae129465288d3c958731a458e8b59148e2f9c6388b79130229146048c0b15b12d664f582551ae129463a08cf314a22d6259fc18f13852f9e5238a4517ce2cfc05a8a85158637c458e8c690ade37946b78a3b14ca29145238be7167e02d452f8a850a622b0c69b853312d6337c2b08c9f1ab22a946278d03171a27b46ed8ba505fa05a456d4de59c1a29146348a4717ce2cfc05a8a85158628ec5328a5f0a622b646f28d370a6625ac68b8cdf0ac2327c6ac8b9d163a32445f88a91151e2bbc7068ae9150a31a466f8561193e2e7458e8c9117e227ac5d58a7305fa01445d68dd11bf637b459d8c4f00e210145364aef9c9a2bbc6f88c4f16762e045574df1828e356259dcae9154a228c5488a8f08d62cec6b48bb518022ee46f88d7897cf24cc6348cdf0ac2327c6ac8b9d163a2a94142856f17ce35bc62d8bd1141a340458e89eb18d2337c2b08c9f0ade2f9c6b78c5b17a228345398a8516de171c5134d0198a2340429c8c4e98b7316c3a08c209a030d6c583846b167a3402513ca2715852836706893318d22c746488bf113d62a941428a91151e39345568c4f141a299c6b84a0d9c1a2a445478c69163a32445f88e4d150a24cc4f58aa50ade314459a835b141a35c45d2829305822b0c6188c9494e731a45394be79c1a31a466f8561193e356458e8c9117e22a445478a3b17ce35642368e0d150a28ec6348cdf0ac2327c6ac8b1d19222fc4552890915222a3c5328a5f1c9a31f456d896b1a0e2f842a6853113422eb44908dfb16562ebc5dc8bb516760e746274be797a22f9c2368d5897cf39345f38e0d15222a3c6348b1d19222fc47268bd11266337c2b08c9f192635645ce8aa506960a140c78dfb165612641ce8c7b189e2c1c59b800f1a020fe45da8bb902f237325f3cbe7175a24846fd8b2b19262e74552834b15222a3c24c839d18f6313c59b8b3b19522ed43018bb89b9b180c6544a7387ce35c25f3ca6114be2f9c56d4c7d9702063c63e8dfa9ab331a458e89eb1ae21ba458e8c6913d635c42028b1d18d227ac6b88d59150a01426acca47148a0b2c4128d59191229ca558cb651b252ab6583800f15592bbe5528a91151e21b46948e36955b2cdc3fc8aac94e70b045a94ccb999629cc5c94cbb82aa398263ecaa512122a445478c7c9817161c60f4c7d93a631d2561ca6514be28ec3b14c9193c2340a5bcce4f17892a965528e0d15222a3c5bc8c9117e128665b18639138535866b08a19158631f24bcccc312f1374e5788c5f0add290e5218a7b1ba52f065e08c0b15b2379453d8a689c2327847088e75163938365528e0d163a32ec4f54add9bce2ba656e8ae8954b2a945778d13156236f46e64981930225f449989831b1d370666189791b82330c3b589789b831a5c6f14d219782302c6904a279b1602d26dfc2c11b7e05ec5134df393c237ca6ddc9ab1b8236ea659cbff193e335273acd7b1ade27be5338cc497cf2f4c5f34ded853a08ac6f64b3b93de2cea6aacb5b1aa937f65918dfc99832d946604b1d8c2a0e946498b1d152239d46598c9f0ac2) (q (ReplayFast.packedGroup 6 0x37ac58f8b29164a314c6708cb3182e38dc5cdcd9315832be461a8ac098332d045018c711bc235c45218d831a2227844f783a51926327c2b08cef042a2e744ca8df5135601ec66d89b51bd62c7c5948b2518a62b9c6598c171c6e30646ab4995973a344c5018c711b0634444f089ef19de17044f989f51362336c0cc863d132a2e6c61c4b418c1a2d0253bc9b1084a336c1aa8cb495831a245604ce18cbe164c7114c039c6e295411f8d9b12c633f46018ce1158229dc6658e2315122d1253bcb4b16de1abc7118a7719cd2b065c98ac116da04346924b4195ce2ac44f089ef074a290c6898b41181a2be43448349187e1a2c6578bd115ce2d0c5b48cef050a27d44f88db30d122b9c5b48b4b16da2dbc6918e230a2a21845608bad1c6e2a7c6738e0918a637aa6d9cdb31726282454d8b1d1a7e2dac54b8a371a321d1415b8e2318722e346c44d1996ae28f468c4b8d90d22e346824e0993c227bc1d28c93193e158467789091c1232ca5a0caf90d121a2c5738b4316d22dc45a08a98995f2b9c5a18b691486344c4f089ef074a32bc5738b691a6a2b9c5b48a431a2627844f78cef050a27d44f8846b182632044348b8d18722ac461a8a7d08022dbc64d84551c4534d67088d3515ce27fc4fd89b316da2dbc5da8e23177214541538ac10d122be46164d359b662b9c5584caf981a2dc45a08caf0d162be43448a999726282454d8d3f16d62a645ab82b71a6932be5b88ae716d238047118a891b1a01c46578d870d12174c54d8d5294fb1a2c57c8c350d1210045c98a091536326c53e8d3f1c462a5c6c24dd79bae1a2c57c8db30d122db45b78d3f1c460a9c5ee4dd795ce382a6d9c68b15f21a245c98a9b046634fa573c875128a388a71bc9b313fe27ec2ef85731c6d353631c8b3f12c60cf46708ac1172604343a282b71a9928ae515890915cd293e544868312d606dc5278c071aa621546d94d3b96ba043464b4a37946e28cc69d4e0d9446289468c4df39be6317a6d9cb73085636ca518ca2b121228c26cecb2303a23672703caf90016366a541cccd1941341e0388d06978f2d7c7018bc71c0139d65418e749caf362c4124dd394f62ffa54dcb93153628226bcc26f0c6930b65b38e00979f2d8c7014d359a6a2f3c6164db186420bf273acc3505960954202839a943739bc50d4dbb9cde36ea521ce6f14852f067378bc0963b39d458e4cb39cde32ca6bdcd7b163925fe737897e9adf35bc58e4c9f9cde327a69ece6f1a79359e7378d669ac739bc6b14d179cde345a628cc51163934de7378d3694f739bc53d4caf968236340388815195d2d5e6d88b56979733343748c5e981709546128bcb1815303e6298dea968b2d146074bb795122dbc5db4c0f8cfe303c520ca3d14822d5a515cccd145630d41658d79157a317a683ca8916ee3612515cd791456218460f4a2b999a317a516c3c7159935e66668e4f82f6317a650c25518bd2b8e04c8c249c1337f460b49ef93de2c745718e0899df2c746668cef1b523142501ce6f1406278466f89ef194137866c18d411bc22b426b8c9a9135e2b32650cca10ac126ce3388a0117e137566ea8b1c9c47388c58e4c01978a25e26f9ccc515c62bc263bcc77178936be737868b069234ec61f8a37195634da566cc61159934b66d78d2c95af0b2c61a8ad718a6382c60b4d619912358422a8cfe99df33345338c5e94032c744f08e099b52382462f4bf797ee307a722c07b1c89291e52389fd93fa280471b49eb93d633bc6f989e1190a371c5744cef963a299c6288cef15c636a24d6c9ad136630025efc4051a7e2a0c0af839a96f72dec5ef4c3796ca364a66dccdb186d36c65208db098bf27ac62f8d709b53317c2b74df78d9a37da626cb911899390e1e38e429bfb274c6fe4e4b9c9619c26f1ccc31bc530a66148ac09a9b35346a98b6d1b512f167278bc4995728fc5208caa93df2bc44f78cee93d727ac58ece6f1639261e2818ab0975f2cac0bc8bae9c172d6c7054e6f9cde261a600cd79180139be7378b81155e28b45158d071a3137de5b68a831bed291e52389e11cae374a574ca471ba5310e5238c429763291c5d84de795d2379a5a3ca470c2a2d1c7038d6e99df291c6774d19948e34626bccae91af1348e5238d229a4f291c6934d25948e34926a9ca471aa534fe5238d3e9a3b291c68e4d39948e34e2578ca4715e12fc65f88e0c9ba338346e88bf09c97392c0af80891bad297e4fd89ff145131664b38c58948f291c7378b81130e297c51d8bc917aa2aba523ca47148a2b742b08cdf18e22de44c08c0915b2161c7068add0ac2337c6388c69148e2de44c08a4518122e5c58e8c9117e22a3c5f3897918aa261466a8b4915222a9448489d718ea2d9c6878acd18c21dac6f489970d6215bc5308a5f184e2d6467589bb1b422aec5d68e3915f235bc2a68c72984f383456e856119be31c46348a4716f226045228c09172e2c746488bf1151e2f9c4bc8c55130a33545a48a91154a24244eb8c7516ce343c5668c610ed637a42b78a6114be2f4471d8abb175a38e457c8d6f0a9a31ca5acce0d18d22c746488bf1151e2b742b08cdf18e22f9c5bc897918aa261466a8b4915222a9448489d718ea2d9c2b7885f1ade2d646138a850f36209417e4c7385aa31ca50cc885143126165238add0ac2337c6388b791302) (ReplayFast.packedGroup 6 0x1b846794d9d93ae36726cfcb2b13ae27ac6cf8a2c997b28cc51a8cbc94bf305c65983c714612a365468bbc97e32a1417e49fd93fa2fc2523ca4717e137464d98dd0942328445f84e6d936639b25dec9b3177933e64d98cf8945328a45f84c859366321255bc07b156d2c5e2b98d9a93d72cac4eb8da29b8f2fc46e389eb198a2bc25f8cbf1136726cc58b8a5f13c233bc1a589f313e22c745008bc51c9635c467e82cb1c6e262a58ecb1d1c460b2c61a8cfd1a0a2cb4688808715a62e946c94e2394022f14725898b0dd21ed47114cfd94022f147258cfd1a22270a6b8cd71178a280c638818f180134165018c711bd235c45e28a0318e209846004d719ae22f146828c35059634845008e4b131534166908ab09ae335c46824d1196be2f126b8ca0318e235c434b876b1a212f164f089ef074a324c5e28cb318a637aa690c17b004a388a5e2cbc51a412b1661a84011589348658b8d2113fe275c6658b431c6e30dc5428a3b15f230d45f282d30596004c17e805115ea309454e8c650f56310a4ffc9ff13f626cc5018c71161638947088aab1c6e34844c582cb186a30da585c9b3162e297c59589e119de24246d18d21161626cc58b8a5f175a26046888b2b16ca26444fb498b85fa18d4540898a93ef38dc4f089ef074a324c64f856119de187c4fb89f3150a0bf41658ad7186a2fd45c18d909a432c2c6f58d21130234446298e371366280c6388de11a262c5c52f8b2b13c227bc1d28c93193e15846778909042a374c51589d31bea2bf445989b51b4628c45ce82a5175a305c6068d55189a262a6e9ce371366280c6388de11a262c5c52f8b2b165e27844f783a519de242410a8bd1150a374c69789c5134a2a144d98b1714be2cac4f089ef074a324c64f856119de242430f89f713e6367c5c38bad1a0d26966fa88b31ad226d46d18c0d173a2eb417e8293104a3224562498b880a388a683cad705f9374e71b8a0318e237844f089ef074a324c64f856119de187c4fb89f315fa374c6fa8b87182e2b5c7058abd186a341c7114b0b965e26cc58b8a5f165627846778b0b131634ba71bc2550642388a6cfcd9f1b452c5e58b898b1c6d2c5e71b8b17134a34444ca89e113de0e946498c9f0ac237ac6298993182d2f165018c711789264e4f08cef0c3e27dc4f98991132534465018c711b0634444f089ef074a324c66d8dbb1bc5367e4db8d9e932b26545ae8ae713ea1a2c5828ac093eb2b9c7054b058d9a1cec69f4dd393c227bc1d28dd2932b38dc4f089ef074a26545828dd313c20b5458e8055132a2e7471b89a5140631c46c18d1113de0e9467785c113e627d45348c39181a2c1c53b8df494d338dc6898a7b14d2262c6904dd39ba62bfc5808933181a344c5e04dd3940631c46f04b0593c227bc1d28b05181a37ac6898dd318a5265671b8995131624ca4cac1351c6e26945018c711a0a2bfc57e8acd132a2f025a0c539172538de71b893316162d044f089ef074a324c5018c711bd237ac706898d18a62be46598b6315ce365271bcdeb1682341471b8c19161627844f783a51926290c4c68c0f15ce2e6a607ccb3181d38de60c8b0b131a27844f783a51926327c2b08a0318e233bc30f89f713e6314c6598c1716c638dc5928d2f13b22b342698cf717ea2e245c18e071b2d34165018c711bd126364f08cef165e2ca46974b9b96ba38dc5cd4a439832290c68989e113de0e94677828513ea27c45ce8539181a26346824c19940631c46b88b411486344c6c18d1113c227bc1d28c93193e158467785c113e627d46f08c191c2226ac56689b119b606646f58c531c8a305c6eb87f5137213e46598d4d173a1e7465a8c389a9b2d745738d4d1995375e5018c711ae2360c68889ab159a26c466d8deb18a627844f783a51926327c2b08b411bc2391460b8c191c22375c5948cb31c6e2b9c5ae8d9308da2b026ebca0318e235c46c18d1113562b344d88cdb1bd6314c4f089ef074a324c64f8561168237847228c1716ba30647088cef042a26d45ce8ae71bad39160cc89e119de187c4fb89f3164a264a4d5cb41140631c46f08d711b0634444f089ef074a324c64f856119de242430f821513ee27cc4ec89ab19b637ac6298e45140631c460c8e111682378471b8b63140631c46b88d831a2226ac66d8deb18a627844f783a51926327c2b08cef0c3e27dc4f9869719962b9c59f800b15f236445c18d57182e2c9458f4e4599662ca44598d2f136a27145ce8da3175a39145738b671582382a722cc170676264e4c98bf49aaf08fc6ab4ccb940631c46004c199682280c6388de11ae2360c68889e113de0e946498c9f0ac233bc30f89f713e630646658e4513c227bc1d28a431a262d045018c711bc2332c07b8c0d183237ac5b38c5316e233844f089ef074a324c64f856119de187c4fb89f314fa338471b8b930d122be46c94a7d99662e1c60b829314fa382a722cdf51356391466d8bd11bd6314c5b38c0313c233bc7228bd113b202944848b29197634bc1f689ca980732cc6018c17164a254458fc33b17e9332e60c8b41140631c46f08d711b0634444f089ef074a324c64f856119de08546658c191682280c6388de11ae2360c68889e113de0e946498c9f0ac233bc10a89ab00f6336c4da8deb163e2ca45928c531966300c60b4ccb959a26c40788cdb136a))) (q (q (ReplayFast.packedGroup 6 0x2d6c61f897913fa38ec6d18da1159a045408089991c8628a45078b149897312c57c8be518921e7c0098cbc987f28ec5d68bd11bfa274c5a18c9f0ac2337c60b8c71049a37cc6f48c4b0d160d2457c8be5189230fc637879f002632f45c08da1171232ac69b8c1d153a34fc5b58a971b5d32366468c85144a288c5ab8d390d152d5e7278b56991b2d9c5128a231a2e34e43454bf18d9a1cec69f4d178b0e365a5b7cb6f1a2e1ff46e48c3505962fc268bcc851c9e345c61a82cb17e1345e5a18a3b17e22a141658d93169a294c5bdcc1f0dc22dea591cb231ad228465088acc9b932d9c6c949a98fea26a265eccbd1b92345a70fcb811456387c6f44a2b945626a25b7cb6f190a32846f38c9f0ac2337c63889791c8e0b2c61a8a1919852dbe4bc8b6f17a2323460087fd193e2f445b38c2d17fe33544eb8b2f1722343c4f28b0d13da36ec6b68ca518b2396c5b88b410d122be47008d669a1f327c2b08cdf18e22f44687885f0216070c6728df51bee305c5428cc11c813006600887518bd300664f85611802337c6384c0196de2f446468c9f185a2ffc66a8c0115ae343a6facbb70d1637d24bccc9f0ac231dc4bc4ad797a2327c2b0810b038633945428e4719822b5c720cde91b3a15ac7208acc9a1f275c6f38b67193e1584687824d14bd343e60b8d9d159a343c1e38cdb131e31725b7cc2d0ffa327c2b08cdf16de31c46294df799f22d9c6bd846d1bee2ef44fc8bb9021a30a46bc4c8d993e15844cd8c8c96df2d9c5a18e0b0d160d2457c8c3f0d122dbc69e874516ba325a5b7cb6f151234ec5208b6b1a7d314e64f8bff19aa15846008c1718a636745664c97992e34fa5a0cb670ffa2d0252fcb671b2e30d41658e4698a7314c6498a5e9b7736ec6964cb3992632cc6294e5b9cb6344a64fcc93193d339672d8ce499b736ec4d78cda982f305c6294a19935e36ec3b58a18985b30b46e88c2d174a2fb468e85df13e6370268ecba51a3a2d8c52a8b45179e27ca68ecc931bce327c2b08c7712f226bc6dd8d1d1bd21dac34b8cda9ba337445af8c85174a317c7008bc70d1630d41658bde94331a5c66d4dc19a3a3702616cdd117da30b43fe8e5b143227945b18d1d1726344c62c8bd11b822d8c5f484371c0e364a616cc85185a05ec62f4d6f9b5235ba616cb5f190a317c5e38e010d1630d41658bde97272dc429c8b930d122be46168d66943328646c18875128a33146284d8396c629545a28bcf13e537a66498c9f0ac237a46c149f396862d8c6c989f3147a2c5a5a2c00b168a2be46168d66968b2a245a24a199b8234763fe8b4316c62954558860d0d162be46248b530f3e002c68e8a19146e28e437a89d1151637545458a89036e28cc511844b060e21dc69e8d3f08aa05ec53c8a7f15620d246378c1d0942191c6438b7d196d37563458ab102f61ff421f8dd518be2ef46428b331a52250455c8b9f166137066498c9f0ac237046f4ccdf18e137066498c9f0ac231dc6e08de8935f324c4d74dbb9b76324e6498e5b9cb60e926f9ca2b135239824fec431078e2b326b0c39d09ee358272dce5b13fa37cc61a82cb1c8d37ce60f88611be528460e88da4948328dc5208d3899872ac46c149a991662b326facb671b252ffe5ff8c52935f26bc64f8560935f26bc66f8c70935f26bc4d48df49b7736ec66149fd975a27f45088af1148e371c4f789fd15d227ac5d68ccd181a37cc55b82cb186a382a4f7c9ef168e276c4ef8db9166a337c6fd85611656327c62787f9142e279c58e4db998e236e24f5cae919be15846068c9f192628445a38bad13fa37ec4f58af113b627745e882931be62adc1658825191226b44bc8bd3154630bc5ce865719fe115463d4ae995e231c46dc4af195e230346628abd0596218461a8c1e97a72f4c5714a11942239b45744a8195022ddc0388e571b89360e6c18ad11a82269c6304b5d8ca234ec5ae86471696339a5d8cb5f10c2365a646cc7712f128ce51a8a3319e5347651f8d1c96a72ac46468b52958b2b146c94b1794aa2c5c5d84c5398a637aa50dc587143629ba5f6ca2514462d7c5f68c491a392d165b78b4495cb28c45724a478d9a1cec5234c0d8dd237ca4fece4b02be02244fe8ae89aa3057c0448d3e9cb705ec6f94b2f965e335472d4ab78dd22af26c8c2551b2133366fd8dfd15c936766668d9c9b3f33346cf4a83956e2a0a6fecccd1bf92ebe6668bae98b331645414e6f9cde354258acb15150538ee6668e3a9a5334a45414e439c862a0a6b4cd69150539866668e609cbf397c5414e419c822a0a689cc0d1a2533966728d1296632cc45414da5999a36926d1cccd1b4536866668da0963b2c746644bbf93e22efa617c9f1185d285e5e58a16956727c45594c5d98ba33aa4d9c9b31cde1e82693c26f1a4d2a8e6498aa3074a144c5a34d8996a23622605c7411815344e6898a4b14f629ac5ff8c5293d7333424589ea951b2a345dc4e5b93b2396a673c74519cd325e5b68c96963b0d2c54149f191462a0a5e5c285150533364848a8298bb1ac45414a3f947a28fc62e4a8395060b2c6668bcb157a317a541cc35150627c44308c1e93e3333462f4a6f947629ba5abc587183d291e52389ee962f2be4005868b16da2c5c11f8b5693e72d9c3fe8be91b2628d469b868a99df2d346c949e19686140c68f8c1f145b) (ReplayFast.packedGroup 5 0x2e2c64f856119be31c46d48d6f16f60d2457c8be50f3e043c0098e2515c633942898c8316ca309451a897f147e2e745df8ab3053223ac5664b7b98ae2f445c28da91ade2cac64f856119be31c45bd8c17135237a46508ab09907320c55749a993522a0c5084da99b5230d41658c07186a36c442a8d249b53315c64f856119be31c45e88b7b182e36a41908c371bd226a45918e5b1502363445e88551a4536a66d48c509437286c6ce4cf9803e05e467c4d9d98ae2f445c289791b3e2eb421d801f02f233e46b78db116f6327c2b08cdf182e31c46ce8acd13fa35a472d85031c8e2a041498533104a358469e49879cda36c2540c3211501315e62b8987170a2ebc4e98bad0876007c67c8d6f1b622dec64f856119be305c6388a31147628ac70f8de912d6293c5b28d911a792dee6508e0a9b272a1451d8b430a06391c6c98b7b05962d3452949d393a62e145958c9f0ac237f46d18c171702337c5ad824d18e237cc6258de898af261c5c28baf0b0e1d0451d8c57003e33e46058c5e98af274c5c28b2b193e15846fe8da3182e2e045ad8c569b632a143458c35059636c46e2891d14e234f24c3c9791b3e2eb42818b8b1c8e0b2c61a89871c1637a4629856b15ca31c26cfcb85193e15846cf8cdf18e12ffe5ff8cb3151a392c5d88d510d15392e7258c5e951b2794546817b17622f1c61a8e751a492a367238d3d0a6533e65468cf897ff2ffc6598e0d15f2345a5ffcc9f17fe335466d8c9f0ac2337c6388b5f1bce299c6288e4b1b51336e64f8bff19b63352533ca3b14ce00942e38a8713122b141a48be50f6235240098e85171d379e4bc8a850a06057c6f38c3517ca0b2c69380509bcf379c50c8cc299b72d7c5a18cdb1a7e314452a8bb11989336e6f38c9f0ac2337c63889790a06391c1658c3519b6330a52aca3b14aa1a2c57c8c3517ca002c0098d9b1c0633cc69288671c25336e3b5869719b534fe5af8a55168600946c98d3f0d152a1e0128d929a7f2be40058e031a7e2a1c5b98a40946f28dc5208d37152a28fc4158c2a9b2321846c849898b8e00944c44d1796be345a5c2cb85185a2dbc6468c9f17fe33545d68c851b922fc43454c85990a393c71d8c3505962af462f4e3b990a393c71d8c85193e158466f8c71165226a46d28ca11c16305c0e8850f159a397c5144e3b986e37a26e4c7fd1b91323664f8c2d191a2ffc66a8b6f175a15845e889d31bfa38ec64f8bff19aa2d9c61f8bad16ce2f446fe89d3193e158466f8c1718e209344fe8e611b4237a45c48d970d160d2457c87fd0c1a2edc637879f147e2d4c69e8d3714f2307261fcc3f12f138ee66f8c71182e)) (q (ReplayFast.packedGroup 3 0x28ec5428503156e34f46b1896b0d1633bc4f04ab78a0621845fb8ab6970b2e145ff8d9f175a33e462f8ca110c236c460f4d9f97fe367c4bc4bab970a2ffc5d58d9d143636a46f4868b15f230d43cf82d3130e2f945b282cb150a2d0c7238a891cde319451b4be59bd22f940098af9021e36745c58c829bd337a46d48d9d18ae39b46c94c57970a36a467c8c57143636745e88b2b193e158466f8c710a062d347058d7b1352305a6f4cde916ca2ac46c8832113652a26544802514ce171c6c44b4d951228ec5a1802514ce171c60f8b4d16a22fe46c58d1f036e28b26d4cd9d1b522eb46d88d929b53315c50d8d9d17a2) (ReplayFast.packedGroup 0 0x5c28bab13ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000012200040182045000010000010440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000012200040182045000010000010440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j20.mpr trivial)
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
  exact peel_all [9,34,58,66,102,106,112,136,156,158,162,169,175,176,186,201,205,208,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b56,b68,b78,b79,b81,b84,b87,b88,b93,b100,b102,b104,b117,b120,b121]) rfl
