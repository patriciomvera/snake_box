import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 861672761804897222335639683100)) (leaf 4407759)) (.fork (leaf 123709622493337) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4571533) (leaf 117110136348821)) (leaf 653)) (.fork (leaf 4358441) (leaf 130306960662733)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1218209169838954549289179250796)) (leaf 693292364427837485998026178568)) (.fork (leaf 99515801968661) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 56515293)) (leaf 4301323)) (.fork (leaf 51132727140365) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 57072417)) (leaf 95111849811981)) (.fork (leaf 4210971) (leaf 4440451))) (.fork (.fork (.fork (leaf 4358521) (leaf 53332555702301)) (leaf 140204444672231)) (.fork (leaf 136901614297269) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 58219437)) (leaf 51944013910)) (.fork (leaf 443643552467) (leaf 4522489))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 140204577906811)) (leaf 4522391)) (.fork (leaf 4309265) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1049828770395719859609753681960)) (leaf 29140078370853)) (.fork (leaf 136905775554777) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 141302345474265)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4506031) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 454113813233)) (leaf 955748349207967563039883952259)) (.fork (leaf 14844279480323) (leaf 442032743119))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4587999)) (leaf 141304224751809)) (.fork (leaf 1059748007188411278803332268172) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 127007486189767)) (leaf 66526426865737)) (.fork (leaf 457201197817) (leaf 4325687))) (.fork (.fork (.fork (leaf 57285435) (leaf 141304224768237)) (leaf 52232238784583)) (.fork (leaf 4497955) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 141303956119769)) (leaf 461765157637)) (.fork (leaf 128106594902153) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 990414902064898750246649135120)) (.fork (leaf 69825364418591) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 47830836387863)) (leaf 4227353)) (.fork (leaf 876496006111077417330701516834) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 53332287234073)) (leaf 4571547)) (.fork (leaf 95117218521101) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4325753)) (leaf 35737953542169)) (.fork (leaf 58384725) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 105015105872015)) (leaf 41877512257)) (.fork (leaf 458812007165) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 443375084243)) (leaf 40669405231)) (.fork (leaf 1242966761957119472988094644342) (leaf 4374825))) (.fork (.fork (.fork (leaf 4588005) (leaf 4309347)) (leaf 455590388467)) (.fork (leaf 4210975) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 457335431929)) (leaf 436126442177)) (.fork (leaf 693292364427837485998026178580) (leaf 136904298930389))) (.fork (.fork (leaf 57056031) (leaf 38655893521)) (.fork (leaf 52232775721031) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4588003)) (leaf 4587977)) (.fork (leaf 51407077454) (leaf 4424073))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 66528037642313)) (leaf 18144022437905)) (.fork (leaf 931005867408065628105368862776) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 16084304263614980227)) (leaf 4588001)) (.fork (leaf 66526426865689) (leaf 4456897))) (.fork (.fork (.fork (leaf 4571561) (leaf 112705378295877)) (leaf 4506063)) (.fork (leaf 437603017411) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 438945358537)) (leaf 1143928535060736335292688089166)) (.fork (leaf 57662313) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 56367819) (leaf 66528305913909)) (leaf 87421577486363)) (.fork (leaf 4358501) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 1247920940039705221737177874552)) (leaf 58383297)) (.fork (leaf 4374813) (leaf 4440469))) (.fork (.fork (leaf 42682916941) (leaf 69825498701855)) (.fork (leaf 141304358772929) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4506059)) (leaf 4301323)) (.fork (leaf 130307497500845) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 121510330736797)) (leaf 134705544077493)) (.fork (leaf 4588027) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4538849)) (leaf 1005271996146377638875499642902)) (.fork (leaf 990414902064898750246514917392) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 43756789853) (leaf 732911281978543932467369508872)) (leaf 4309293)) (.fork (leaf 48934106505241) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 136904835670185)) (leaf 134705812644067)) (.fork (leaf 106115691372719) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4506057)) (leaf 4473301)) (.fork (leaf 99517816021045) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4342041)) (leaf 663578176264681548157429039108)) (.fork (leaf 58022805) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 40132468775) (leaf 58384767)) (leaf 85221614641283)) (.fork (leaf 54532587) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 688339999733990172990103502854)) (leaf 68725718556749)) (.fork (leaf 4292909) (leaf 55777923))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4268551)) (leaf 4555235)) (.fork (leaf 53331750035473) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 53328528744465)) (leaf 120407194820635)) (.fork (leaf 53330676293663) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4424185) (leaf 473711993635)) (leaf 106115691372703)) (.fork (leaf 635) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 55630449)) (leaf 56171187)) (.fork (leaf 53795217) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 633)) (leaf 136903762026697)) (.fork (leaf 4555177) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 1109271653573455062323789299776)) (leaf 114912858317001)) (.fork (leaf 4522497) (leaf 4243757))) (.fork (.fork (leaf 69827243728991) (leaf 18144022437911)) (.fork (leaf 434515632827) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 990405230067978467210733617168)) (leaf 457066963705)) (.fork (leaf 54663675) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1010224360840251973481320742936)) (leaf 42336097181701)) (.fork (leaf 713101823203226734181224742928) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4292989)) (leaf 4342049)) (.fork (leaf 4522451) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4538779) (leaf 458677773053)) (leaf 4391281)) (.fork (leaf 665) (leaf 119310501748873))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4489645)) (leaf 4522397)) (.fork (leaf 96214716899367) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 54843921)) (leaf 970605442699177659059233914888)) (.fork (leaf 48856629288) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 30239724216359)) (leaf 851768033450251791294591041608)) (.fork (leaf 25840603750407) (leaf 139104127590573))) (.fork (.fork (leaf 119307280507017) (leaf 4489627)) (.fork (leaf 1119166712108040132263515553860) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 139103322218709)) (leaf 4391267)) (.fork (leaf 53205321) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4227393) (leaf 53762445)) (leaf 56138415)) (.fork (leaf 96218744217647) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 445120127705)) (leaf 58384685)) (.fork (leaf 68727060930605) (leaf 4424081))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4276581)) (leaf 141304358985919)) (.fork (leaf 1129071441495703231432567619656) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4374835)) (leaf 4555181)) (.fork (leaf 99509896388629) (leaf 4227345))) (.fork (.fork (.fork (leaf 4587983) (leaf 119311441666201)) (leaf 792339655980340863884071403552)) (.fork (leaf 4325725) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 48934106112023)) (leaf 48933703852103)) (.fork (leaf 464449839883) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 53565813) (leaf 18143888220177)) (.fork (leaf 1010224360840251973481320841240) (leaf 30239321546759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 762606125262424593148619816980)) (leaf 99517413531813)) (.fork (leaf 703197093815532109814848192524) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4440501)) (leaf 53942691)) (.fork (leaf 58384693) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 14844950634499)) (leaf 62129454227497)) (.fork (leaf 48051224604) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1188490447982663666200514658400)) (leaf 72018749874179)) (.fork (leaf 121506572230797) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 131403384938543)) (leaf 124808194449539)) (.fork (leaf 1010214688548219814063071363096) (leaf 4473289))) (.fork (.fork (.fork (leaf 4489723) (leaf 4465183)) (leaf 4440493)) (.fork (leaf 112711552868493) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 53332287348821)) (leaf 131407277777123)) (.fork (leaf 44535523123217) (leaf 58384765))) (.fork (.fork (.fork (leaf 4538769) (leaf 4555257)) (leaf 53332555735073)) (.fork (leaf 792339658304644129070137081888) (leaf 4211039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 26)) (leaf 57645927)) (.fork (leaf 130303739125805) (leaf 4506087))) (.fork (.fork (.fork (leaf 53598585) (leaf 443777786579)) (leaf 4325755)) (.fork (leaf 128107132035209) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 625)) (leaf 136904835801289)) (.fork (leaf 139103322218653) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 53975463)) (leaf 4506089)) (.fork (leaf 4424149) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 53286355050)) (leaf 123710025179351)) (.fork (leaf 647) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 135805726941411)) (leaf 67626341195803)) (.fork (leaf 58384761) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4522395)) (leaf 1188499817268446144018875940960)) (.fork (leaf 123709890896077) (leaf 58384657))) (.fork (.fork (leaf 96210421899303) (leaf 172)) (.fork (leaf 767577834835439090877182820374) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 881482221023039860632889884708)) (leaf 54494462076)) (.fork (leaf 792339658304644129070137147440) (leaf 475322802985))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 68726792429613)) (leaf 30238650343447)) (.fork (leaf 110511187435657) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4440571)) (leaf 114912455172233)) (.fork (leaf 140204578660475) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4571523) (leaf 85218258296859)) (leaf 435857973953)) (.fork (leaf 101716973658265) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 140204444672215)) (leaf 52822711)) (.fork (leaf 58203051) (leaf 58384695))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4374849)) (leaf 1084509830362490931463398277174)) (.fork (leaf 30238247673863) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 649)) (leaf 122608365592731)) (.fork (leaf 53823291506) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 66526426882073) (leaf 52228882915351)) (.fork (leaf 940910596906454227163330347068) (leaf 648721082183211673325238550535))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 40266702889)) (leaf 464718308107)) (.fork (leaf 4571573) (leaf 4424141))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 643)) (leaf 96218475782191)) (.fork (leaf 4473335) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 461630923525)) (leaf 114912724066449)) (.fork (leaf 4407767) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 47832447000599)) (leaf 476799378221)) (.fork (leaf 123709622493385) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 67626072694811)) (leaf 136905775440087)) (.fork (leaf 68725718556701) (leaf 4571545))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 4276569)) (leaf 125909315919971)) (.fork (leaf 4506001) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 72018481422339)) (leaf 96214716899343)) (.fork (leaf 4506093) (leaf 24740957921293))) (.fork (.fork (leaf 140202833862871) (leaf 65424633258007)) (.fork (leaf 812149115899509316028228730888) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 140203773255855)) (leaf 141304358985975)) (.fork (leaf 56548065) (leaf 44532435656717))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 35736342732825)) (leaf 4596271)) (.fork (leaf 52212482138) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4227369)) (leaf 53332690018385)) (.fork (leaf 1247920940039705221736103870584) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 931005867666333557036501762104)) (leaf 55433817)) (.fork (leaf 85214231748619) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 35738356146207)) (leaf 55253571)) (.fork (leaf 4489679) (leaf 47245819920))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 464584073995)) (leaf 118211393167559)) (.fork (leaf 583) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 136904835915945)) (leaf 629)) (.fork (leaf 4489725) (leaf 470624609051))) (.fork (.fork (leaf 112706183635021) (leaf 136905641074869)) (.fork (leaf 58384647) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 50064736314)) (leaf 4497955)) (.fork (leaf 4243837) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4424193) (leaf 61027123585063)) (leaf 599)) (.fork (leaf 35738356228129) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 469148033815)) (leaf 46843117578)) (.fork (leaf 57105189) (leaf 466194883345))) (.fork (.fork (.fork (leaf 58384741) (leaf 585)) (leaf 113811198828687)) (.fork (leaf 123710025162959) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 140202833862863)) (leaf 69823350956063)) (.fork (leaf 4587981) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4588009) (leaf 110512261243017)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4243835) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 990414902064898750246649167888)) (leaf 62128917192777)) (.fork (leaf 136904298930329) (leaf 51272843340))) (.fork (.fork (leaf 53017886822) (leaf 117110136316053)) (.fork (leaf 4309361) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 51133264076869)) (leaf 4505993)) (.fork (leaf 123709085573265) (leaf 4235779))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4366867)) (leaf 55056939)) (.fork (leaf 4407711) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 43435608825863)) (leaf 4530727)) (.fork (leaf 50601672770) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 657)) (leaf 57269049)) (.fork (leaf 4440461) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4522453)) (leaf 4309253)) (.fork (leaf 4276505) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 58384705)) (leaf 4260129)) (.fork (leaf 55073325) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 577)) (leaf 123709622509769)) (.fork (leaf 31339638497305) (leaf 4342033))) (.fork (.fork (leaf 44964896879) (leaf 57731139264581)) (.fork (leaf 24740152582149) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 35736342749209)) (leaf 1247920940039705215139034103928)) (.fork (leaf 469013799703) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 54696447) (leaf 69827109511223)) (leaf 671)) (.fork (leaf 16079734143533146123) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1242968575382764907675556167798)) (leaf 1158785629363639204299945443412)) (.fork (leaf 56187573) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 4391269) (leaf 4407779)) (leaf 15976151900248694787)) (.fork (leaf 86322065793051) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 107212249784323)) (leaf 4587989)) (.fork (leaf 4440475) (leaf 133))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1129071441495734758279226654792)) (leaf 54680061)) (.fork (leaf 138003407855771) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 4243781)) (leaf 101717107974313)) (.fork (leaf 4325697) (leaf 53188935))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 467805692693)) (.fork (leaf 5014110) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 39058595863)) (leaf 53331750395977)) (.fork (leaf 107211712913411) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 54139323) (leaf 23641312026627)) (leaf 111610833232003)) (.fork (leaf 123709085556881) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 87421577420827)) (leaf 127008023060679)) (.fork (leaf 64328477483107) (leaf 54483429))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4260113)) (leaf 58384669)) (.fork (leaf 1223161534459014884902752075886) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4243717)) (leaf 4440531)) (.fork (leaf 4473321) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 58384681) (leaf 99509896421429)) (leaf 473980461859)) (.fork (leaf 655) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 105015105904783)) (leaf 47833655336967)) (.fork (leaf 1143928535577249675705230868558) (leaf 4456873))) (.fork (.fork (.fork (leaf 4506083) (leaf 841863304062557166928214392852)) (leaf 55827081)) (.fork (leaf 80814775779332) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 58384753)) (leaf 4506061)) (.fork (leaf 58384665) (leaf 4211015))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 113810124972175)) (leaf 250)) (.fork (leaf 18143888236565) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 42334217674757)) (leaf 4325661)) (.fork (leaf 1079557465668652625655670014100) (leaf 4440565))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 980510172086854270676569718796)) (leaf 4243739)) (.fork (leaf 139105067245805) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 66528037642341)) (leaf 4588031)) (.fork (leaf 4522423) (leaf 4522461))) (.fork (.fork (.fork (leaf 4407727) (leaf 1158785629363652716749034913876)) (leaf 470758843163)) (.fork (leaf 4424105) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4563499)) (leaf 140200686117039)) (.fork (leaf 439213826761) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 139105067245789) (leaf 1247920940039705221737177612408)) (.fork (leaf 615) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1109252612881106658073752371264)) (leaf 62129453998121)) (.fork (leaf 7194383321030331514884) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 86322064891931)) (leaf 56892171)) (.fork (leaf 631) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 72019286745091)) (leaf 140202833862815)) (.fork (leaf 44) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1262776220732490710621275799678)) (leaf 1178595087991454503742496538716)) (.fork (leaf 44531361898509) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 62127843434573)) (leaf 139103322218701)) (.fork (leaf 100617059377319) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 55450203) (leaf 47380054034)) (leaf 25839664226311)) (.fork (leaf 56908557) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4571575)) (leaf 53330676293649)) (.fork (leaf 66527500738601) (leaf 51129237069837))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4538755)) (.fork (leaf 134705007239381) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 85222151577731)) (leaf 1015176725534081272640691126410)) (.fork (leaf 42334217707533) (leaf 53746059))) (.fork (.fork (.fork (leaf 4424173) (leaf 119311441272983)) (leaf 4424093)) (.fork (leaf 62127843385361) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4424089)) (leaf 4276521)) (.fork (leaf 141304358969569) (leaf 4243813))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 56924943)) (leaf 62128917192781)) (.fork (leaf 68727329169461) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1138976170440675999679115264076)) (leaf 53331750412361)) (.fork (leaf 4473267) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4309255)) (leaf 463241732871)) (.fork (leaf 55530505150469) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 58384737)) (leaf 105015105904687)) (.fork (leaf 4456905) (leaf 55417431))) (.fork (.fork (leaf 31339772813353) (leaf 5021748)) (.fork (leaf 68726792233005) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 51132727140421)) (leaf 105015105904807)) (.fork (leaf 120407060602907) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4538837) (leaf 53025075)) (leaf 99513654485013)) (.fork (leaf 1158785629363652716749034520660) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 79724190736521)) (leaf 1084509830362490931464203714614)) (.fork (leaf 137997233119323) (leaf 4522487))) (.fork (.fork (.fork (leaf 4407775) (leaf 123709085573321)) (leaf 4268551)) (.fork (leaf 4432411) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 56154801)) (leaf 98416693764227)) (.fork (leaf 444985893593) (leaf 4276579))) (.fork (.fork (.fork (leaf 4325757) (leaf 120406926254107)) (leaf 69827243728959)) (.fork (leaf 861672762837928402911926845516) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 15971647750865510403)) (leaf 866625127531766708720460546126)) (.fork (leaf 4235779) (leaf 64328208916533))) (.fork (.fork (leaf 138003407790235) (leaf 440690401997)) (.fork (leaf 114912858284177) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 124807791796355)) (leaf 99509627953173)) (.fork (leaf 134704738771141) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4555261)) (leaf 4571537)) (.fork (leaf 105015642808479) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 130306155323469)) (leaf 4407743)) (.fork (leaf 4571549) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4243805)) (leaf 5218911)) (.fork (leaf 35737953558581) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 66524279136309)) (leaf 45501833335)) (.fork (leaf 55528894341157) (leaf 4456863))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 4358455)) (leaf 4227357)) (.fork (leaf 140204713140347) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 46734412161093)) (leaf 931005867666333555936184696888)) (.fork (leaf 99509359501333) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4587973) (leaf 125907840344261)) (.fork (leaf 35736342732817) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 451026428647)) (leaf 645)) (.fork (leaf 732911281978543932467369525284) (leaf 4522493))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 106115557138605)) (leaf 990414901474535384244131266576)) (.fork (leaf 68727597867061) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 114912724066501)) (leaf 1138976170883411369896697167948)) (.fork (leaf 117111747322053) (leaf 44025258081))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 106115288703129)) (leaf 122606218076311)) (.fork (leaf 35738356211759) (leaf 53614971))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1257824460501553204927940493436)) (leaf 57088803)) (.fork (leaf 4391295) (leaf 4440517))) (.fork (.fork (.fork (leaf 435992208065) (leaf 137997098901595)) (leaf 53582199)) (.fork (leaf 46734143692805) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 139104664461493)) (leaf 141304224555201)) (.fork (leaf 641) (leaf 463107498759))) (.fork (.fork (leaf 136901614280873) (leaf 1109271653573446052925511303232)) (.fork (leaf 4309317) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 52642485)) (leaf 54876693)) (.fork (leaf 53330676293661) (leaf 4555265))) (.fork (.fork (.fork (leaf 4563499) (leaf 4440525)) (leaf 136901614280857)) (.fork (leaf 85214097530891) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4538831)) (leaf 4522491)) (.fork (leaf 1208302022488926717672722595944) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4571585) (leaf 55531042086981)) (leaf 4325657)) (.fork (leaf 69826572574767) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 119311307448473)) (leaf 4440573)) (.fork (leaf 4530727) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 51129505521691)) (leaf 4522465)) (.fork (leaf 4276533) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 125908377215173)) (leaf 55958169)) (.fork (leaf 29138736029701) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4227361) (leaf 4227441)) (.fork (leaf 139100905971885) (leaf 62129856716879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 708149458509379421723259224078)) (leaf 58186665)) (.fork (leaf 1129066605497276867736515969096) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4506029) (leaf 5021876)) (leaf 926053502972486242928262037558)) (.fork (leaf 130303739076653) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 46574649350)) (leaf 4407783)) (.fork (leaf 127008828317795) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 54499815)) (leaf 4407803)) (.fork (leaf 105015105871919) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 66526963769429)) (leaf 44535388905541)) (.fork (leaf 461496689413) (leaf 56711925))) (.fork (.fork (.fork (leaf 4374829) (leaf 18144022454287)) (leaf 139105067180253)) (.fork (leaf 53959077) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 96211495673871)) (leaf 454248047345)) (.fork (leaf 136905775308983) (leaf 437737251523))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4473257)) (leaf 43488321625)) (.fork (leaf 4424161) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 139105067032699)) (leaf 4407731)) (.fork (leaf 1252872095844639916863203786938) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 4325665) (leaf 58039191)) (leaf 4596271)) (.fork (leaf 4538777) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53221707)) (leaf 4440557)) (.fork (leaf 53008689) (leaf 39192829977))) (.fork (.fork (.fork (leaf 450892194535) (leaf 30239724199943)) (leaf 56351433)) (.fork (leaf 52883652708) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 127008828350631)) (leaf 128106595147973)) (.fork (leaf 4571529) (leaf 53401953))) (.fork (.fork (.fork (leaf 4325659) (leaf 4292877)) (leaf 1267728283084220674327277207680)) (.fork (leaf 130) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 56875785)) (leaf 445254361817)) (.fork (leaf 53332555767837) (leaf 95119232573485))) (.fork (.fork (leaf 4440533) (leaf 742796666782183246296282071052)) (.fork (leaf 139103053652125) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 55531042054213)) (leaf 4407703)) (.fork (leaf 4489697) (leaf 4243715))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 1208304440598833875863278780520)) (leaf 1109271653573455062324326301760)) (.fork (leaf 437334549187) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4358445)) (leaf 439079592649)) (.fork (leaf 95115071037453) (leaf 55990941))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 136904835899561)) (leaf 35736342700049)) (.fork (leaf 871577492225609516479488393248) (leaf 140202699579599))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 76424849481731)) (leaf 35736342749201)) (.fork (leaf 141304358985951) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 42145980485) (leaf 125909316690019)) (leaf 31339772813337)) (.fork (leaf 4424129) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 85221748859011)) (leaf 469282267927)) (.fork (leaf 1005271995260933923337441165334) (leaf 62129856700463))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 114912858317003)) (.fork (leaf 4210967) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4374837)) (leaf 46732801122309)) (.fork (leaf 623) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 66524279119897)) (leaf 85218258313243)) (.fork (leaf 58399683) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4407719)) (.fork (leaf 128107132035271) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4292987) (leaf 4489665)) (leaf 96218744414255)) (.fork (leaf 80823433846787) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1267728283084220674327277469824)) (leaf 58006419)) (.fork (leaf 575) (leaf 56498907))) (.fork (.fork (.fork (leaf 54352341) (leaf 99517815234611)) (leaf 46440415236)) (.fork (leaf 101716973494325) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 68727732084829)) (leaf 85214231765019)) (.fork (leaf 120406926319643) (leaf 41743278143))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 139103053717709)) (.fork (leaf 4424169) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 466060649233)) (leaf 4325759)) (.fork (leaf 1104319288916514748262704726078) (leaf 681))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4260209)) (leaf 131407143362735)) (.fork (leaf 118208171548823) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 123709085556937)) (leaf 639)) (.fork (leaf 1049843277800734667185862017064) (leaf 478410187567))) (.fork (.fork (.fork (leaf 53926305) (leaf 7129)) (leaf 24740957888517)) (.fork (leaf 48933703852101) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 123710025179345)) (leaf 134702322458677)) (.fork (leaf 44535388905489) (leaf 4358465))) (.fork (.fork (.fork (leaf 51809779796) (leaf 29139004465157)) (leaf 135805190037671)) (.fork (leaf 101716972740661) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4538775)) (leaf 4210999)) (.fork (leaf 96214716899371) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 68725718491165)) (.fork (leaf 72019286728707) (leaf 713101823203226734181090525200))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 802244385921482852506127581188)) (leaf 52229017165851)) (.fork (leaf 1119166711812874212685653246020) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 693292363247137775041065943048)) (leaf 123709890928845)) (.fork (leaf 1188499817268455153417153937504) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4292891)) (leaf 4260161)) (.fork (leaf 131403384741935) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 122) (leaf 138003542139035)) (leaf 54335955)) (.fork (leaf 970605443289509498214958530568) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 970595771292620742025836265480)) (leaf 443509318355)) (.fork (leaf 136905641205941) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4456857) (leaf 437468783299)) (leaf 139104127393965)) (.fork (leaf 4555201) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 55040553)) (leaf 127005875314855)) (.fork (leaf 4432411) (leaf 4440549))) (.fork (.fork (leaf 55614063) (leaf 452771472107)) (.fork (leaf 66526426767385) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4473337)) (leaf 53778831)) (.fork (leaf 4276601) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 42817151055) (leaf 69823216607263)) (leaf 4456953)) (.fork (leaf 4210951) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4555237)) (leaf 136904298930377)) (.fork (leaf 99516339658901) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 33538661785629)) (leaf 1064700371882249584611865968782)) (.fork (leaf 473846227747) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 69827243663455)) (leaf 105015105675311)) (.fork (leaf 4473239) (leaf 42414448713))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 65427317907527)) (leaf 1138976170883411369896696709196)) (.fork (leaf 935920755438411884356153589818) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 99509359386645)) (leaf 4473241)) (.fork (leaf 122609976598687) (leaf 4456929))) (.fork (.fork (leaf 141302345490653) (leaf 48185458718)) (.fork (leaf 4522421) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 4440477)) (leaf 98)) (.fork (leaf 141304224751841) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4260137) (leaf 57629541)) (leaf 4505997)) (.fork (leaf 458543538941) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 127005338443943)) (leaf 4358525)) (.fork (leaf 45636067449) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4456849)) (leaf 136904835915977)) (.fork (leaf 56531679) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4243741)) (leaf 69827243532351)) (.fork (leaf 464852542219) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 476933612333) (leaf 87421711769627)) (leaf 732911280207620468745741565960)) (.fork (leaf 4342047) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 141302345490649) (leaf 134705544192197)) (leaf 53332287299617)) (.fork (leaf 114908697059465) (leaf 53328528777233))) (.fork (.fork (leaf 67626206978075) (leaf 66526963769417)) (.fork (leaf 54303183) (leaf 99517816152117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e7e33e83ae973b19f4250836697371b2c5894b9987662c4a5cbc04916252e564b88b12972719a45894b9186362c4a5c7cb1300560a4a516ca2d16252e36589869d05252e2e49b8b12971318bc5894b8785ba2c4a5c2c79516252e0e2488b12970304845894b7f90d62c4a5bec55716252dee0f98b1296f30eac5894b7796221aa45894b7596220d3c5894b73900a2c4a5b8cb130a162c425b7cb1311be2c425b6cb1304f22c425b5cb130e762c425b4cb1108562c4a5b3cb1301722c425b2cb1312862c425b1cb130c7a2c425b0cb1305d62c425afcb1312ee2c425aecb1304d60a4a5adcb130e5a0a4a50fca1f16252d66589828116212d5e21b8b1296ab030c5894b53929e2c4a5a8c64916252d3e17d8b12969b1eac5894b4b8cfa074a5a4cb111626183c215850b057e1cc43434b478c5213ec29c870d048e212c0a787ef10f610640374b458f1a0a725a1cb110f960e5440c860900222cfe1b084de96132c242a182d496632c4c5168b14965f0d1c5358a69165e1cac4a9855b13aa2c943338b3109592d0643286470a262cec2b1842516822c245618b37061a10d416a83530a86116c138812b167d2d06164839f05a92cfe26b81ec967721045618b3a967b210459dc8ad03d92cde582898f14a2293c12a817f0d1e2c2a59ccb23140227fc4fc8b3913fe27e4597828515062a1c59b85de9673254c5428a8b050a177c35080b0966f27443508239166b24e4599c55b12dd2cc645383e8965f2c8c1a380b10e561a842ad85df12de2a3458bc23913a1273646e85d10511274648589d11396273444384ad00f611524e8cb03107603943ae807b110e27442564b2d96522c8c59685051272156c3fb80b1161e25bc11c807b162e12b44f98a8705092c5e31985051272156c05887f7162d2cb65918b290fee141405889f713fa2cae1428a830bbd2ca63198b2383f22c9e3e6823912162c9459389cd13a22c8a593cb27054e1bf43e683170472254c03d8a6709592c9e072845510762c0c4e58886964b273c4e98b239606221c590c75d10752c7e164839f08492c7620f8a8f15122c7258cc8410b3a22b43b28b18963b269401785cb0bbe27cc1424b1b87d212b258cc3a7157e07b258bc5df161e2a344b784ad047201ea58ac23b00b52c464838b10962717cc588c70f07f92c3e58789f313f60a145428952961f177c5418a8b050a27d44a94b0d882a29343914b0b882a2b8c3914b09924e2c1e4608b05931e0cda581c67d0aed2c06349852295ff06042914afd8b72148a57dc2570a452be638d852295ef10342914af58a8e148a579c1e30a452bc61d1852295df00d42914aed92c2148a575c6570a452ba6113852295cf148c14a81ae95cb148c41381ae95c7148c1b581ae95c315bc2f24adf8412179256ec6d90bc92b6e433874a95b3153c3a54ad780761d2a56ac9650e952b4e32e874a95a31f043a54acf898a1d2a566c8ff0e952b2e3a9874a959311243a54ac781b21d2a562c6b70e952b0e3a58287087d2b063a58957087d2afe3a587b1087d2af629181cb01a12aee291837d01a12ae6291801501a12ade29189af01a12ad63a5874f06cd2ace3a5844506cd2ac63a580d506cd2abe3a5882b06cd2ab648d85e495570e842f24aa98bca00cc1494aa78bca0c1c1494aa58bca08941494aa38bca1b9c1494aa189aa034254fc15f01a12a762cd80d095371c140684a99870a034254bc01701a12a5621980d0952703444a588249523034417b8824951f03442548824951b03444418824951703442b88824951303441058824950f03441de8824950b03440288824950703444bf8824950303443aa836694ff0344225836694fb034406d836694f70344419836694f31a7c2f24a77868a179253ac7f50bc929ce1b3850301a129c61b3818d01a129be1b388d701a129b61b385c901a129ae1b3887d000129a61b382030001299e1b383b70001299623f81ae94c704340d74a6190be06ba52fc54b035d29760f481ae94b701ac0d74a5991ee06ba52bc1af1382148a52ac1af0d7e148a529c35f035d29460d7828b0a45293e0d7895b0a4529360d787b70a45292e1f982929493021c1494a47922a0a4a522c6050525290e15c829294831dc41494a3f833e10fa51ec5dd087d28ee141843e94731d0c21f4a37887e15d43a54a35842210fa519c1af10ea2092518c1af0aca2092517c1af03fe2092516c99f052528ae14980690bc928a62f38292944f0a4c14b85e4944b0a4c22085e494470a4c06985e494430a4c35e85e4943f10841494a1d8baa209250dc42f1049286605e8824942f251c4124a158c862092509c6d3104928464bd8824941f19cc4124a0d86462092505c8250e120342504c825010a0342503c82512260342502c6031049280e412876f01a1280641280f901a127fe412853701a127f6412838d01a127ee412802101a127e6412899501a127de412833b01a127d641287eb01a127ce41284f701a127c64128135000127be4128885000127b614983110bc927ae0aa829293d3228c14949e78b1e0a4a4f2c2330525278e37a829293c30f7414949df8002240c41249dd80020a8441249db803600024ecc00110ae0d9a4ebc1e10001275600087b906cd274e000889306cd2746000858506cd273e00083cf06cd2736000806706cd272e00088f506cd) (ReplayFast.packedGroup 6 0x1c0c17e4d2f82e6342a612c46f184a177a696cb3f136d34ae01185eb12f933860c28ce099f72ffc55684db08a633ea649c8650ac6324c2124b1188762c441ac4d298e4a0462693c38b014d324e5738c929a4b2ea443d86089927324c526872305aa309c691c39f04aa0b2268fc4f11a3d348623b84071a3f16d43f38b0c9a3321945618d1903a134763d089189a3713c46164d1985aa26a40f6893f1a2f1b3411e4d1588e208c2689c70d01f52c6658c85129a230b2c0038a529a1f21042894d0d97fe204a685caad17fe204a684caaf15621b52683cc0f1385341628681ba9a07131c3a84d019676144a67fcc1f0e2d33f62d38773046132ee65d886499f7139463385da99f320b43ab851c99ef027c20a8b050c2933d6628863499e711dc39187e7080d33c6278825505920e7c16a4cdf88b6337c2ce4cdb9992167422d83530c8e10d4289830d1082336c3834cef89362aa40944c85834e3212657ccaf00312ca61258b28996332c413f4b09961217f2644cc8909ad2c2e2788b0a99db24fc4d482d499d70a74674c5510de5339e1b0854899cb2f4c30488210fb2338e24e8002994b1a5c24f8ca499c321840274cdf85aa219466ec39f1975336e572841505aa21942da86cd08ee26a449f4cd98fde1062616cb3b185a0b5266bc4e10ee5335605f8cd382760da2606cc510f4d2a066068a8099a311442d581f0999f0d843224ccd88ee2c2e20385b50fce2c2a665c27b0c352e965368ba4999330b416a4cc785821a82649cc9305a93316270846899871e0c36f4cc18d2e329265fc27b129132f63668706997710942b14c6b98d623ba65ccbdb10b52c6e5d78b1a996f0e2c15a4cb5887632ce160813d00be16ba588c13d00be22e2589cbfb162529964a6898094bb29745328b1387ca1be4589812f162132c64d98caf855a2c260b08c8999122c241384ca3814a1fbc651884a995b1a5c3924cab883e0d1c1608c99993216ba654c697077e329e2d38468967b2cf44078038994b09840374b07873e2c1c04f4ca38b4e22d4234814f0d2e3274130829b00dd32865e6828e993f143433a4c9d92c62f0432c4c9b8e8e1eca64cc05f105a04f43ab851d0875325e21d813d00bd32561c5816299272b9420a8b1f90ca2c1458f856295032a0455a8abb0369324607688e6991f23bc646c711019215f44c34c8b8eca144a644c12b10c9321e1c58356990b256410c868307fe2ca2641cc2508de1c444c3857d019223bc06e86f303de15442c6844d0eae0d7428e874708761ecc09e83c900be05dc2d78925058200bc350841f127204942ad8b0f114e2c944a9896f0472318c14e4c8190961fba63fc50d036131f65d781aa98f7092463cc82d037e1d5c40d4c7398e6272c4438455165a11bc38889870afa032447780dd105931de52a83d498eb2ec456083570d620bbc4a287a30a8a2e745368a71155531ce581883b01ca2cb42378711130e15f406488ef01ba20b2638cc3512a531be388882d130e03742be88ef0191313e5ff8aad137e0dd44a2827b0a8a00246274c6d8ab61cac1424c6b81ba20b261fcc3f138d31a61b48c610349319e1b7813b11112c6e5e98820964b275458d8b2498cb2e3415483c4961f0d1c33383b10ab624e439586a1161d31565ff8c5498c729a44e84c6191c6071262fca770606317462588ec98bb29dc570845306061e7262dc361138d316653b8ab3155e23b4625887298af1e0c49d4c5582e6204a629c1cf107e251436f84e498a30e2c2004c4f902613cc5554c4d91c60dba625c93b0f0626fa624c26d139a311e286852a988b1e0c0f34c438dbe22244a288e3107e0dbc0e78bb90bb531063228c3f86c2004261ec375093a002261dc9c718730d844db4b2f94d629a44a989d513f62c942568b2f07d22c3c45386a1186e199a59ac9f313ea177c4a986a1166930de49c855a986b25bc11c4b29834221440c78b289867105416a8b0518630b241cf4c2f984e1c8a616c25505920e7c212856310c930ae23b85b5082930a60f780a50fde212c3868981129a144c2ce8b3b08b60d4c21a83bf0b4e11a434b872502320a72613c98f0d1d2c16582817e960f2c1c04a4c258fee2ca2591c0b116452c9e4388b26984719f445b4c218c1e0afa60fc77508d5307629e81dc98370e640144c19933a1a6a60bc3430fe530562808188982723542e34c1184ca1ca2607c41b0155303649a862c98170b6c3c94c09891e047a603c3a9008530164b4865e98070c4c3e34c01899a055a5ffc8a50b212ff611b86f697f70f8c03c4bf981c220d25fbc52d03912fd64d686a697e70d344014bf191ba17425f7c2770e712fb62848b1097d7064c5884be991b62c425f3c5cd16212f961378b1097c71ccc5884be18cfa08ba5efc67d0dd52f7633e83d897b72c441fd85e497b32c4404685e4955b2ab45884bd78a762c425eac1db16212f4e1ca8b1097a3009c5884bcf93362c425e6c69916212f2e1a08b1097931fc45884bc789fa2c425e2c18716212f0e1518b1097832c443ac8b12977f2c442278b12977b2c4406f8b1297772c440e38b1297732c441bb8b12976f2c443528b12976b2c441a48b1297672c443ff8b1297632c4438c85e4975f2c4420285e4975b19f403a4bab92022c425d4c5ed16212e9e14f8b10974b19f44d14ba38cfa21ba5d0c67d0ab1)) (q (ReplayFast.packedGroup 6 0x328455a8aaf1a2a2e54158809d09d534560a780e3193a2eac25e8c13076a2ddc275872100dd32861ac8baf19422a0c5358a691a2a0ac45a88789021e28542ef8c83034134565ec8a07156a2abc0a780e3193a2eac1da81cf14ea2e82650cca115862b0455a8aaf1836245c6d7814f01c60ed464e4d739b52357c379803d0c5213ec29c808b0cee2a246d2830d05f2239c68c84771a3e1b141b2895d10ca2c141648cdd0a2625344c0870d10961fbc05281ef1142163420c833f048e1854574858705de0e9431a88b3150635c45968c63047229ac5348751171a35cc6af81ef11421d4468c8477184e16d420a8b8d156a2abc5218d151b4e29646c78429029e36ac64e809f18260ed45c284eb126201ba6c7cab3155e1bb46058cee9ae71c8c41687570a3a10ec09e81a100be11bc6558c830b5e04942ef82c11ae611b4597896f092e365c5ba8d8f17062e143a2809f174e0bb430487cb078a115c3264db39ae22cb423781a09b5f2e5415884ea9a1b306c48b4db197b22dd46d8866d013e2dfc0df82491a1936c65ba8bd91b59345660a80e318ee2e640a74d1f9a3e101a6d4cbd915122ba42c382ef06ae21946af86f3007a18a427d8539011619dc6d2830d05f2239c68c8477160a18541648cdd0a2625344c0870d10961fbc05281ef1142203c01c8da91a2a30542c68407150635c45968c63047229ac5348db1014a07bc2c68c63047229ac53484f1184e25744798723105a1d5c28e843b027a068402f8cab190616bc2ef82c1165e25bc24b8dae9b6316d420a8a4d0e4620b43f387570446257428e843b027a068402f846f1956320c2d787110bbe0b044c38b2f0afa25bc0648497103636c45ff8dad11d22f3c3158bd10e8a06fc04f80e70a2a02046bb4db1971e1d44154884d078936be2f88daf1b5a2f3c5e88745013e039c04083969b5f357c05281ef11421d445c682a908da0f126d6cbff0bb534566af86f3007a18a427d8539011619dc5448da5061a0be44328b050592337440780390a2625344c0870d10960cfc574858705de18d45598aaf0b661bb46058cee9b4f309c6d385b5148610526d4cda915322a24574858705de04b4367887717a2357c379803d0c5213ec29c808b0cee369418682f910ca2c141648cdd101e00e4289894d13021c34425833f01f6239c5618ac1112a251438981330c6a0d5c16a839f084a158c2d981ed115a03b41d38a411a2a2acc55786ed181621ca6d5cab5155e053c5d58be7097934565608ab3156222046b287010ed2117c3098d149b53357c379803d0c522a246d2830d10ca2c141648cdd0a2625344c0870d10960cfc574858705de18d45598aaf1b52357c379803d0c5213ec29c808b0cee2a246d2830d05f2219458282c919ba203c2d980389b531bb46058cee9b4f101c55a8aaf184e1f9c2da86c5082a2e3c63b8b771732053c5d584bc9b4b2a0c52784151abe1bcc01e862909f614e4045867714a220b43918da5184e239c2da84771a3136965448a87150a1ea417c8981061a1c344ff81a11096177c3f780a51905368e6078ab5155e04c45f387bc9b4329d45448baf17e23684205899110321ae44df82ef128a161c2a28aab15da2ba26d0c45f1aaf2fe45d78bf11aae20626cfc5ef06b936765288a4f1add2c8e59182849b3729bc538859e9a7f2b045618d3f074d36665fa82449b2f2e3407e8214962f040c1a3841f024a2a4c59a8b169a632e341dd8761042a34c41f64c8581ba32126cacc2116e22da44c64d93940e0812614cc29061936463858bb91231363e38889870afa032447780dd0b1a22843ab87510a3a36365c08b109b1725bc2ca4d8992521ba45144d8780b20f0c6114d85911a12cc165840904821ebc10a805b1432283c5024d838b0212ca6c0c7c307f135fe3d489809afb1c344254d7b943e086a583cb0705a935e633e81f6990302943868c809617293c5288b0a9aef12045b4861e9aab2fe46aa4d7593ee27f459581030e22261c2be80c911de03744164d73808e13440ad8b250762254a59dc59d08b60d4c060820d02e20af401285c310d21e34392829d0d2e2cec23485130b4e191c1df4d7181ca115441d888713962c0a6b7ccc9163e30ba6b6c70307812cde23b8a2f1466293c5288b3716161854148809f172a06ca6b5c2c11ad3147464bcc970b5d2cae1a389390e561a845954cdd85aa337459d4d67951a1844326815b13a135965568bff1025358e5598aaf15c217dc3ce4c31966e30c416a4d6183de16326afcc7303412cce5568bff11d12cd65498a91151e2a241a38b0f166a229c1428b250e562ccc4a94d5d80c22dac3f04b0d95ce2b94582c255160a309c5864c8f81ba323a6adc49d06e935664f185f90fb5355e61f88209aab1f2c58d4b15945a2ffc5c28b149aa710f45dd88f09aa32fe43e58d4a9a9b2ffc5c68d4c9a9f1e242f4810e9a9b20f45c185789a972ebc4108c3f1399321e64384009a9334f462089cc98c30dbc63089cc9a8f303c55a8aaf193a2614661ccc303cd351645087509a87095430a4d41955a176c09b88129a7f07b464487649a7b2abc55882069a77223c67d4d3997b6114c570885a9a6f0bbc4de8ac49a6b05dc4924d3397fe2ab44094ca986c2207a5a2c30d196208340b882bd004a170c4348b450e4a2d046544b1f95c6105458f82d49a63) (ReplayFast.packedGroup 6 0x3a5e2c5801316e53a562c585a31409275e2c5861713ad3a4e2c5822d18ed3a462c5887f1b253a3e2c5884316953a362c589aa9d17162c47e4e898e8a09a41714e878e8a107c24b4e858e8a24e45934d8b92a619341d8815a9ae3254c3268d8b1ae13a0e3c1889515d13a063c1800f158939fe3c18905178539f63c18545155539ee3c1827d152939e63c18641173939de3c187c89ceb1e0c2214e738f06196a587c25b161d39c62078b0e9cdf27245874e6d8f7e31da735c89918ed39a60a58c769ccf1b1463b4e65836e294a731c52514a5398621c8a349cbf0c145b94e5d845228a272dc4b9145139661bf8c269caf128c6c94e558f4a364a729c56b1b2539462c18d929c9f22bc5024e4d82ce2812725c04b0fa939261e687d49c8f1d9c5a54e4580ca2d2a721c463161539060a28ae89c7f0c245744e3d89762ba271dc0a1022938e64188ac49c6f0f7c5e14e3590b22aaa719c199152938c62ec8a949c5f239454a4e2d8ba62e72715c1d111cd38a63f780a49c4f107c0924b29930e2ca2581c4d1160538964538b0387d22c0a711cbf10c8a10b4008851a9a9330146a44d3b983234ea67dcc1919f5317e5f88c5e9a332fe468c4d479832351a670cc0519c134ae6028d2a9a3b2fd468e4c5997e231626a7cbf51a9d36be6108dae9ab32fc46ac4e2198322612692cbf51a49387e60c805c9c3b30641974c0998120b0a70dcc0908e13866604877a9c2f2fd44974e1597e223b2709cbf10bc138465f888189c1f28ac4404e0d9836181a705c9ed0991382660d82ba9c0f304c26c4e0598260592701cbfb0239380650487d29bff2fc43ed4c119822007a6fecbfb0aa937ee5fa87889bf330842754c0f981e12f26fbcbd9039d37d661087489be7303c3de4df1981e05226f7cc0f061537b660c867e9bd730643ee4de997ea0fe26f3cbf50111379660c84e49bc730644c24de1982203da6efcc0507713776602897c9bb730141034dd9980a013a6ebcbf50c113756602856c9ba730844c64dd197f605626e7cc210bc5373661080cc9b972fd40874dc997ea0b426e3cc19072d371660781b29b8730841984dc198421a1a6b4cc0507e932ce5bb87fc9a7f28dc40a4c279412201a587ca570f0d32d65d880729957301436a4d1b97e20692585ca57132530a65c68c289b5b2ab46d64d9797fe365a6c9ca2d1b252cde6078b369af72fe46bd4d0b979e342a684cc051a1134f66028d3c9a832ffc6a04a5d97f6297258dcbf916352cc65ff8b30993b303c64e4d539842354a6c8cbf51b212eb653d8bac96972d6c5a54c77971e31da6aecc211ab935de5fa8d7698ab2ab462a4d2f979e34ba68fcd1f078535ae5568bcf1b59332e665877d0a2635ac1184d19943e2e1c4c44b3983422a3c5a083bf0b4e11a459c8c051a322d146658513129a2604386884b067e1c543764d199a2a0be44738d1908ee06845858d1b0b1a20b46558757024a147465a8b0e96730c344168b39058216bc02f813d087614743ab858d03de02944cc87150dd930b65f88ab3155e184462f4ccb9046332c5718c2d184e1c8c1dd8761148234fa6b3c14f116a212a665c1111a7d34e652a8ab3155e317469c8ccb084535ae5978a8f16820efc2d381a101f61dcc38687ef130202944a681ef105a0c342c687571ad62ce268dcb4519d2346c289894d13021c3442587ef067e10646b3871500dd2cd624e85b099932fd42f0801106ea0d8424e84df0af6246454e87dc9acf2fc43768ae10606359c62c4c2997fe016a625cc4b19dd368e5d48da296572c942ad8b2b05820682585cae509e22c2c6648c28963b2fec3c84b2197f6122a58bcb170de620b40f785510b1a2c8458e87570472049428e8b35087632cc0d04c399872207a58ec82d163a1d5c6b487789b7f26dc6dec3610e4d36ee1c882609b7321346a64db78eb633ba6dac23f05662c126d5c4c110961b6c3864d8f950a2a1c4e68d490d72369e5ce838b0f4535c61538d709a6b1d1c3d983c91a69320e0128d73857a2c360b88cdf841a32c665880c106a6337c1648b0d08b635cc2ce4c8f86a610d258bc82d191e2c5a68ac6771943022c6d8c539165f13ec5a2c62919d12cee0a989d993b22cec6ce8b449ae7367418649d999262cea674c03d0de6357a639cc730de61544535829c965b2cb40d04c7398e60682590cc63053930d661a8ce9164130d6534829c965b35c42378b2c964331cc0d04b0396422c0a6bacda91aea156a6d4cda9186a27644e84da993aa254c68fcd1f1b52034445883669b5336a441287ed01a136a600088cb06cd347e68f8da9000216f41b34da9904a0cf40684d1f81a205a41b34da597f2287c46c8b7b0afd3376610828c964b318c11c8a6b14d2199c4b788a7164a254a582c865160a0b2466e85131abe1bcc01e862909f614e4045867718c608e45448ae90b0e0bbc6d2830d05f2239c68c84770c2a25344c0870d048e212c3f780a5083207bc2c68d1f1b5235cc41687570a3a10ec09e805f0b5e06841608b2f12de32ac24b83650286088c4168db306ae2f646d88bd10cda36b26d8c53306ae07bc2c687570a3a10ec09e805f11721c444c3857d0192206c6d883f7074a0d8c318809f19420d5c5e78d6504920e1c0df8d1507ee0d8c5618ac1175e2fe458d852112da343268ac359143e23642bf4ca18e8a))) (q (q (ReplayFast.packedGroup 6 0x23c70a4d2189e234827ebcf1119213f566448f0e9fa731ac6464fd19c523f027e7c95d09e23b446158d43172239b27e6c011167e1ae47538fcb974e2a0c7e4cd991f4e3ef2666cccd19d93f1e7438f1d15063c627e2cbed00da14bc6f84fc393fe30944fc8a831e3e2c8a7e0c1ef19d616347dfcc991f453ef65d38dd69f7727e45918faf13fe3c646368b25195a331c7dcc58d19313ede64b8cad1f593ed653d8a7d1b313ece5288a4f1f63350c67b8ae3185d299e6818cf9192e27fc4fc8c371f433e846634d719ae2299c326866702b5299e53389d09f5f367c69a4fad8b1a33e27d5cf191d0d3ea65e68f329f4f24cc7b54fa5979a094c1248f33187635927d1c9ff13f22caa7d0cf21150631b27cfca031402347c1098c22999b294452784f119993e767ce8a0113fe27e47908cc7151a2a2c54189d118da31c27ceca0113f230dc5918f9b950e2a1463889d09f3329dc34289cc999330646644c53940e2f646294b0380b212b444389530c9a09a43cd86c7160533965fc8baf19c9310e5ff8aad1885308e02c8c2296872fd45a14d4b97f2352a712c059095a221c4a983b11c493e5e02c84ad110e19340238b029b032fd45e48d809aa32f4c6a84f95971a2ffc1cd85789a7f2d74381800b1a7d3e4e4ee8703007e382a7c8cb5d0b0226e469f4cb994aa04ec4958cb89c1f127417a8e0e9f1f2d7c06388790cdd3e365ae891d06e234fa6fbca070a4e0aac6fb4f8b8716109c05a4f8996be1874026866e9f0f2d742c586b31a7d3e1652a878308f632e2659c7830d4632ca7c1c783094e383a7c0c7830e6a02d27bfca070f0620fc6fb4f7d96ba06f469f4f7b96ba06b469f4f7994aa0b3465c4f7794aa025c65c4f7594aa186c65c4f73940e1d8c6fb4f71940e03ac6fb4f6f940e11646fb4daf971636ba634cbf917aa29dc5d78bf10cca12d44248c69051d3db653e8bf305ad3dae53e8bf3022d3da653e8bf30c4d3d9e60f82509ecb307c0be4f63943e2fe43704f61943e2fe44c44c6597fe31927afcc17157202b27aecc0302253d6e60080d69eb330044174f57945e30544004f55945e30541a54f53983e141a518cc171462132a7a8cc15156e164a4f7cbf313de20a27a7cb8d17fe016a7a6cb8d17fe0f127a5ca1f17f226227a4ca1f17f215fa7a3cb8d17fe08527a2cb8d17fe15e27a1cc1f11793d0653e8bf309113cfe5fb86e29e7b2ffc55685169e772ffc55688e89e732ff41074f3797fe2ab40ce4f35983a0e0a799cbaf17f2208263ecbf918f93cc65fc8baf051d3cbe5fc8baf0a413cb655b8c150df5301e5598c07157a1cfa5d2c9ed093a14fc5d24f2b93da149c0808ba49e53016425688870cce38925d6cb590f061bc45d64f2793da1e0c1ce8ba497bf30045578bde97bb30045578bdc97c330045578be0996b28dc09d889f19693c9651b87830dde32d2791ca3702a232d259dc82d037e2cec2f786ba990b20b464281be9b3f20b459d8d9e99370d6464d83c909cd2ca61ac8b29019215f2663c1a1198e177a612cc25034134d669a81a09e43068416083469e3f068423785049e3b0a143a285cb092d2c9e14287450e562c9a78dc2850b960492691cd2305a92c261d380390eca203a647c3a7061a2c246474d29874e00e458486ac9917322c1d34c9199220e9a650c30d098232844a68052995f0c3401c8caf0869335e186845b191d2996532830c9a2b345417c830c99bf053c1188cdf19ad2cbe0a78231165e22d407d4db19b62091c0a74cc5829e337c6624b0d961a182c1184d138462344c5974d73853a1bb46b983911a51320e14e806f1906234408c4cad853a32b408c4f19805e177a6a1cd43013d32c6658857309813c5e36d84c09b771bb40378d731b753c56376806f19d2266420c4f138dda26640524b45968a0cfc3764cd980de33646744d1790ca345c0f64cbd997a2192788c8ad03d9322664481ec9e1f00e422d86ac93b300e4420880e9a0727646814a358e06254451a4a298e0616245144f0d8e0625cc3ea4b4b8e0611745a54f0b8e060f6a784c70307d93c1e38187b49e0b16043258a3496e716041bd8b729e0716040778b4a9e03160410f4eff8b0225d277ec58100e13bee2c0825c961704ec0798b0a95d304ec3dd8ae8958b04ec2948ac4955704ec23c8aaa9df304ec31d4ef78276271277ac49d0c4a0452779c49d03862b12778c49d020e2aaa5cec49d0e7a2e72777c49d01d13bb624e85a49dd712744044ee9893a00da773c49d06413b9624e841c9dc712742114bc386c201dc5e14ee186c202ec5ce4edf86c20cd276ec36104853b6e1b0874c9db30d8412f4ed786c202ba76ac0c7106e2dca769c0c7028e28a26c9c0c705e2364a768c0c712a93b3e06386509d9b24740628a349d97247444b8a2898ef247425f8c769d9324744b54ec7923a0502762c91d0c9d3b0e48e83009d83149c11a8bc29d7f149c3c08aaa952b149c2888a949d7b149c0ca8b9c9d77149c1334eb98a4e234a75bc38b003a2c2a75ac38b0b0e2ba2759c38b090e0452758c38b063a3802757c38b0e822a52756c38b03153aae1c584aa9d530e2c25b4ea78716105a752c61d0f5a28d2613c61d06a2309a502c61d04822812751c61d063e1f52750c61d00613a7e30e87c49d3b18743114e9b8c3a0f5a74cc61d099d294e2c5836d14a5) (ReplayFast.packedGroup 6 0x357c7898f1503de40ec8888d44a1fb325c7908e27208a34044f28cbb19e225745928c371fee2a0c663905b15662abc7438ba721fa29e43ad902304da302c6db50fd99262d041df8ca71abe3c4c87e81ef22123512888c0090af6443e8848de5221b3cec152910b89c62c12884c3f109b62c12883c1910425279664b8b2513ca3fda760cec11bc944165e68daca207369458849e5992e2c9461b8a83198e32ec67886e513ca440608d8dfea1ff07bc6a250fd99262d041df8ca71abe3c4c5a281ef1a8a35ac68284b118160ccc0488f1519fa1e846f58de510da0a9458250fb99f216340f78e291afa29945728ae720b143e605b8a431ccd43de6058ceea1eb12d468d50f397063d3a7f1cfd119fa3f8a878c5cf163d430e4fe89fb21a635dc5a790c2a1df27f44fd8223218e432c1095073a0e642c2876cf211d0d3f4632383bf1abe344c67e8fd0a1d72b8458250e99a32326a873cb831e9d439637289e31bfe25744638f4ca1c72c947908b2b1d0e046c8628cf119761a244ec50c593fa27ec3728223218a37fa67acab715722c5c70f8ec1210930266048cf519dd43865aa87371ca1437e2a98d58a1bb2f9c0858ef71b9941b632383bf15622acc6be8cfd14ca2ae470c86811811435e54490d694cf357c5928d031a8a299c0f78e291afa2994544906ca1b7424c8508cf8a1b342444d28e271e363c845448a83192e3c6486bc9ff2161435667e84731981434e5c38dcaa1a32d3482f4d099e7a30ec818504fa09e3422867cb891e9543361298b3a9b7f36fc6fe4b0393fa27ec1119091134a29ac8638b0321972d3c864c9e91f15431e0cd8d76a18b35dc4f090c38336084a860d011192d42fe1da84dd217b127c6b38f17160e2d444088b8b1b91422605b8b1f211230ba85dc49f160d42e66808cbb19e2257424f8b07216f2e147a750b5992e3efa859ca8f2163299467c90a19afa42be857858ca15b2d344fc8a651afa27d46318a6b1b16278c6058c13197633c48568e51200a305475d817b214142be71481ee9b6330542978e5116aa36c2824ce2719f2412284fcdb315622abc6ed8dd512da306c84f50ad93c61b944fb89f514d60e3c6ff85531c4a2d4c72250ab998207ba83ac95d13c641d47a750a9982a14bc72890a796aa359a75dcab1155e3aea852ccbb19e225745928e8717063d3a851c63518a23862760cc570dbd3aee1368ebb016532de5448b41077e2ad45578d7d1ace32dc78b4ebb9d76333c7608ddaa1432acc5578cef1689427e5888b811e95427637289e5023637fa84dc86d160942165598aaf2109426665d90351c5633b464b908b12ba2cc484bcb75170a2e045838c9b212b21244b6908ca12736746498a64a123367c69a508f94ca35f2846cab1155e413c6ef508ba06a38ac6788ccd197633e4680858d03de38a46be8a6515ca2b9c690508981fa3d32843c5cf20fd42166778f12a10710a4840cb991ccd41fe5a689eb1ca141f65258e66a0f72e1c0a1903515862b047a481911e22084c6489079969e27a41b98e44a0ef2d3c109507596d23942839cae715ca41c6691906fa0ce30ca7dfcb2520d630da836d06d151e3efc532506d964a30dc67c8c9720d7331c4f98ff6a0d333dc6a19067949a30ba832c9a51e3a3a1c831c9f31e31418625a8ceea0bf27ac4a08e50a0bb02dc7288a271ccd416e4268f4ca0b330bc615505793b232ec678895d1e9d41565588aaf1bbe12546ea505395622abc33288491bbd41466c187af1e9d413e66a8f30a09b40d47158ccd20972a246788cbb19f23404640c58d14ca32040f75049992e3c82823ca83164a30dc6638cf9192d41165358c631f2f362c4e789d313aa3e5a821c88f207541067908cf9192d32de65b8c9ca07f3224645503d95863f5281dccbf1dca2ac45578d3d1d8337541708ba29bc32d041df8d5f1b62359c7e8cfd114c932de5f383a5196e042c77b8ce708fa2f645358bd11bc20b1c42a8b050b423de45538ec09bc32f446f08cdd15f640e62d08b0493b340d45618f1113b140de5928db3192e2c4479084131a323a1a81acd5f1afe34546be8fd09f1714647224ec19d822d7c7c54d179efe26fc7084e2b9c562b0c68b5033907a2e0c7a78e171df61eba818c2531e5d378655a8ab11bc140be5468a8b1cf140b655f8c8aa0573ebc4d28a0113fe27e47cd8f19151a2a2c54189d11e3a31c2814cb1f0b39409e6ce859ca04b2f5479750239bee3fda810c9a71ba1407e2718f3ca03b2a1c5428b9c9f373a1c7cd8b26a03722fc797501982223f7a80bc9f913fe331c591501596ea2f3c5e490111676404e1cd8f46a023340c67c500f951e3ad2806cb5f06c209cc05a500b95ca38ba804cb951b81401e78f8c251d0a2a0c4868b22a00b33646be864714ca0efc58b8ca7198133a66638b22968f2d1c674500399da32f2800c7a104023ffe6b38cd89ffb2e0c6e54ffb97023d227fcc1911e913fde7908c6c9feb115c1f58fee9fe3329c7148f131fe23f746b34ff392ba050c5c08f4701323d227f8cca71c523c4c0068d669fdf3c646364feb9e423faa7f6cc251e3e27cc5914feb964e3f947424fe99c4e269478c89f31e353f9e4e789d31e513f964f98cc69a2b35fc68a8d7d1fc738a458b4fe190c63dea63bc5cf18ed3f7e5cd8f7a9fbb27a45ab8e449fb73adc1e38dea9fb3)) (q (ReplayFast.packedGroup 6 0x2c845be8c78a25f340465d8cf112ba2a0c5928c37192e331c82d8f2114ea324c5a083bf194e050c6af8db315862b047898b4503de3514605912f2266304c5a28d7d19262d0465d8cf104462c9417687d71d0e3c5c4088d76a2672c1c89987a11ad63c5400489311ab627343e590cf162144ce74390ef16222f346d680091ab6338c77689cd1c2a199429a9132a25f340453a8c9316820efc65d8cf1217a305415280e31866359c5218b991ccd44e67fb8c972272446c89e9010a27334045928ff7192e33e42c681ef19262d041df8ca722723c4c53b8303227644bc808513d9a0232ec678895d1a4642dc7a68b0701fa0acc617509598ce37aa897cb251fee325c6808cbb19e225746cf9091134a43cc7a78f1d16ea2de45c08b3b19361f2c1298d4aa27334045928ff7192e33e42c681ef19262d041df8ca719761c5466080cb227234045928ff7192e33e42c681ef197633c44ae9091134a43cc89790951e3944e68089129086244e424f8d6f160d44e65928ff71a0232ec67881431b3e42444d28d3d20aa199418a8c1b19363c745c38f4aa27744ec30881732272385289dcd01192629ac5348e2f1c66356c6268e1508be3cea89ccc3d1e7544de3e58c9b17023fec04c8f44a26b1d6c6db911f04d944ce6868f2ea26329d46fb8b5917562e9c6b38e87056242fa6b7ca451a0232ec678882315862b046448c8b10c62e4c7bd876110160eec7338d6ea25f34046498b41077e329c65d8cf112ba42dc583849f0e2a3302621c863207d383e5ca8a450852399a7d5cd01197633c44ae9091164a43cc82d8faaa233334488c50ef9a0232ec678814315862b048118d18a233340465d8cf112ba2c9464b8f2113ca446474390f3150630dc6638a75207a088c6af8db3181643bc0f78d451c1e2b8c152911f217a310c70e89a1182611948618f5f1622023c5e6912f1c29383e5928c971e423a1c5418c37198e27f44fd8a7517b22b0458284e31e7600246ad8ee51c1e273470a9079173e0ce45d78ef0a25f30f46d651199a02291453a903d197633c45598aaf174e302c88c875b18a637dc176826d160e31746198b91039a399a88ccd0118162e9c5418b25186e325c6638a7517b232ec678895d028636cc6468d5f1582416c58181ef0b1a35145e78d6b00121ac44db8d051ab63dfc6de84b1139a385415287cb08be0ce429a8b051c1e2c447788da5176631e458e8b2103b2448e57f8dea960729d46808c9316820efc653871519821e8418a8d8ea17b310c6f250ef95062c9461b8c97198e27f44fd8a75207a34046498b41077e329c65d8cf1044638a46be90ef198241e46a490bd14ea301426e80cb1b1d42f660983b5217941e66808cbb19e2050c6d98ac3158219945888b871e920644644821320f2322a877cc9316820efc65d8cf121de304c3b58d6721732eac0718c52996f1e8418a8d48a25b1e2c81f4b43968614d46a849e5a07a340465d8cf112ba42444d28b2513ca44b481e9091134a32dc85c89e502f62c0a85ccf1b02f6411265bd091134a32dc680903d13ca32ec678895d217236d458390b72212404285cc17b1a0232ec67c858d03de2a0c678895d212226948228e271d123c6482d910f202132de78d817b208944b68968d0119262d041df8ca719f216340f78f13197633c44ae8ab3155e29e43ad8cb7181633bc1368d051bee2ee485c9109224542e66808cbb19e225748798dad202132de88e8a831a0232ec678895d21222c947438f19196e442482d9010996f42444d2911d1d1241146808c9316820efc6538cf90b1a07bc789875b14f22acc55783331982223c65b8cef04da42e46828df720222ee46d6512d9fee3c6c822912d223640448798f1d1a0233e42c681ef19262d041df8ca7197633c44ae90b706662c1c66082ed212944b684889a5164a3fdc6808c9316820efc6538cf90b1a07bc7898e29197633c44ae8ab3155e44b46808c9316820efc6538cf90b1a07bc7898a6b14d2302c1998cc10f4242548088bcf1b5a34ec35883571a0a3ad488c8e7aa25b3c7460590f3202244a41368cef182a14bc2298d6718662e645218e66a237446c691512b88a638fa894cd01192629ac5348d05152a05cc79d50959a0232ec678895d1b3e42dc80a8f4f160e2e0484a8c9aa24f2124846512585da2c1a891d0e7202144866058db6a23f34146fb8bb91b5944766808c9316820efc6538cf90b1a07bc789875b14f22acc5578ba71ede3b8c6058db6a2370fc426d906ea17f2e2c6e54b039a02424454190451c4e3c645fa8cf90b1a07bc7148d7d19262d041df8ca7197633c44ae82231b7240445818cc1181642fc8884cb7a08615ec6f250bf982642fa888d03b22212c0e8488a83208a389c78c8d0119262d041df8cbb19e22c0c609876b07120fbc6b38b071756038c65b51198962124c6f55117822240fa88ac5ad2227048c70c50ff99e2305415280e31866359c52590809f7b0bb47de510f9a02324c5a083bf194e35ac68284b11816443c3d087151981443e7148c9316820efc6f28deb054a2c14436885319f9408e242903ea1fb3b8c7b749e59a02324c5a083bf194e32ec678895d164a30dc6af8ab3155e325c7908ff71c4e2a0c8228cc713ca416c08d90fd17ea43146058c130666408c3ad8cef04da315c75d8d050dbe330488790fea047) (ReplayFast.packedGroup 6 0x41144f18091215233f467781230b5a428a853d12f1a0244e44f2903d19262d041df8cbb1a4633c45928ab3155e438485390f1224a35bc5838bd10da20bb46d68d67001238a477181ef18ba16346198cf9210e3eae64b90eca25f40f489c912f060629dc68089e5140e32ec678895d1a46324c5358ac314d22b047d5903d227244bc1818d0113ca281c65d8d2319e2357c5928cc31c5207bc2c68cf9192e3c847df90f11a8a30b46198a4d210e30bc743849321293eae7608453227630cc5268c2f1b1a3efc7178e33152a325c6ad8eed1dee12c480889cd1bd642dc7d583150f962bfc5838e091aa5363630884931c2a37ac62384b0a1e327ac4ae8f4f1e9a2da407e8e5121e230ba897cd012272279481e8cbb19e244bc6c6912f1a0244e44f2903d19262d041df8cbb19e2302c7608c15215214bc2298a271ace30cc5cc8e669b1b38a40f7858d209241144f18c0b1d8230542298e5118662dc45218e6696df05ec8224cc39a0232ec67889e521c227ac89c8a07207a324c5a083bf14d62ad45348aaf198642a46b388ab193a11f40858c45152a1b7c6f6849315d22fac65c4ec195662abc7608ceea25f340489c89e5207a44bc824858d03de38a46058cc2a14f340465d8cf113ca438489c903d19262d041df8b25214e304c4f2903d1a02324c5a083bf194e32ec6788223212226943688201076a2c1c85f8f21192e33e42c681ef19822dbc7448b4d1716372a853cd671c5207bc2c6904919f22dbc64b81cd20023c8483f8e8696df093c82250bf964a3a1c5a690bea12b42546b54cc3997633c487089eb19262d041df8ab5155e42a46618d66a27340f46808c9316820efc6538cbb1a46357c89c911b227a35140f78f131ade41e4583513993ca281c81e8d0119262d041df8ca7197633c41118d5f164a44e45b78f13168a07bc6be858d19f2325c7908fbf214e304c6c68d45225205cc79d89b71b7a302c89d8aa913da332c03184b1182627945038d0119f2325c7df903d197633c41b28d2319262d046d98c8d15862d547288c1504ea387458f8c3308ca2a746178f771e2e2ddc5dd8bb717c62c1c7b286371c0642946e04ccb9ace1b441008b071d0e2d3485f5079856608fc83750a596fe31e26c6d0a7182634046498b41077e329c5b78f1303de163467c8c971e422d144f2903d197633c44ae8223164a42dc58386d105da359c7438b551ff9429e89c89e5140e34046498b41077e329c5b78f1303de163467c8c971f7e18445a2903d197633c46af8c0b214e325c7908bf11a0232ec678895d164a36cc85b90f3160e3a1c7a78bd719921f2c6c650a79a8a44a489d84b113da37ac6f28493182a38fc7288839214d2dbe89c89e5140e27dc4fa903d1a0232ec6788c9316820efc6918b2521c22dbc8529125181641e46808cbb0da235bc58350799ace38a40f7858d19f2325c7908fbf0c2205cc79d80091ab6384c83c8d0119262d041df8715200141e6743908720f230cc59c8cd8a14b340465d8cf11a4627945b78a4521c227ac89c8bf1140e40f46498b41077e2c9460590a5225201142588deb1bca305483f8e5116e2332c60a8d01197633c441c8e671865332e6b38f2d1c5207bc2c68cf9192e3c847df8e870c22048c5e78cc919960c5466c4b6f92ba2dbc581cb1f1e9a03f4617511997d63dda892cc1313ca40f46808c9316820efc65d8cf10446357c59290111a8a325c0f78f211c52359c3688201160e3a1c5c58b4d1b953ee60f78fb91e4135867908d67192e38a46b08cf8a14b340465d8cf113ca438489c8a07207a324c5a083bf1abe2c9455a8aaf2022340c6a28c9703de3c847df8e290c22359c8528e8720fe3054661cde519863272852cd01197633c40a18c931b662ad45578ba9214a11f42588df31bd62fac2498e3ea14b32346238c9f1c2636043e59103a20631e289cc9e5140e40f46808c9316820efc6538d5f15622acc60591391e262d140f7858d209233e48228c971e423efc0488cfd024616b470c817918a20f1c6f590a522523512852d03d1a0232ec678895d216e449485251399816279450389f3207a34046498b41077e329c65d8cf12122438489c912f1c4e412478c858d1a0605cc0f791291e7638a438a843108fa05b40048d6719820ed45588ac3155e2b0481d8ddb1baa368c4b68e0ca25f05ec82250e193d6438289ccd01197633c44ae8d2313ca2dbc58f8c2f01fa3d325b7c9eb145a25742e78a4b1ca22dbc5b48e5b02123d124f2d03d1a0232ec59289e52272279481e8d0119262d041df8ca7197633c44ae82231abe2c945598aaf225e40f488c8d01197636d46b78b06a233279481e91191a02291467c858d03de38a45418c9316820efc6538cbb19e2208c6918ac315821c5466080cb16063eac8089131076a127c6b38b071c1e2c7c61783bb18861d82898cd0114ea324c5a083bf197643fc85e512fa25e36d48848b07216e40446a28c9703de3c847148f1306061d6c6db913104d944be53a8a831a02324c5a083bf194e2acc557912f19f244742c68fab03de40447898303226944be6808a75150632ec678895d04462c9461b8db3191a2acc5578c971e42331c82d912f06061d6c6db826d0c6a315c6238eb91bee447c75686df1c2a2ee45ac8bb5174e340c6f28e1d011e117c29a8e87182611947af8aff1a9e)))) (q (q (q (ReplayFast.packedGroup 6 0x13b48228cc11c4e3c6c8248f211a06439c85b8b311d122c1c31f9096a24b44bc6808c9316820efc6539125227e2cac0f78e291e263ee66058613194633f289fc5b3225d4496541912f1a0232ec678895d212244925b7cf211c4e2dba844cf1b2089332e8978d01197633c41b28c9316820efc6d98c8d164a2b0c5608ccb1816422489f8b071f7229dc651861309da33f47148cd903de163489e8cf92276325c8988f211912322c4318b931bf22e2c5c48b7f1d0e2c4463c83151f493ee66808cbb225e44fc5838ccb2112302c6498b41077e329c678836510462ac45618ab315823c4c5a281ef227a3ee43098cfd1912023c6458a4110c62e4c3b08df9183a2dd470d8c871b5944fe6659089181644bc6808c9316820efc5928db3227e29dc30984ed194633f47148cd903de163489e8cf917a2325c6d68f210012356c4e683150cca3a1c8778b10a27f332c8448c0b225e34046498b41077e329c65d8cf1164a3c4c5a281ef0b1a44f467c8bd1192e36b479080091a0a356c30984ed19fa3c540478e151c262aa44f68a75062a3fdc7439119227d328e53b8d0119262ac4559808f18b2385457086b9188e38fc885cc512133203470d513f969a3942844cc0b199644bc6808cbb19e223cc6498b41077e42444d28ab115662abc844913f160e4264894826d02f211f48858cef182a1a2430990451c4e3c6c82489f30b1a3c640f78e29194633f46e385ad182e3862885cc9316820efc6538f1303de16348248689208942666058c9316820efc6538cbb15662abc84c8a790d1241147138f21192e33e42c681ef221633c45158ae1160a30cc2718b911e76399c0048c151dc64212885c87304da341488f8f3b07ce442a84ccc9316820efc6538f1303de163467c8c971e42389c3449044a27f332c8448c0b225e340465d8cf111e6324c5a083bf156229ac5348ab3155e2f446d680090d6234147718b35227e33bc60a8d611cf61a243099045209216340f78e291afa33f42d68e1b1c32203460b82df1c7e371c78b85f7118a359a89fcc9316820efc6538f1303de163467c8c971e42389c3449044a1ab329c86a8e289ac3302c5598aaf19de30546498b41077e32ec6788a7907ce24244398c3314561a247339045173235847135089a25e340465d8cf112ba42248978d0119262d041df8ca7197633c44ae8d9f2122269489f914103de1a2427690451982389c78d90491e42340c8738e890c7e4262844cb07216e404464b8f211c4e1a248225141a25e340465d8cf112ba348c6af8b250b1a351467c8c97228242247fb51419a0232ec6788d5f164a16346a28cf92092325c82290751fed44fe8978d01197633c44ae90911506449634490451c4e3c8478c8c9720b640427dccca7164a3c4c7dc9124a19f356c708513194ea2c9460980810bfe211c8988d671c5233640f784b50b1a352467c83151f5544ce67e8cd8a24b02048528e87064e31346b54ca39c5233c455a8c130bfe211c6b38ca3182a17dc6198a43224944c653c8ab5155e242488f847d193942965a28ca7010217fc4238e871e2a359c5e783151a49428e3cf8d66a27b34042c68cf9192e3c848978cbb19e225746918db3191a357c5928d45165644f487390a307362dd45b48b811fee3efc63c8b111d0e422430882530f9639444f68d56a233305417380b71ace44646194b2b940e340465d8cf112ba357c2c68d4519f2416c64b8b2a999716cc8974d6397d6358c2fb90959dc63dd265ccbe31f0930b67588356960709b45d58df699872eac48491391bee11f2853d12f1a0232ec6918cf1227a428c07e8b6b185e2c7c31c907ca1e744bc6808c9316820efc6538cbb19e22ad45578da3160e27946198beb1be621ec2018cc0a147340465d8cf112ba3d3a854cc4d1ee544f66808cbb19e225747a649e58c72292c8925139956a2abc5d58be71be544be6808cbb207a44bc88d913913ca281c6788c9315662abc89e9011192e3efc85490a314ee0c0c3088c5918be38545158c330d7226fc75a8c57056633bc5838c152249428e8548d01197640f4897911b1abe44f46a281ef1c5227948088c972272302c8515079a0f2348a892cb911ccd42a66808cbb207a44bc88d8d5f227a35140f78e29227227946498b41077e33c455a8aaf13d643846b790a9224a359c5838c9d056608fc574810aa17f2e44733512fa25e340489c89e5140e40f465d8cf112ba357c59290bf14ee0c0c89d90f3217e2794503903d22720c0c53b913b1a0232ec678895d1a46429c64b901119862c0a853d0bf13ca281c81e91390606429c53b913b1a0244bc65d8cf11f7e18446168c59186628ac6619125173209d473350f39c5207bc2c68d4519f243cc85b8c97160e3c841768e86a17f44bc6098d0113ca40f465d8cf1044642fc680903d13ca44e48538c0b2146325c5038cbb19e225745598aaf1972340481e89e52272429c60590a3192e281c6498b41077e32ec6788ab3155e290c6619011225209b46778c150a5e359c5cc8e66997330cc2298ae119de09b43979129197240445f190b7160d42fe71481ef0b1a412467c9045192e0ccc7908cd9093e1e8485f8b0699873404521912f13ca40f465d8cf112ba324c5a083bf216e2c1c7a786d116d6359c13a8e66a147281c65d8cf119262d041df8ab115662abc7908fbf1c4e) (ReplayFast.packedGroup 6 0x45044b69126981341143088a771811417e5928b2f1fee325c845895d20be31b2870cab715723872847c647077e329c7898b17211d302662f8e151812403c35c4b6f8b662dba729c9eb1e9e3d345b58b6901fa364c7298d1121e3292c73650f38dba260c76290f31d2144de58e8bb51b3128065928b2f18da44bc533909120b63c625b7d0351c5633b4597912f14ce2c945588ab318162dbc678908b1976325c4ec8f211fee3efc71389eb151e2914429817b0e2a3f4482291411246048c70c8179188e325c7908b8d164a36cc70983150cca3a1c58890e7143e0bf45148f0703ca3fea72acec51ca92dbe8978715228205ec4298a67148a257460590351c5633b45b78c9721b6276450089f91e9e3d3463b80fd21f5280664b895d165e44bc84889a5164a2ac45598c6d1e36411482f8a8f1fa2367c49181231c3205e462390b31402280c89b4b6fa25e1c548a0885314ce302c5978b251e423fdc7df8b6f151e42c47e8892321e243848978a8f1bc2050c5928ab11566048c1da8e191a8e093460a8ccf20fe427c74350f193b232ec8788d22a1e72da47a7513792ba050c597912f14ce42444d28b251c2644dc3328f1d20f6326a82fd12f14ce424482d8f1898ef173c4f58b6b16d231dc72a4c09a25e2cbc5339091134a2c9460484930c22385435c80571d621f0c59d8b791e9d302678e8b831e9d371e2428fd6a1632a3c858505786062a3c55a8ab3155e32746a3885d19ce124c7718c5d1c8142c67d190b0966f2ac45578b36a09730fc7994c81a122269478d904913f232027afc4651ebd36c655b8a651b612cbe8978b2f1512423c53c8a0721b22ac4559904b18161a243099045213a3f42825d0351c5633b48978a67165e2a248478a7915062c9461b8ab3155e302c8258c0b225e2a248478a79150642445928ab3155e257482b8a83225e2c9461b8c3120e6325c82d8cc6a0af32ec4ec875b1b6e09b46fb8ba71aa2325c86b8f1921ce3a1a825c4f119e233348258cbb192e27647908cc70eb636dc82d826d18ae04e43d78df70dbe3bec7808b5917562e9c6f08e871706415c6da8d431b8e36ba82bd12f211e3b0470e8c1308ca415c6e4509d811e316470a8ae10d72442c582505790223282847c647077e329c6af8f13168a3f048474b2f8b6644bc5338b2f14ea302c38a914120ae44bc84e8b2f0e2a450454488531fa2302c6da8a7515622b0c5598aaf1582023c70a86b9002231446678edd1c3203fc6c78dd50cca383282bc9d920ae302418a863f1b1d44964ae8f4f1e9a2dac5c280fd1cce3ec27dcc3b51a8d302665d8cf1160e257485b4dc790c63a92597d12f140e43640bd9044a13b44bc84e8a66960712d48275057a25e2c944ec905721b62e0c7d550a58cca352284dce1d18ba426a823cab1155e223c59bc7a11bb5427681a8e2b19da44bc50390d915062a246d98c8d164a2ac4559817b208a29d460585b310a61c5484e8fd1228232ec04789d91c2a1ae44df8c471d4e349c62884b11c3638643b4880d108a0eb458282a51efe37945dc8b59176a2eac5d38c13093e37847b68b37163a29946508d7d1c5207bc2c6904721ae31e464b8b7903723c846a88e870f5e3bec6e450a7a1ae331a8a0c647077e329c6af8cc11f8240125a1cba714ea2fc45a14d51964a30dc7908cc71b723a1a84ecc0b151244bc6188a651afa38a40f7858d15062c9461b9073192e331c7908cf112ba281c86c8db3191a36e44268e871e8a2de45c08c791622094c84e904514ea3542661cde119862c1a665c75b14f2314a897cb251a02324c65d8b4119e20efc8978ccb228241bc58390a7214a302c344861321de41145818ca319fa38a40f7858d19f2325c7fb8fbf1d7e18446198aed18b12c0e6808cbb19964504897906f160e429c8528c9316820efc6538cf11046348c5928ac315823c4c0f7858d19f2325c7fb8ebf163e30bc1dd8c89191629044318760a1df340465d906f160e302c6498b41077e329c6cf8cf1212226945598aaf1c4e3c6c8248f2113e6163478c81ef02e63c4c75f8c3315de33bc1368d051a5e35947448bcd21de326a75fcb9121f142968a090a71a0232ec665906f160e2ab48978c9316820efc6788ab3155e302c34486131cde389c8228a75214a328c75f8ab3155e290c5c88e67182a1e7c6778b03165d3afe6198aef15da33bc62c826d067237dc5de8ebea14b34046659141225e32ec8378b07214e1a2460586131cde389c8228a7519e223cc6498b41077e2c945588ab3168a33f40478e150d7226fc00881c518a22cfc6268e1b1c3242943b48c171b8e359460a8afb97723dfa737ca83197641bc5838c9316820efc6538d2319e242445598aaf1e423c6464b8cf90b1a07bc7148f1319fa29e47378ab115662abc52a8a4317222c147338af915f630546044e6f963e30cc6178aef077617c448f8cef1cde09b449e8d051bee2cec5dc913d84923592853c5b3225d41be69186010b4241ba81cc601207145068978d0119262d041df8ca72282429c89e81ef1c523ee478950a7a14e44bc20187d1181645048928d0119262d041df8ca7197633c46af8b251a8a40440f78c971c5233047908ff720be438483f8b591ace3a1c43d90f3062a217465f8d3ca28344948978d0119262d041df8ca7197633c44ae8d9f212226948a081ef0d12)) (q (ReplayFast.packedGroup 6 0x2046d9909f16922c4289fcaad179a199484bcd651a82368284fc09d2186346478385ba96932dbc5e68b491b5943966a08aef10ed403e5448c1301e2403a892cb6f17a240e46d64f67a06a2b0c56081111fad3d7e5e78a7508be09247e68e109d5b29d45b791091b5a00246ad8e151a0a12c41ab8ead136e32a476f8dbd1db21ac45568ac315823d7c22f8535055e2ef45df8bb31efe0a945828fcf093e13740168f6d1d6e2c747b34fcf9b26448e8918cdca1732dbc8848a89225e36cc5e68bd11622350c04e8d191d8623248618c13056242e27afca751ab6385419c808f1de23e0c57182a51ebd41b66b38e289b632e3c72d50c595662abc1f38ae10f3943ee5c384131e9543f65b790fd1ad5372659d913d978a44f287ecb6f15662abc5d38bcf1a822c145768aef21fa1e725a4ca7516de2ebc5e68d651a82117c5828e1515da313a83bcd7716fa0d5483b8dca9823325c5b7903515862b046d68b75179a2f1459d8c9b11b2371c6bd4f5f9bca3d7c70e4f438d1615ec04185c1164a42448328b8b1f7e325c1b2822316de44bc3238ab114d62b0c55a8a69049238bc59d8f691e862adc55c8b17182238847148c131afa3c5c4da8b491b913aee04e8f4aa1c72ac45598c1d0dae3f8c0478e1aa16f380c5be8b3a96ab433453a8a0716de40d45618ac11a3202742428c89160e2c246da875b2179330e60990cd14ea2a2489783ef0ed6330a500c2130322104c7b150b9a1723782807d1391bc142b63e58d550a6a3842831cb890e423d2a866d12f21b243343449044a1b3389c86c90631e4227e48598c969903430c5884fe38c8e0efc7f150cd96de44bc5928c0b219a2a3c5418c81208a42b489790cd151e2a0c640904518162dbc5598aaf02f6423c0b9900f225e423c6058ab3155e00243588ee3166a2804677500f9e7634bc1f884db201e38f41998635228233bc490903aa15b276465d90db19e2325c1118f211fee278c0bd8173215a44bc8478b251506436c64b8ff7197633c45478ab3155e00247718cef182a39445b88b551bc217dc6198a431ccd42b66978d651d0e2dd45a690ad1b954336605912f15662abc8319045219a42dc4ec8c931976436c64b8fbf140e29e40bd8333228233d4677826d1bee2e9c8718c131d7533d660a83e7121230cc6f08a43210142de866912f20c6411460590351c5633b45b790b7219a44bc831904518162dbc32383bf194e2acc55786e519ea44bc831817b208933d689a8fbb066602448a08cf50cda0fc426d90fb1816424459289e3072631b478c90c51b2615ec71e8ab71572388287dd0fb1b6233bc31a8ee318a241b47148b171c7943ee8488b2518da440478c4cf5a25e191c1df8ca7181644d47dd8b6f044642445928ab3155e33d487d8cf5181644d459290910dca31b48808f18a16f422c64b8fbf221242da6c9cab115862abc5608cbf1dda375469e82e11c1933d660591351f7e44bc32383bf194e3eec592909113c631b467a8f18a26b2dbc884913497330fc426d8d209403302c547912f08a63a0c84c80911fa142665588ab30b5a4262893c9f9216542de0bd9134a1f736c46778ec104da304c3d08d0520ca36b45a68b751b9533d608d8c97225e302c32383bf194e431467a8a651afa38a40f7858d19f141760c88f62a18b27cc84889a5164a304c3d090c51e3944d65b78a7915662abc89a505fa15235aa866d12f20c641140bd908ea0c74244713906321b13ee67dc8d66965f2d9c5b28e5a96df44bc5b7908f165e2ac455990cd20be325c7df8a8f20ba184453b8c0b18b2385457086b9137e3a0c628861321323f4282ed05f192e3c8471390cd0d12411282fd0cd20be27e481a8e2b19da44bc533908b12ba3d3c7a68b6b16d203f482e90faa19b417c4fc912f14ce2cbc6d98c8d164a433454790b31902299464b8d7d1e4238a40f7858d216e44bc59790cd151e320481a8e2b19da2dbc8478a6715622acc5578c0b224e302c82f912f219a2a3c81a8e2b19da2dbc8478ab115662abc4f18a0109e202447e881230b5a38643898c5719de305429784531bc230ac5aa8b991486364c7365127a08a184453b8c5918be385451586b9137e314475a8c57092633bc70c8c151fa21df48a091271f9e44947a784f1170a350a85bc9d9197633c4691895d216e439c7a78f4d160e3a1c5ba8b7917022ff407e8c79162230bc3e1810504a637f41318ce31aaa43948225127893e0acc6c64a0193c644bc53386e512ba3d344638dfea10333c48408c32a0ff2d9c07e81091b12296c68850cda0be27cc4fc90351c5633b48978a67165e2e348488fbf1e32325c71390db211627644ae90cd208a278c7a78f4d20ea2d9c07e81091cb6296c87d50cda06a38ac6768c97211625748978d9f16de423c5338b2514ee0c0c8738f4f1d0e2dd45bc8b8119361f2c8668d4aa0bf40d47158ced225e2cbc84889a5164a3fdc78d8c9721b6417c4ec907f206a38ac6768b25165e3fdc64b908b12ba2dbc8978a011b3e423c5339091134a184453b90e71e9e3c745ba8b7917022cec8938c9aa0ff1a24822512784a630263e58d56a0bf2c945978ff7192e422c4ae9091134a3c6c8978b6f211e2acc5578c0b20be302482f8d9f164a2cbc7fb8c97211625748978a67212226948738f4f1e3a2dd45c28b81193642cc7d982ed0666) (ReplayFast.packedGroup 6 0xa945828f8309c63f3c0fa8aff177e2edc7b58b210b6e39f287fc1e5165d443e0bd8d0119262d041df8ca7197633c44ae8d9f181644bc84889a5208a389c7448f211e32325c4f98a1919f23c6c2c681ef1c521c546608d6f0b662c1c81e907905da2f5c887901121fe3d1c6f28b79170215ec59d8c9b19c6094c4b68f32a2772e245834af98c4240fa79fc78b1f9b29247bd4f5f979e29d43e58f5f1f4a35947e6800919c642b2897d12f1e7e450457c8c0b2276367c54190cd206a38ac6768b6f212226945928ea921b6422c858912702863c7487290b919353aa689d90cd0c2244bc79f914115f23aa45228c0b15062c946d98ab11566325c7908ff71d0e28b44f590d31c2619945888b8720f6002459a904d19e232ec42985b31fc6444c4ec507b9b6643348978f3f22822dbc605913b0c22434c70986651622287c5478c971f4629946be8e2903de16347548b2515063fdc4f589f713ea28b457c8f211d0e291481a8e2b19da323462a8bd1178a41ec63c84f11b4a350c09f8ecf013a36242cc900aa1cb18445e6866518aa30f47094c87a06a2b0c5608dc6a09b287c0a18e5b03ca3d22805c2cf0ec1434e89d8a8f225e325c7d18a651afa38a40f7858d164a2a0c7fb8af91e423a1c5a68f3f2282302c5b78db3191a2ac45618aaf158200440e28ccf1dba313462a8bcd17a22f145888e0d18f2375460990d311923b0c6d24f3f8e2a3aa257ccea9181644ec5b790cd225e184469780091ab6384c18a87152281312e3088d2f187a3852754cc0b22762a3c5b790cd225e2b0c84781730c2229dc62c8e15154a2b8435c89bf038a356c7418ea9192a31346258b33179a2f1457c8f3f0b3d32065da8b1ca2632f3c6978d2d1a493ab63e58f30a26b29247ef4fd7a06a2b0c56086211fad44ee86690351c5633b48979091164a2b0c560913b181644d47df8d9f192e436c84581431d5a45048988c9b190244bc8478a7716de29ac534900a99033204832500b979e0c54805513598164334897913b211e29dc8489035164a30dc5618ac11b3e44d465d904d22764334897908f14ee302c89a8cbb190e2c946d990d7192e3c8487284ed190d43968a090e51d0e318458890b902863b0c27888c9213e430c00486b1188a403a826cf19198e325c8268143224a325c8268143225e367c8478a77164a3d9c84d800921fa2d248748e86a24b45048728c611d0e326c640cdc71a3131863328c61169144d689d90cd225e423c53b8c0b190e2c9461b8db319e230c48398223192e3c846639135228243947438c81164a30c48979073192e3c848668c0b2276423c6438cf1044630dc6639135228243947438db3224a2d246c74c8180121ac46ad8c45139a403c3328c80a26b2a248978a651afa38a40f7858d13fa27ec64b8f2114ee2dbc6d98c8d164a44d47438911218641dc6bb8b1118f231ec5f98811179a2d241298ca1001226dc7718dbd218a30446fe513594ee44bc87e80091ab6385404784731fc5321e866912f2276423c53b90351c5633b48488b2515862b046058c87225e433489d908f181629dc5928c371b6644d44ec8d9d1976424c86d8cf11afa325c11181431c523c8466381ef0b1a44644fe89fb192e3c84678814304462a24866912f211e29dc5b78db3191a2c947a190371d0e2f345a48cc3001226dc83b8d771dc636f463c8c7b17e6204486282531bfa30446505119a282439474391190012356c4e686651622430c6098b54a23333c40a190cd1b6644945a48b071622027468c4c879f7e367c64b90db211627640a18ead228232dc83291311936371c68c5131a25e423c53b8b6f14d629a45e68665201727346ad900b18953ab66cf8fbf16de42445928a6b14d2426c8058c4b179a2f3c64d90fb20c9312e004912f211e29dc5b78ab3155e35046b2845f1c7a385455b8c4aa13744bc8478a771ab6426c70a4c1181262c127a1d12f211e29dc87e80091ab6385484dc08f0efa3f8a89dd12f22763efc64b90db213616cc4ec509ba06a38ac676913b1f7e325c8458143225e436c6cf8c0b219a4244592871510a645047f1913f20ca426c89788531fc61c548a08c0b219a19947a180091ab630427a1d12f22763efc64b90351c561c548a08b6f219a2f346058665209e21244298fe3227e33b48458dad1aca350426d90691e86023c756509ba172326a756cd5b1c2542e681a8ac31582371c68c513f862a1e8469e8431188e30460478e12a27716cc89d4d8f960e2c4404090c2a277433453a8c0b16de40d47158ced225e2c9461b8ab3155e44ec8668a7518162dbc89781431b1e325c86d89d92212214c7f18c110012356c0478e149823367c6084d8f8286088c8668a75181644bc5928c371b662ac45578f21198e435c38a914121ca3a1c6c780091ab632fc4e686651622430c6098dd5183634626c7d12f2282435c11190cd16de36cc6c78c1321862c445e6913f1b59363e8669125225e450486b89fd13f629d46d98d8f0cca41ec588513b89e233c48458cbb192e27647908cc7221244ec5958e8710a642e47f18dad1d5a0024682875b1dc612c484d513ba25e1c548a0507b828641ec68c8cbb013a2c1a872ca7516de2e9c5e78315165627348849039137e07147bf8c4d1df24392595cd6b062a3182807cc13201e364a84fd0cd206a38ac67691251a86))) (q (q (ReplayFast.packedGroup 6 0x404e5bc901299cb2e147a7516196f645825fac7a117ea25b467251018a6244028b0c7f91e9144665bc91189a5b31ac5944c6f98de3a126dfd13d178a36fa685c1731a162f3c6964f4597d23c9272ace551e89457e34a8dcca2bb2fc406587a1199131be6378f1ea2b7292472d4e39896a38e28acc997119a3a028abcb81109a3d128aac56917ce37ba8a9cfc713a145368a68da4a2a33f1c4e84e399a3600446238c5b18fa061471c514f979a413462d900ea29b3a3c09f4e39804638e2720cc5b1c81452e67590cca2932f3c6a051479d8e25746cb8c2e9c431d7c37f8fee94732dec51c4c678f4234cc6338e209b1f0c5463d911c96db114c65c4ccb974e332a51cc8d91af53b3636e8ec313062d6c7a48f4b03ca3b3451c8a3d1d962db474750eba1d638a46c78d7ca28b31e463d907b9d4e349c83d514381ce01f47f74b559e3224346364cc395c239f281bca2b02d61d827a1cdcb11f2385a88cc39b1e8d363e32383bf194e41dc5328a91152627447e38d8f195a1632608cb49195a16327e3cfc713aa31c283bcf9d192e33e4656858c9b1f30dc6c789f913e633e45328c97151e331a6c7cb4914ca27fc67c90e9992e3e825a4ca8919323fda84dd0fd202e2a34545909aa1fb2a1c542909b9f8e27425b7c5bb0e3e35b45b74fa19f4230da892c75b1a662eac8544c2d985a34ca807c9b71ac9430e4f0811b0a6237fa4f7c9e12201412e53b84b50cca412c68d4e9b96fa0d5470b4c619ff23b0c36e90dea13f26dc6b24f05871e372a703cba11f5141365e6904c96e704246c44ec799e232ea746cb5b103a3bfc7468e8b1d8e3d5452c8b730bea381c35a8f049c0f3d6c7038a3d1ba5272e2fc89e716b62d345168b871396369409f8ec31d163a4474786dd119237fc5b78dcb0f0a207484f8d8893972e1c2fc89e713962d344f98c611bfe1c747a4888d1d863a6c46489eea13f28fc7ad4c61969a27cc33c80551d363bec4f74ff9970e3fe2810cb7d06aa4082826d04d1f51444e799904d85c23cba57dc9cd1a962bec4df507b96422c740518f6c93df372c70b88f913dd434e36481fd09d2301a85ccb7d0a2a385a888ca79175624247bf50eb99d635d46398c35219a3f1c4e84d5f9abe38426b0ca770606273288eca771cde357e6ad8bcf00123592737c4b51399433e8678008996b2b7c2f58cb4a24333ac8908e8496df278c6ff87850fc62d4c5ad8a2d1d1a3a445b78d8914b63d52844c9f319d64222696cd2d1b313e065af8f809fa73f4c85d50cd986e44867e98f1ea11331bc612509189260fc48954d3b975208046eb510f8bee3dda5b7c35b1d1d3e565bc8f94a25737ac1728dec9b1b184453b83031c2a311c2588d8d2256379285dcf1f164530265e98c089f8f3f9c6384d719fce35c27e1cc6f1f853ebe7d789a513fe27e47e34ea9a25e2acc5578ea921762dbc8878c971a7642ec8878a8916820efc6538b6f192e3aa4897909115662abc67c858d03de3c4c53c908915122d041df8ca719f216340f78f1314f244bc5598aaf107a039c808903d221a09b489050899e32389c82288a90b2e40f4808910d04da302c6db4d3ba1b2423c86d904514f222a42cb89d914ce44341368c0b1b6d42ee754912f21222c945598aaf217644bc8488b2514d629a46808c93197634ec754912f21222c9461b90891a023aa48979091134a433473790cd14f23aa48978ab3155e357c84889a51c4e3a24790911d192d357e82284571abe44341368c0b1b6d357e680875b14f2324c5a083bf194e357c59290111a8a325c0f78f211d0e2e9c7b78ee318164212737d03d0ebe0aa48228e271d123c8464b90111816184c7378d6b00123b8c6b050899e32331c7138e87192e411488e8329207934ee7df90651c66325c6268d3b1a0232ec8979091134a27cc78d904508ae1d7c8444d3b9e32389c63690450dfe0fac84450bba1b2423c82290bb225e42445928c371a762a24847912f164a435c22b875f192e299c7908e87174e2f3c82f89d9197633d48754d3b9e32331c7438c9721b634ec8478c530666450269dc32913b142ee7df90651b3e325c86d90bb192e436c6cf908f225e2acc55784570ebe299c4ec8bcf066634ea85dcf1918da1bfc1f589d914ce2f3c1998d3ba282223c3d08d3b206a10c41798cbf1a0a315c6a08cef156e38f281ac7a1192e40d47158ced2116050c8978ab115862abc5608b371baa25b460d8c9b143e3d2c7b18b6503ca18347888e5b14823242875ca7915662abc7bf8f6f0d623b8c6a090eb03f9417e5d38a790eb6442482f5089a02240f488d8d6aa19b44bc6808c9316820efc6538ea91abe2c9478981ef0b1a33e464b8f211c4e3a1c82284570ebe351481e83331e2a302c866510fa25e4244592910f225e42444d289f30a624222887cf191c4e31b46dac5f920893f760068fdc98a71d6c53c8ba71ede223c3d08c531b6a364a629cc190f422e9c6294ea99d5205ec680910f16de325c67c858d03de324c5a083bf194e32ec5fa912f212226948228e271e3227cc41e80e71e36404481e8715198235bc60590bb22213aa686c817b208944368848d05221a447a5b7d12f164a30dc7908cc71c4e14c4822510fa21e43640bd9044a19b2f3c5d38bd915821e848848d6b00121ac44db8d051db22cfc6de8ca9096237a46f58de51532) (ReplayFast.packedGroup 6 0x2c8c51685f916de372c488876b1e0a3a3c7238b4b13060de472b8dff1eaa1e1452d8eca9e0b2df42fc8b6f169e3c12854d0a922793c367648da91ae2453465389f30a62046c7868ec91b5235c45a790c313c2260c7478ca70dca3b1c4f990eb1d3e36a487e4e9f9fa633ac66086b516313c3679490fd03363f4c85d8cad1a8a33ac646858d198233e4588900f0eee269c78684111d323a7c7518c27113a130c52e87e314613c3685c8d7716c2408433084f91e19403e5e68c7918f6094c8078ed718b6381a764cda91ae245346538ec91ab23b248a68ca7184a32346088ca7195a16346128da91ae227845a78b5b21d6453c6d490fca29f453c5be8e9b145a42242fc8cf91c522c446be90bd179a10c46678c7f162542f685e85f9145a2df44f08b4f16b6301472c86e5044639446ff8dcb01521e1440e8e5b14b628fc7ad4e598bf228b45be89e1169e2d6c6878ec71cb23b1c2788c011afa28b45be8b4f0dba260c02a8e911df6385c7a18dcb1d1a304c05b8cdb1e2e3c4424181851816375272ccc0b1bfe1e3c3c28cfd1632300451f8f111cba06144308efb1baa304c6e550bd9c8a3a3c72384f11d8e260c38f859d181637fc3c7878519fa3b2c5208a431916336c2f5802321793a6e656858d1646331c67c8c969ab33ca487e8c25195a32342c68f5d229e30427aeccad0b1a154c7ae8b230bf22d346ac8e9b1df601527aeccc719f2325a7adcf551eb63c2e7858378a17b3d0c6e58f17182615346ea4b13a01e300e1c3904ca29f30946468cf9229e2c4274ecb3b04da341489e4ec9980a36a46b8914d194e27cc298811b1d9236a44f9914d194e32b474e8da91ae22d3c29890c300aa3bec85c8ca7195a163467c89f321d6300c7148b1313c22d3c86189831d1e1b94763859d00aa3bec27885311512335c5448d7d169e27cc68790bd1e222c646a78d770382400c5ba8b8b1022359c6a18f17222216fc23a8be70ad2147c6fa4b13a17632348a78b109d3b351487e8fd29d933ca487e819b1fa642ec6568d45191a163467c8b11229e2df43bb89a71d92104474c8e9d1d46309c589895f0ac23d72764cd7721722d846e886611d92396438180f49cb335b478680411cb244041e88a210ac212340eb8a611461453e63c8c7b04a6453a601cc3518e63f1c4e8514d994e45346538c03194e35d47149175191a392c6088df11ee5300e7428cad0b1a41046018e871b523f9c6538cad0b1a2e8a8a6d14d194e45e461b8b63194e30dc7d68c37194e43ac8a58f1f195a38a46608c8d0b1a41048bd8c029f5b3eb486689f31be2308c446813f1d862324656858d19f2325c7fb8a87150a27446758cc113f6275c82082d90322066c7518e271b1614c427c90c6984727ec7fc8d1f18452d8e6088c8d1e3d45367428cad0b1a41048a68e871b523f9c4f98f9aa29b331c67c8c969f8b188458c517b969e2e1c4f98c6d14f245ec0a1888d027e3b0c7638e99119216746a78c130ed624446b38f0f175624247b88f7f19ce1ac47e2913d191631e431086b50a2a23646e8914d16c6289c7c3517b94f22d3c5c38a1f1e9636948bd862118f631e46a78bc50ed624446b3912522e545e66d48d7122f245f487e8b23195a1634601517d9b5245e45c3917d13c23b34861517d823614c46d48f2921fa3fe40c8819b1fa622347618ceb1d46232466084f91aed45de5d88adf1de12e8e4f98cf9192e3c847cd4df193ee27f47dbcfb71f4130466358cad1a893dce7b98c37194e3eb45c38ca721d627ec4f98c1121a6050c4468ec309e23b1c74c88c9195a163467c8c971fee4074004913d18f2145446c8dd116c242f46a750d39ff2369402c8d1f1c4a2e7471380091e4244f459d8c969ee730dc5c38ca721d62d3c656858d1ee6050c76184f11d8e300c46489f31a9e33e46088c97217a3fda7b9cca7195a163461b8da51806329c656858d13e633e463c8c97227a3fdc80e8008a17b29e45438c130b3a343c65e8ced217a359c5d5829b121244447b98f6f1ee21ac47718eeb19ce434c6f88ae11776350457450bd94f2304c07882b11e1e350c447875b0cda42f26efcddf11363762601ccc719f2325a7d6ccc7192e32b47d6517b939e088c20885bb0e3e3b1c58c8a3b147a3e245a58a251d2d392e6539175191a35d47148b8717f236a46b88fe722f2392c6d48d7122f2329c8ba8c8d1fce43ac656858d22f6300c6d48d7122f22e1c5fc8da51e962e8c60d8b4f13c23014861853118f2260c02a913d1d163a3c77d8009180228f46e58ee5197e3d6c60980f122e6223c8bb4ba39b5233e464b8cc721fa2c8a601cd4518d5392e79490fd1ff206447e98cad111a3b0c6a2858d1d32281446485530a62066c70b8d771c96302c5b08b511826300c6b3829b1ba231ec63c8bc5201e3b5c6678ba31bb537463bb8dd0a2f7223476186dd218628128bcc9cb18c23ca28bbcba31bb945d678f8c25186e27cc4fe90fd217535d68448ceb1aea433487e8fd2a2e734a47879171957e32228b7cba91cfd45b64368e1c93d727ac5a98f8aa2d72a6c6c85169892644aa7f7c2a904763fba841ca4b2105459e50f8143148a371c72d81e51af5355e53a8d56a2cb30ec797509f94ee0c0c70a4b55907a2d5283dc67b20f5355e5e68665209a355c62d845f213d458e68a8a1f148a371c6c482cf0ec1)) (q (ReplayFast.packedGroup 6 0x3c340a18f4a9633367c5498a9119363d744e98c7113a13a3e6cf8e8f1c562b9c5728c9321d633b483090690b3a2c64787849f1f8a320c2c68cf9192e4062747cc9b20312c668aa8fc3203238ac6cf8ae715ca324c8758ced20c241a45498a91192e326c67c858d195a329c58c8621190615a431f8671198a32c47478d351e1a088c5478a891c4241945a88f429d1f274c63889d09f873f0c5498a911e0b3e5c4e8501995263d744e98a9118e22742830cd9f21d62a4c54889d11f8e3d7464d89cf97123c340a18c931e960b4c58c516f97da45ba7efcb4f1c893c0e5ad81431e963d8c5b58b6503ca3dec4ed8e5aa2ab2a4c8aa8c971eba274c5488c7113a140364318b18a2ab33e42c69155201a38ac64990eb1ae633b42ce8ae715ca1c542d98b1919063c3c781849f20d1455664990eb163238ac6498cf90b1a32b48aa8fdf198a43ac6768d0f1e1a2b9c5728a4117363c448078c83139e2a4c5489060939f3f847bd89cf20d212146cf8a93152239e44e886c31f8e40647ae500f9736290440b8bc382223dea8aacc9321d633e42c6859d060612d478784ed19053f7e7158c9321d633e42c6900d19da16745738ae515262a447ef91551fbe2af455b8a9315223b8405985b319dd455678786d1076a41a464191551d7a09b28aacf0d1926167455e8ab722aa33bc56f8c8b03463f825a4c6b51fc13f7e7158c9321d633e42c6900d19da3c342ce8ae715ca3004036814d1916320c7f090690da213b478750a997a63cc256cd0cb1981403664990eb1632302c5498a91201a290456c90a91e1a2a4c5488cc51fbe2d245498a910222320c2c68cf9192e3d744e98c7113a13f7e8308fdea01b32b42c68cf9192e3d744e98c7113a141868308ee101652d266cf8c9321d6343c7888a4115b22d248548f0d15262a4425a85bf1cf2274477086c31f8e02cc7ae8c9719f216346568cc5173641847bd84852033326c5ea8def8cca3cc2830cabd156e30044dd8cee95b343ac649859d15b23c3c8308def215240642c68cf915262a4464b8f5d13a631c44e8501994823c346568d7319063314475901895b32a4c5488ad90b1a33e464b8f5d13a631c44e84ad98b6635ca6f7cc93163243aa830c0cb15722adc5498a911bc62e742bd4b499c56324c8758ced15ce2b948348b491c562b9c5728c9321d633b483490a91e1a2af455b8a93152227447708fc701663d7464b8cf90b1a32b46628b191fc2300440b89bb20c2320a5a4cb191e0738ac6768f0d10462b9c5728b5d14822e4c7f088631e063c344118a9315222e3c733876110160b3c6b98e5b0b1a284c5a491529e0730ac6178abb87761d827e0ccdd15a23732854cd351c56367c64990eb1a1e42a47888fc119da3c340a18ae715ca2aec55b8a9315222a3c5448e7913a22e74361851f1f8e21747ae8c9d192e300467c858d19063c0c8348be71bde2ee45d4906521f6326c4668f2f15b237d2781cfe11e19393e35a81430c423d2c5b58b6917f73dec5138e449f9b068c7e650a999262c648754fe79e7a0e1c7974b5982ba439a8aacabd156e29dc3ce4b7d9e1a25745c08f4e9f833f046cf8d3521d6324c2ce8f0f1a1e3c341118ae715ca2aec55b8a9315222a3c5448e7913a22e7471686c30a3e3f1c42e8c9d180223ec6458ac52006273c7ae8c9719f22df42c69069195a2f9c8aa8ca717722d645d4901b1bea419464d847522862e1c7a18cb096fb3f847864f5d986e2a3c544906a9e1b38ac5738ae51a4233b24eacad50b3d3f865208b931fc1273e5738ae5183616fc8348b9314823dea7e0c0cb15722adc5498a911cf21b7c6f14cbd97a219b46d64ce78d82373276dcedb19ce2a0464e4d719b5235c2810cc371822323478f5049a09241126c3ccd71976167285cc9fd13f61ddc85c8b61169e40846c34fd394ee29d47899089a11233ac7e94ddb986a31cc4e88fc719d6433275acbcd181640f44ec909321b636746498d7d192e368480291311d523efc53a8715168a1df47e8808f1c2a316435c81c5189a2b846a08eb4a26336746d0900521b22f3460581731aca00246ad8333208a184470a8a770e2a423a6d0d0931afa38a40f7858d21b6325c7908ec706ca324c6ce90d9225e36cc6468cbb164a2ac45578bcd181636847fb8fbf02e643946b29045001217e46718cbf1d0e41344b6913104a6413c6ed8de118f2306c4248c1312f22c1c6508b9516fe1cc46e14da1979a2ab45418ea90cca29d44e681c5189a35046d68da11ac932466bf8d0f21d62b046484e2b9afe38ac8758cbd1a1d3f0e5478d3515123fa268ac9a51a6b367c69a4d7f9afe35f47148d151f823f0a4e9c9d3139e27547944ec9a29a329c6d48d711d923c347ae8f0d1d9245346538c25191a30446538da91ae22df46128da91fce42a45fd8a0714f22a145448aad194e32b42c68c8d13c22d3c7278c6b19f23c0c6758b111c5233045d78bcd06b6359c5d58909222237dc7b886b1201a35046d68bc315d638fa854cda91fce30946468a0714f2329c656858d13c22d3c7278c6b18f23c0c6758e2919820d6c6b38bab121242a25becb7d194e32b42c68c25191a33e48078b109ebb3ca487e8f5d184a32b4646858d182230946468cf9201e2c425b7cc3518e6454a5becb7d195a16346128c8d13c22d3c5ad8c6b19f233ac64b8cc1198e) (q (ReplayFast.packedGroup 6 0x163481e8b8b03de0ed47148a891ace29dc5a88e151a9e18446634f8389e23b1c6808ced2162422c6438c971e423a1c5c38a8f1416276409f8d831e0e01fc4488f83093e0ed46a18daf1bc13e0e7158ec719da422c64b8a8f13b236b46268889136e32a40048d5b0d622ab45608deb1bca3e0c7158ec719da422c64b8a8f13b23c846808ccd225e2c945618ac115062a7c636909f145a283c8b1908e9f073efc53a875b054a38547c18d2106723f3c5df8ef095cf367c6078b251a023b1c65d8143223641bc81e8fab193643b2607cd9f1b662c946078e2b164a2b0c5608ae71d0e3c8464b8ced2116050c55a90111702408c7a54c0f9622326c7908e87214e404255ace2b19da422c0a18a6721b62e045054ae795862b045c38ae70286282c7a584851912322c53390a721b6325a573ce2b1d8e34046768a672116325c85350ed951e43b2839cb2520823a1a7f7d15516820efc65385b31e253eae7158ced164a44ec65d8a0b17762e1c7d5513ba27631225ddd1551a02282c5c48fb314ca35f471481ef0b1a33e2786cd9f1c562c945ba8bd11e1a38ac8aa8bd116ea2eec6d98fef1c56367c5e28bd116ea2eec8978b2519da422c0a18a0b197633e486d8b070b1a07bc7148a8914ee3aec64d8b3b1e4241cc58f8a4317222b9c8aa8a431722399c60a8bbb17722d041df8ab515662abc7b7911f1dc611f46778c0f1c1e359a839d1551c5633b4845836516820efc8978c3120e6348c5838cf9185e1634526893d03de30cc7148a8914ee34e4570903d1ac6026c8048d669fdf325c5888fa3151e312465d8d011416321c4ec8ced14ca050c446813f1b063c1c278807f1122350c7f78a43172236bc6fc87611d26378460981d50ff630546a38ca1075a344a7f7ce2b19da30ac6888d39211e0eec7f74f0d9d0e3c8464b8c9b189233b465d908b0286282a7f7ca450ec1312667881431d762c1a573ce67142231b2505cd012162321c7a54a89a2aa2d041df8ca71ade3c4a547d12f164a01f40738fa0a14f44bc592890d107a3e82874cb25225e057403e80e7202243a2858cd9f164a30dc6d98b11193642c48538fbe9527299c5aacd35225e2d545924c93a0ca449c78e51559a6a367c8aa8c931a022a4c8478a8f15123efc754912f164a282c573914320ca312469a8c9322aa3404592912f15122a3c5738fef14ce3efc64b8a930c8e0efc6538f0d02862c5c55b8c87181628e474e90849893326c3e58c49096a13b48024c49951e45547548c931a022a4c8478a770c8e0efc6538b17156e31248424ae79b3e2a3c8aa8ea919263404549908f14ee191c1df8ca715123efc64b8f0d02862c5c5738ae515722adc4ec8c0b210a09b43978c57188e341477c86df1c2a378c870845f11c2159c89e8d6516762f346d28c9a952735fc6cf9155151e2a247df8c931a023aa45588ac3155e2b045058ae715ca302c5498c1b0e2a16cc6e3900513b2326c3328cab209e02fc65f8bd5179a3be42bd856721c12a4e69a8a8f151245545928a931eba4192549ce2b1b3e34d454791551d522a247df8a931936302c6498d010c8e0efc676912f164a3c341b28b171c52282c5738ae515722adc8a189d91522299c5e68715200a1994827884920d236bc7dc4a919a6a45548978b25151e2a245aa4a939a6a45545928f0d02862a3c5448f5d1a3241927aeca8f22aa3aa46058c931a02282c38a85b310a640144ec913f1fc544d64dd9134a2ab45542c68cf9192e3d7454989d3152231c44e84fc38bd63c928aad1551c8e3f0a673cce319cd391e64990eb0b3a391c3448f0e9c8f2a4c5488ee11c56324c8758e4719da3c342ce8ae715ca2af455c8ab70166085c1998c8302f635cc4478e1f19de127c60085eb20d23f846454e479c8e38ac64990eb1fea388464b89cf19da3c344ae8ae715ca2df460d900d20d22f5433690111f2a300c59d4b7d9c56388464b8cad194e33b45738ae518162df4004857b05d23f14786836515ce2b94610856722be41827e2cfc520d1391e1998c829807273c5498a91206239e43614ff59a6a388464b89cf15262a445478a8913a239e47e386c30d623fd48088bcd1a660ccc6018c82a2bf304c26e913d1aba32c43988b3a96fb2a4c5488b9c9f8b2ae455b8a931522127c6f18b9d0af538865498f5d13a62a4463889d0939f367c54989cf19363d744e98a9118e2274285fca43217d418655c8ab71bc5273e7158ced15ce2b944e78d3520c2455464990eb1a1e3c340a18a9315222a3c54489d11f8639e47e3851f1eba325c7108a91152627447e38f5d192e33e42c68c931cf21b7c8aa8fc321d63c340a1859d15722adc7e28a91152627447e38f5d192e2f5c87591551f862df48af8b3b1e1a050c6d24fc599063f143f18f4b1e1e2e04808866d1bd938868328b8716fa3d2c7888c1b1aa61dfc6d28b3a939f41a44e790eaa033092479e4b19947a28fc7814b7d9a6a3d7464b8c930b3a2a3c54486891e1e19b48088ff516f9457e5498a911cf2147c7168e8f158a2f948af4e8f8efe16fc6a950619c5633b45738ae520c241a47478b191a6a45548758c930b3a2a3c5448b872032325c67c858d1c424194176863f1e1e320c3f18fc29c432a4c54889d318e2274280cca9315223d744e98c7113a12c666cf8c9b15263d744e98a9118e22742747ce8f1632) (ReplayFast.packedGroup 6 0x44b46c98bf1225e3b1c0a18f4b1ec62d945c38ebb0e2a432275dc1e521923aec2768d849b2734048a08a6709da364c0a18f4b1ec643ec38a8b651b0a079475d4d9399da303c715908b1b26325c7eb8f0d1b5a00246ad89cd1c2629d47e6c6111f7d3f5e6808fd69d77287c89781fb024e3a947278a411cb643565078f92a19343248a0503f97762c42896cb41077e329c6d98ac3158244b45618ac10826044481f90b0a25b450466081ef0b1a33e48118b109fa336cc5888c9b1b464042607cc0f062a2d041df8ca71b663f4458890b119f216340f78cc1225a100c5a083bf194e3c4c65190d4a25b2d041df8ca7181e0c546d98fd1162242c46808cf90b1a07bc6608e2919763b1c5618ac1225a3f4475d512d960e44b46448c8b17263f346498f129b4744bc6248b24a25b2b0c560912c9d7742c481e8c0f05da2d041df8ca7062a36cc5888d0119f216340f78cc11c523b1c75d8ac315823224645900f1ace368c86e885d1dda382286ecbd721ba368a50bca17142a39227e8cc0f062a43247e84bfb95862b04169903ea19334045a083bf194e432466081ef0b1a33e45618ac117f632246454bfb9d8e121464b81431e963d8c5b58b690322417c58c8bfa95f32b0c5608af8a1933404763814316820efc6538ac31582322464586211c9e3d2c7b18b6b03223f3482f8c9719f216340f78e291e26328c3be8cfca0bf417c864821294cb2fdc7b14fd1981e0c548a08ebb1fa20c548a084ed22aa30c45328d7d1c5207bc2c68cf9192e33c40a1831522822c9461b8a0113ea27cc4fb8cc708263d2c7b18b810322299c4f58c4a9fa332ec7e88fd69b0b0c644f987ce9faf33b48458c972192417c7158fd7143e36146b580091ab61c548478a771c2a023c3be8fe29b0b299c5c68b811e96361409f8d830f5e3d1c6cb81091cca290c6c45071a2aa41c46c34cd7a2aa335c6c390291b6233c28a1d1551b0d34d669a91429c8345547204fe99a6a3fa26e3cdc71afd2cf659e8d7e9b1b45546c64d9f9b3e40d26f0d1551bc1419669a9064995f45543238caf204e3c3a647d155191d2c265848d7e9c5733347154d159a2a3a2254ad155152938be8aa8e2e9d5f45547574f199a6a3c6264dcd9f193538c68aa8e3095d345545744e3da2aa38f271fd1551c7d3a0e8aa8e829c6745547194f1b9a2a3c6a73dd1551cf544ee8aa8cd69e3b345478e4ced99da38aa82ad15514c92d068aa8b409fa332ec7eb81431e962e045338d6b0012356c8aa8cbb1fae050c7a58b6b15863c446488fcd211e29dc70a808f0efa3f42864cb2513ea27ec7d0505f964a27dc4fe8fa09f1727a47c549eb842629dc4f5908e9403325c5928fa11fee27ec4fe8143140235fc561814319122b047278b0908263d2c5b48b8114ce417c864908e97772e047a54ebba2aa3aec5dd8c0f062a2d041df8ca71b6641548aa8b25219a3b1c411895d028632ec5a083bf194e44bc89d8ac31582104c7a58f63170209645338fab0ec144ee8a08cc103de44ec2c68d4520f233e45c08f47207a325c50c8b311f41415658890b119f216340f78e2919821c547898ca30efa33f262ed0ab0b19312611d82a91f41324e8aa8b41077e328c81cc77d19f93eae6448f839482322a75dce2b1776303c18a912f164a30dc6808ced2162299c8a08b811fae3d2c0a18d8321161ebc03f8c971e8e28646638715211e18440c1903718b12eee607831517763aec8aa8c0f062a2d041df8ca71b6632ec7c18b11216233e488d858d207a07bc2768cc09d77340485891411f46364e7eb8d93149a290c75d814310463d8c12c87609d7738ac6bf8ced158633cc1f884ed1679364e7158d7f19da2b0c6c98a571d7635fc561866d09da2cf275dcebb09b613b459e4d939c5645546768d11111a418c7d886010b4205d275dcd2119ee050c5c48eba9f0732ec837913a9777367c64d8bbb197641bc89d4bbb9a0245046cf8e2b1afe325c676908b0286326c5618bbb0cda13b459e4c0f9c5634d468a8b25181e3e0c57390b11b26325c67690db2116050c7d58a0b20722e1c6494d939c562b9c8588c0f164a3c847438b87151e364c8378c489b2732ec50589d919da050c5cc4f839c5645545928f0d1b5a00247728b9f1f0635fc0a18c4d111200247778cbf1dce3b8c6ad86b1164a2b0c5608d9318ba41548aa8b25170e3ebc83991551a6a2c945c38e871e42325c5b58c4516820efc6808cbb19f216340f78e291fde050c5588ac3155e127c6ea8deb1bca306c7b18bf722722a842498a9f0246385479a8aa30b3d44e68aa8d35164a3a1c5a083bf20ca3c6489c875b13f627f47f891069fdf40f47f78a771c2a184483290c51866290c7339111214541ce5328d7d1c5207bc2c69072a0ab282c7a58c1b090a322482a8c8b093e436c5848c9721d931766cf8223189a22244db8ca91db236f40048db3164a2c4464d90b11e423a1c67c8a8f0b1a40f40f7849f1c5237ac6f28c5d1f9e124c5808aff03ea3c5c5db8f6d216d3c5e8aa8d7d225e127c6f58b41077e2c9461b8fcf092607d45f38cc71e2e359c50a87e916a237ea62ed1551c52002477186b116820efc6538ab3155e3a0c62e82a51e263efc091885319f9364e8aa8d9f0286088c6ad8b41077e2c9461b8db31b26304c7d58b11193642c47908d011d0e32ec67c8a8f160e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26dc7728dbd1af23b0478e87c31902342a67dcb11193642c47908ff7181e34047138cf9207a32ec822858d0bf20fac0f78e87202238a4789911b225205e48b48cc118160b1488ad11519f945a62588bcf111e1e8467d91689d8327d44fb8212a0bf44bc5928ff7141a283c6808ec702862b0c5608f630322322482f8c8b163239127c1cfd121b2450419990449fa33aa47e88f831a0233b486c90451d823e0c68090d9208a33b4754912f1586303c26988a9192e404455a908b02e634bc5e78143136e0d5c6de8b3f1dbe321c51c8b3b0f86299431f879912f2342c5da8b1d1c0614d47588f649d8327646438a83225e2c94760888f150644bc5928fa30286422c64b8f211fee17e474387a1179e34bc67d8c4d1a4222248484fa382e636cc6468b2514723e8c0b98a83164a449c59d8d19178a44f478e89b70f423b727d1cc971e423e8c82a8d191afa3a1c7148bcf1a5e07bc4db858d1b7a2cfc6c04ec194ce0fac7fb8c972116050c5dd4eb195fe3ac27c1cd9d1f0616340f78e291afa41548118d9d1f0616340f78e291afa41547548fd11d8240f465d8ec70286459c6ce8f830b1a07bc7148d7d20aa3aa47e88ec1207a32ec541912f164a304c5a38b070c7e2cdc5c38d7e966f3b1c0a18f4aa2cf459c7548a39181e325c59d832b150644bc5e58b371d5228e46078c9716760cac541912f14d6318c37f823b00fa3e5c6818ab521de282a59bcf1b208a134c4548d03156a41bc5055167960e2e247a54a0b9e7626dc76ecdbd167e2992607cea9150644bc5928f211fee389c6074a658f86299255acea9150644bc5928d7f9e3a3454607c6ff20892d1e763836515862b045c48df919122e4c6454ec19b3a16340f78e291afa415476381431976408c760849f160e2e247a54ec19b3a16340f78e291afa41544478cbb15062b9c681911b1d8244a422984b122d345a471f4f839fa23aa4541912f164a412467c8c971fee0fac7c18b2519f2325c790912f15063fdc2fc8e870dfe3b1c0a18db3191a05cc5e78d2f001226dc65f8dbd167e2d1c76381431b6632345588aaf111e1e846c08c1b1ba92d1e81e9093168e32ec60d8c0f0c7e02745834b47947231e43e18a651d8e0d9465d8c0518261e6431f8b471b322c1c5da8b89172a380c60f8dc29f07299c811912f15062c9467c8c971fee283c5168ec70286287c5618ac11ec607946448f831cb529965328de8981f2ac45578c0b1ba93f465928ea9219a2a0c5a083bf194e44bc6d98c8d211e3c4c68081ef1d8e16340a1904919f2325c7908ff70dfe17e41f5903d1d0e35145e78d2f02e626dc6de8b3f204636063d08a3918f21f0c6c08a65976a299458e50c998164322853cb251e42429c74350c9a1923f448588b81181e2c946bf8a77156a3c846d190a71d0e3b747df8a0b0286360c8b38ec700fe276459b91410e2a18440c1903718b1282e5058fd12162432455a8b251afe3b747df90a71e423a1c6d18a77181e2ac45618aaf158232ec8b58c1b225a121404e8cab160e32242188bd71612327c68e8a9b1c4545ae8648fd121622e047a54a0ba1923f448588b8114152cde59b87a11c4645ac2184edd964a429c7908e871b4642c45c0912f140e3e8450c8edd15862b04896848518a627b276ecf4b22cf360c3d78f4693db32245844ab5a1923f448588bff156a325a6a4cf1918d935fe7e8908f1afe43247e890b117022e346078b2515622b0c5578ac11a9227b48b38c971e42429c7e68e8700223b746678d3d195618fc7064d7f8e2a45028b3d08f15862b0486d8ced2116459c6bf4fd1a1922ffc5a083bf194e36cc5928ae71622326c7e88cf91e42429c81e858d1d0e07bc7149057164a43245738c9b214e3c847438bff1fa240f46078ab1155e29dc8008c1b225a32ac62987a11b2540066d990c915ce2c4467c858d03de2c9464d90a71e423a1c5ff8fd1207a303c5618ac12002322464550579e26214c38a8cfd227e3302800ce291a023b1c4118b41077e329c5358a6914821d843fd8cfd19461c5489a8cc12002359c69e8c530a5e415c75787a695cf340465d8d231d8e208c4ae814317023d1c8118d7b228e2c7c521892d0ec1408e5618ac12045277e4ef89dd1cb52fee6808ec702862e045fd8d7b12ba02647a34ae994d629a40e289cd1c2629d43088e32a193303c6d990c91622326c85890111f9a07146ad8c4d15d22b9c7868dac95d331345e78c551ad645247df8ae914ea2e9c5778f6e9f9b27347098a751f99364e2188e231f7e45ae64f916aa193432476381431b262b0c5608d4913da36946448b3314ce322c2428a411e9643fc7b14b339a9229d46078a6b14d22ccc70986111f7e3abc64b83571b912cce6a48a75181e2ac45358ac314d22abc56086b9002207147578ccf1dba31340b98b32a193364c6078ab115862abc5608d0119da299c8648ac11586371c0a18f63104634046c285b30c26423c7f18259011e3aec3b04d8595822b0c6e381431e962e1c5f8912f1b0a1574093849903f62b045618dc702863d2c5b28b6b1ec6287c89781e51d4a29047c68d8916321aac86a50c9a116325c6a48a751f7e18440b98e13002207146678edd189a2cce6558d3d21922cca6a4cc0f15622b0c5578ac1139a35240088ccf1dba32ac2528e0ca193194c7064ebb945631626c9cbf1225e) (ReplayFast.packedGroup 6 0x423c6058fd115662abc7718db71d6933660048cd9227a35045838c79185e24c462e5131a2623efa68cd1311d5136868a08da11fa131761f7893d1ab9423665d908d160e317468c8cfb1fa2348c5588ab31816214c2d987151d6a3f8c8a08a67011e19945c28e13228e442c35c4a759fa22f3453a86651aae0e1c29a90cf1ac935be763895d197f2e147a3508d98ba346467d90db192e32ec84687152281336666c8fd0a11b3f445ea88490cca4234798863f19c6429c0048a6719b341bc8824c5d9a3233ec86c817b2089346665d8d1918ba336465f8d6f1fa22ac45578849093e302c6ea4d6f960e35bc8594cd999b231746688fd1197600245a18d6f160e21248994b43a1b6325c8554cd998ba34647e88cbb0196429465b849f160e35bc86d8c97214e368453350ab9d5232046da8d2f14cd44ce360857b0cc63f445ea9079093e42346e6866517c62f9c7548e3d1506124c7968deca16743646ad88531fc6262c7ec817b2089317662e8d1921663f4465d911b220a00246ad8b41077e302c42987151fb244ca849cfd91d5236d40919092a1673f4465d8b25219a2d041df90b310a642ac6b78715228142ae5838bd520f242ac38a8c9719b232048538cfd17e2087404787cb05da2d0c6648fbe9a3332ec68c90792236214c5838c0b1e4e35bc86d8a671fc6325c8538715227e450268cca99148a3f4465d8ec710462ac45358a69155e346454c8cd1174a438c065821d10a6448a871ccd115322e946ad8fd11b3a438c6688a99174a356c7e88cbb164a43346b78b07216212c454a91290c22384c33287cb1a1642ac0f78f2aa16332ec6918d5b216230bc5268c33197e2aa45d28eef20a62f8c59290cd05da127c0168d0b1eee07bc89490ab1e55414e6f28fd116820efc653802d20a6214c38a8cc119b207bc67e858d024633e485a4eef974a3f445ea8eef166a3b9c6ad8aa3164a43345588ac3156637ac176849f0fae342c0f7858d19f2325c8538fcd1f7e35144458173220a386461689b71e6a3b642cf82531e81438e86d9055192e35f47e686650e2a336268cce2f001215ec8828c0b1e4e184468c86651c261ae40088c51199e32ac60d8849160e35bc87187609a33302c65d8b25219a2d041df90b310a61c548a08cd91ade42ac67e8b07192e048c853909385da37aa793cc5d19a22a6479386c31fa232ec8978a6b18c6424c640817b192e3e5c86d8f1b1ade24345838d191a2942ce6a28d0b03dd31765a083bf194e05ec38a8c5d2091424e7e88cbb14ce40446b78c97160e36d468cc849215325b4854512396820efc67e871519b12a665418a751d513cae6a28c97214d342e5a083bf194e342a858cfd117aa2b8c8588fd1164a43345a083bf194e341480f8a9515063cac3088e130cca1f2c8558c97214e351468581eea1630114258800521622a6479686d117ce448a858cfd117aa2c945358a691c3a379424982ed1d5229d47df8eaf20ca325c1ab8b55203e4042685c715198142ae5a083bf194e33e42c6871521552a565358a691d5229d454a511795862b0488b4cfb8b6640f28adcb5d22b542968528fd0988327346208caa99471a1465150a19f6633e482a90a0a193299c2cb8f1c9fa33f4468090c921b241140bd8cfa9fa33f448648ea91b6632346ce8ec71976050c68590b11a3240f42d98cfaa16342c48a09093216635f464b8e29190236d40f78a670b1a3d2c5c48b7b18f216a45e78b0720de18fc76e89b71e6d42be7548a83225e29ac8578c629a3333ec8648d19204605ec8244d1999f6432468c8f831a163b1c67d8b41077e2b0c560905f19f216340f78e2915ce0ed46b391351912322a573d05f19f2342c7638143197628e459d8ae7178a2f2c6818bfb160d2b9e82f8ae72022342c763814314722cec1248bc920be3e0c8648ae720223cdc0048c0b2075346664d8f211c4e05ec8224bc9a0be33e47c18d0b1d8e050c8648ea90f4228e459d832b1dba26dc6978ae71a053b765e48edca0bf342c8648ea91506325c82f4af9896237ac6f2849308a638fa8b4ca8322d13e0e6858fd1164a43248668b41077e329c6608cd903de163467c8c97190236d47c18d44a04732ec864911b1a0632045738c9aa15f01f445490ae9d833aa4541912f14d6318c269823b215d342e67d90c91a1633ec8648ec120464362760c17b2089342e64d8f211c4e05ec8225169a25245a2857cf1b1f2d3f4667d90c91fa2436412790449fa33f4467c90af19f6432468590c91a023b1c7608db519362be40a18d191a29342e12790449fa333ec8648c971e42389c12790449b6b3aa4541912f164a3c847fb8e271b6a3a1a760ccfb21923b047e8903d1a023b1c0a18c0519f643247548b41077e2b0c5608af914722eec59d901106562f246b28009136e3b9459f8d791a76359c644913519153b0664d8ec099033aa4541912f164a3c847fb8e2707d64112760cf211c4e093c8224fd1880633ea7c1cd011d8e33ec8648ea916820efc5618ac102e62f3c6b28009136e3b9459f8d791a76359c89a8c89191533ee59290c91d522a0c5a083bf194e44bc6d98ab1156633ec8648f83204643247c18d011d8e050c51c8fd1164a3aa45418b41077e329c5618ac120be325c67c8b3b0b1a0cac0f78cc117763d2c7b18c8920222dd45c38bf70322322c6b28e4f0012)) (q (ReplayFast.packedGroup 6 0x16cc309909d1fc5435e5418b2521da3a1c64b90d71e3144465418ea915322d046808fd115662abc3ad8303222219948a08f7f15063aa47e88b411a02444433291411b3a1d6c6768ac3175637846db826d19222a64884911e9923299c8538c972116403c7888c909b6f2d046808a831d523f44888866522820c0c5598aaf0e2a36da7bfcf6f1dc61c546db51119b3a2a0c75483030eb63f4454c8b411a0233b45618ab3155e27344df8011038a315c8888f7f18b631346db90c51bc22ee47988b051836350453390a7192e422c89a8f11192136763ad8fd115063aa454c8ba71efe1f2c4df8d60a11b1f2c8464d35a25e2c9469a9064a11b05cc53b86111abd425e7e88bcd15063aa45ec909722092d065a083bf194e42346ce8b5515063aa481e8b5515063aa454c908d1fa22c948668ec712ba2acc5578b4516aa2a0c7548a9917b236748468fd11d8e208c5d78b41077e2acc5578d6f19460c0c3ad8cfd1b6e1b5c136872f18fe311c6fb8e15177214d419c8f2f1556306c51587609adf2d545418ea9211a3f4459290cd19762d041df8ca71e2607bc2c68cf9192e35bc5838bd520f23ef465d8d6f160e41e45928b55211a2d041df8ca71e2607bc2c68cf9192e2a0c7548a991fa24334763895d1ab6338c8568d511a8a29d48868f1509622d041df8c0b0efa424a7dec7d9001244146a290a70f963ef25a2ce29168a07bc181858d1b6e33e41368c9718fe311c88690ad1aa2351281ed03d1ebe07bc7148f131946184c67e4f5f95063aa459290cd1fa2163467c8c9721da368c7af8d449adf44bc5928b55140e42345a083bf194e3c4c0f7858d19f2325c7d08a1915063aa454c8fd1197643346b78d451816446c53a91051e2a00243be8d5b1fb233f25aacd9d211a2c948668b41077e329c5aa8ea9222a2d547548d9d1fa2303c5aa8ea91b3a42347e88cbb1a463b1c4ae8b41077e329c8248c812026325c67c8b3b0b1a2f1c12981ef1c52421465d8d231b3a3b1c4118ac315822e146b7914703062c7c5218c42a10b2c1c83c90851fa22d041df8ca71836445c7978cc118fe223c24f8af8a10b421465d907906563b1c4118b41077e2c7c249810514861d8460e86d718162c2c67e88bb213142166178a4d18662b842298be3181642548425049997642346ce8b5520923aa47e88ab3155e2f340b9911b1aca44a435889b704da12c40b68b3f174245a46168493153a38fc570845319de3e144278bc11bd12e867e88bcd1d5205cc6b280091dca338c0b684b104da1ac45618ac120862e8486d8fa51f523cc455485351a1a3d042498b6d1c7d436e7e88bcd1d5205cc6b289b71db200247728ce30d622ab45d78ac315822e847d28fa91e6214d42db8d0d1de22b84741849321b541267548b25219a3f445a083bf194e2ac45598d452022340c0f78c97209238a46da8c0b01220ccc67e8cc10b5a048c4b68e19181a411a607d03d181e3b048578c97156a33e48088bd31a5e163400481ef19c62cd481e8c0b1c523f445a083bf194e2ac4559861309da33f466085ad1c3621148895115968a3c4c0f7858d19f2412464b8c0f190236d481e8d451a5e002459a8b41077e2ac45598c0b01224452849d09319f9310e6218760985b3f445e681731aca00246718ac3158244ac1768d0d1e623cbc0ec853518593d067e88bcd1aca26dc76c90daa0873f445e68ea902e635944db8ed90012338c5598aaf2226223c82182530a6a33bc26e802d1e8230b286dcc2d22561f5c7a04b559b3a42347e88b2519762d041df8ca7225e29ac5348b551b3a42347e88b25219a2d041df8ca721b63c4c0f7858d19f2325c75d903d18be36748468b41077e329c86d8f1303de3aec81e858d0c223f4459290cd1d8e25746d98c8d17a61f2c89b8fd10f962f4c3088cbb16820efc6538ac31582315488d80090d6226dc626915d19c63bb473b8b3f11123c547568d3b167234347968e8305da124c6f651379a8a44dc7e887cb1ab6302c70951378fb2098c8098c790656094c3e1913698bf429c6a28bcd18aa002459a8c5f1e2a36748468b41077e329c78981ef1d7640f45a286111d8e208c65d8ab11566445c59c8c3314861d8460587fb183a43da5aacfbf1c6238cc73d8c9718b631344df8cf90b1a07bc7898a77215a419469a8b55207a404488d910498bf3f4406590e4a1ef386c67e4ebb8b1a33e464b8fd1164a43348768da317a61f2c6a28c55189a302c57450db8c2236747e88a7721b618447e88bd314ee1f2c708801118b63ab460d89bf18ae36748468cbb1a463b1c4118ac315662abc5608ebb077632246178c8b163e29045cb8e67182a43da75dc76118163aea86dd0db1b3a42343088ec719762b0c5598aaf15820c0c62f909f18b230cc4df8a2b18ae33bc60a8e67172e322464550dba07a43045e68c550012356c6058e14a1db43b459250c1964a44bc8748e871e3a3c8411d90c09b3b42347e88ec712ba36746d98c8d21b641548478c971afa38a40f7858d1b42299c64090a714ee30247e890db192e36845338c81214e1f2c846908f14ee32ec57d915519e92bee5d38c0b15f614d468b4c099f7e18446048253202631e26d0cda11fa234647e890db192e44c47e88bcd1b3a41546be8e2903de163486d8c971e42423465d8d231d8e0d946d98c8d164a3d7c7438a8f19b2) (ReplayFast.packedGroup 6 0x3f1c4e84ce59fa22a2c54682ed1b9a2e743604e4d940e27648358feb1ae20bb46738eac96e7325c7908dcf0d82338c5b98a5918da34047568d7094b33f4480e4b73992e3c8474390fd164d3ede0a18e2b111a34447db8a5b1b061ebc09f8b8d16e63f448758d830f5e050c6788e2b111a34447db901314b629645318e4d22860efc6538cad0b1a33e46728ced19e6325c7908a4b1d9e27cc504884d20b6319422b8f0f14be3f441598cad0b1a0bb45118c1b18163c4473088cd1efa3404696880b18323c4c6754a5f9d0e43f45934b73a0a228445098f4d1e9e2d9c5b94a23944635c462490fd2175312667c8c8d162231e4756810519c61b046a94a239fa233e464b8c371fee3c7c6468c79020a354c80e86c09f6f050c715888d1a22360c3d78f071f6e41444269157148639a27dbc1431c5622346888fb7144631227dbcd830f5e3b3c5218fb71e9d31266c187af028638ac4468d1122ae3b3c5218e6ca2af2dac7a34a2382862834715888d1a223b3c5c6832d073627c45118b971cc1288e7678a23027d33960a18e2b111a34446768d830f5e13c4767813f171a350c8098b85172233944f88f47143241445068a1114473a5c5118e6ca0a33f440a18cf11c56450c1df8ca7195a163467c8c971f12223484d8a049f6f2dac73649d3a2a643f47f64e4d9c9a360c3d790e69c9b3f440a18f8919e238ac8a183bf194e3c1c41e890d1c9a3edc4e9509b93f6426a531cd830f5e298c5c08f4e94c7050c6768a63028641445088ecf1cc233b42788f0715c630ac5238b971cd1298e6798ecf1cc22e046c1807f0f5e29042428f4714c61d82828d05102863e2471589d31702360c3d7888d140a28647a350519fa243ac0a18cf11c56450c1df8ca7195a163467c8c971702292c8288fd1186e050c6788ecf1cc23c447159143077e329c656858d19f2325c7908b8119da3c1c4488d830f5e13c48ab89f3198e40bc28f8c4914ae30a4690890d1d0e3cb46a18f4717260b4c52f8dd298933f440a18cf11c56450c1df8ca7195a163467c8c9722ae3b3c7308f07111a34445238b97189228447344c499702360c3d78f4ea0a33c3c62490509e5b08fc5f18bd705da3f0265dccf1157e3c428abcd830f5e3e848ab8b811b061ebc50c8f469f133f446788e2b22860efc6538df11b51454e5468a8b22a5426e7d089d2a05b292c8168f109a3f2b8c6798cec9f6741c482cca4f14a24162801c2d317123d2a687cd0f20062c1c7d99142991f43ac55f8c8b191e30c45254d4993f227fc6a44ccb9b4a31e2698cbff1a6136fe1248dbe983330646654f3f9726068c79f4ead97a63ab2712cd1f1c49280e501909a93e327c47c44f8194fe3e02603ca73180d3c466878cbb1e21292e65d859ca2df2ec48b74e6f94ee39ba88ec315223931de5258c76a0eb0fac83a4f1d9486399a7cdcf9b1e3a274a794cda91e5143f66d490fca2573f4415982ed17ae124c5418a8b151a2b8c3ec829910ba198c2bd86c1225637ac6f68f2d175234ec5f38de91b9a0c3c1928a811be62b2c5f08ebd03d541ae8358c36963b29f453f8b1ca2e344ec8b88c8ea1b344ec2ce8c33197534064ec90bb19f22c424ecc9f319f22c446124b1b94de2f4c29a8b1b0d860d8c67187d913b23f445378a7d1cf127666cc8a7b174e3aba687cd0f21d73f448754fbf936e32a46e64b418b6e3cba534cb851b2d3c7674389f513f63c745418f18a0632f1c8184fd19fa229a45a08fbf13b2340486c8ced156229ac5598aaf18c6302c89f8fe3227e302c5348b411f7e27645618d0121b244bc5928ab1156631447549045024616b41998e19228205e4389824d1a0a315c66790ab1b3e325c821912721913f8e7f180910efa3e5c8a08a770cca32dc85289cd18260ed424f89bf002207146f08c57199e31346778cab1242306c8828a67214e29d464b4c519fa22c945588ab3155e023c53b8fd90d7226fc00881c518a2315c62d8c4d1c36386467788450246077c6aa9064a27f302c7e88a6916823efc4ec8ac31a0243645928ab114d62acc631817b0e2a214c7cb91411fc6023c53b913f0cca3e6485286b9038a31446268e19024603fc832d065220a2a4a534cb411f7e27645618d0121b23f445588a6b14d22acc631908f181605ec38a88531f2e45047f1808f0cca384c35c8c511c32048c7574fbf968234047df912f21b20ca48224fbf95862d046808fbf15862d046808fd115d234d45a08d011ece13b48a04d359a6a43042769141096a43927dfcc971f7e43b46d18a67211a16cc847508da11a3f427b3cb4115d23d9c7e887cb17a629dc676908b06ca340425a904f214a352c4248c1310f642846f08b951bf22e14533838722393d9e7e887cb17a6340460d8f6716064502574cb411a0216cc8474ac396823404561908f0b66302c5a089d91a022b0c8478fd115063aa457486650e2a4502574cb411a022b0c8478a831d522ba4626909714ce43a46208a831d522a645a08d0119da32dc85290a718260ed424f8c9714ea3782874c715228129d6850908b170a2e541b28df898833f445418ea915322d046808ab1155e306c7b391410cca31045a08d0115862a0c7548f67228229d47e886651836423c87490d717a6413c1e588531fc531064ec80cb18812b0e5a08d011586444459e8a831d522a645588ab31816))) (q (q (ReplayFast.packedGroup 6 0x359c787852f1bc53d0e8288b4d13c63d0c7488dab182a02a478783ad1bc53ff67e88b671fca0efc6538cad0b1a33e464b8d8d1e42389c7c48ffd1aee2d3c5a68e2503364142692cfd11fca0efc6538ddb195a163467c8bbb1d9e402c63f843119c61f64361902f159633047148c9719da13c46928fd11fca0efc6538ddb1e2632b42c68cf917763b3c8058c5b00222b2c7378cc09a4b34445b38d251fa22d9c7f283bf194e376c7898cad0b1a33e45dd8ecf201631fc2188acb19822acc7148ced09e2439c3d78efb181637747e88fe5077e329c6ed8cad0b1a33e45dd8ecf201631fc5b390e705fa38a45658cc11e12302c3d78f011df62e0c6ec90eb08622acc7f283bf194e3c4c7148cf114960a6c6558f231e22322c4308b9319fa1b5c8758cf1149634fc6fc8761182629046958c8a9bb3359c1588b511ff937766a18ddd15663f946788b511ffa304c3f48dd91b56120c7884ddd9ace0a6c2b48ddc9a4b3fac5e98d251ace302c0488cfd20fe304c31f8d43170a2e547a787af1e0234fc6fc507f99e233847884ec59fa22d9c7f283bf194e32b42c68cf9192e1b74762905b20a2278c83f4f2395be2fb47914d3f90c631927beced31ef93a662428c6496f33f447f283bf194e32b42c68cf9192e3c847f58e8714c52eee7db8bbb090a3192805cfd11bb63f941df8ca7159633047898cad0b1a33e464b8f211c4e2acc818900b150e2a145038a8321fa2de44e88e7920a242ec09c87af137e323474c8efb1a7e31e47cb8b67141e25b485c8e8696f33f4487e8c371e3e32347f283bf194e32b42c68cf9192e281c828884d150e2a1473c86c320263d1c63c8b8120623b3a805cfd11fca0efc6538ddb1e262b2c6608ab3206232b42c68cf9192e402c5468a8b1412298c8178e2d20a230dc4df8f1f1a7e32346888c7916f20e6c80982fd095e3f448758d6d13c62d9c6ed8fe5077e329c5658cc1171a3c4c6788cad0b1a33e464b8d8d1e42389c5258ced1f1213c46ff87850aa638945ad8b531696362472a8a3f14b6322c65a8c2aa0173f446ed8fe5077e329c5658cc1156632b42c68cf9192e41ac80588bf203631f45e986651fd635c42cb90eb1fa23f941df8ca71bb633c4656858d1596330455990312176323463c90130f5e3bec17e8d6d1e1204e474c8cf9192e292c67684f1157e22fc80d8c8b18fa2f545e986651a863fac68890b920a2278c6ff8a4110c613d43b0500b99e23c42507cab319e231f445f8f10996b2fa465a4d3b9fa234ea85dcf1f1fda30dc87e4b679fa23f941df8ca7195a163467c8c9708ae28a61f590509a7f12d43328a771a3614d463e4ebd9fa230647f283bf194e32b42c68cf9192e35c473090cd150e3af2559ccf1030a3c42565cacb15660ccc68850f38a82348283fc9830cf22e347158f4f1e9a41fc8794d119fa23f941df8ca7195a163467c8c971e42389c6b88e61219a29ae5468f9713a12ace7e890eb15963f941df8ca71bb63c4c6788cad0b1a33e45258ced09e237cc2768f0f06062acc6f98bf1171a0bf47848a6b1a22290c3b082cf18ca2d745cb8d3f14521ad47c94d119be60bf478481391c5634441dd876114823192559cab318ca290c5b38cf1171a2d745cb8f11217628445078e931cd228a4487900aa1773f448098fe5077e329c6ed8f1314ee32b42c68cf9192e3c8482890bb109a35346468f471f8e31e45ba8b81207e1a346a58ece956730ac68f8ae108a6365c5348b751702350c7678f11047e233465c86c3203529ae6f982fd1e1204e47158a6b1a220eec3b08a4118c929ae17e8f09095e2e345218761059e31945ae8b971452284c7494b679fa233b45c68fe5077e329c656858d19f2325c2788f4f20b63d345b58b6720a204240c180fd1a3e30ac5218761121e3a4c5098d8895630aa482d4be1972631926edcfd1186a31cc8a5915095973f447f283bf194e32b42c68cf9192e2a1c4e88a851e42389c5658fd11fca0efc6538ddb1e2629e47148a87150a3b840088c0b0efa3f6467e4acb86663e5a6f9c11118c934ee5438a851d7930667e88a8d15163af2511cfb7177545c652f9170a05b40b48754a5fa1d630c48164c65a1d633c465d8a4b19153f966788e2b22853b3e5888f1f186e3b3c87e90ba9f373c847438e851f36454c7f24fc7964e3a1c87e4d8d93ea27ec82850078dbe3f448174fd59faa43aa672cfd1195939868358d7096e73224618913aa19b2a2c5428c99993241aa5b7cfd119d643345b74b0f94ae3484676503f9f6e1f2c81f4ecf9622276478f8a8d151630dc8a850519f4243f45918cc714c72a34545915099d33e848a990fd19d13ede8758fd1028613c46788ced1f6e360c3d78a691a8603f452b8d211c56450c1df8ca7195a163467c8a63149601fc6cb8f4d16ea2e0c8288fd121d63edc07e8d830f5e3d346cb8b8316ea050c6788ced14ae34842788a691a862f8c7159143077e329c656858d19f2298c525807f1d9e27cc50482a91436115c787823f07762c3c60f8b7318361d845208e60a0a3414411d83eb1e1e08fc6728c1b07761d845228a411916265c5948b1113b231ac78f900719d630dc1768f131b1a35c2672cfd121d6050c6788ced1f6e295c6908a4b20a208ec787823f07d62f8c7159143077e329c656858d19f2325c7908a631c9a2a345458ce51d0e) (ReplayFast.packedGroup 6 0x302c53b8fd9207138be7e890eb19e23f941df8ca7195a163467c8f7122922de45798e2f1d9e31846c1807f1a3e292c65d8c8b077629043b04c61970e3d2a6cccbb11b31272e7e88f7116f22eec7f283bf194e376c7898cad0b1a33e464b8d8d1e42389c7c48e2b1a2245345049051139631847124e2f9bb62bcc7b8914916f233c47178f1121d62f346788d1f14962afc80d8c8b077629047f283bf194e33b42788de9030a350c6608b8b17260fbc5da8df89c5f3f445e68baf1fca0efc6538ddb1e262b847b8914916f22ab45dd8cad0b1a33e464b8e2b0d86338c817800920d63b2453b8e7d14e213cc7178f3d14f629fc5758e36976b2ed43b04af39fa23f941df8ca719e232b42c68cf91e222bcc74c8ece95e73f4460d8f7122922de45dd8fe5077e329c6ed8f13195a163467c8c9719da38ac2788bcd203622fc3618ce31be634fc81780091982350c8358bbf1d923cf422f904a977f33b430085a11a413f0e56f8be51f8537a667888cd1e2136663588c751d5f29ec53f8e7e9dcb31fc71d51499fa234bc85d8c8d1fca0efc6538cad0b1a33b427891491fa234bc5e78f711bb63f941df8ca7136e0d5c59f8ee514da3f4c7578d1114f629f46cc8de90f320ccc6604ee59fa226dc59f80091dca1ac45e78aad1fca0efc6538ddb1e2632b42c68cf9177e29ec53e8a7f1b3237a43cc8af31af2376c7f283bf194e2efc53d89b7167e2f3c53e8d991bd21e64660800919c6356c7b890ad066634426bccecf1af22ef45d88adf1cfe2b345a04bbda1d63f941df8ca70f32330460980091dd22f3c7898e2919e2292c67684f1191618845de8bdf1fca0efc65380091dd2356c3588aad1e262a9c73f916f20c63bac77182ff011e2ea2831cc0b1c292f7e5a08bdf0262350c8318b891e0e22446fc5149a29244f46b58d2119e631e42d083bb1a8624f45bf8d3f18ca2a0e5208b930ec22ed46e94ba9980e33ba5dacf0100fd45be1158bde96833bac77181fd0d92175c6034af39fa22f3c4db8b3f177e29ec53e8de914fe1ac473b800919c62ab47b88fe5077e329c6ed8f13195a163467c8af31fa243ac6ed8fe5077e329c5df8a7b136e2cfc5e78a7d1b3237a43cc8cc114fe36f40048ee519e234bc85d8c8d1ee23c4c7148cad0b1a292c5fc8d7916821ac473b80091ab62f3c5568bb122ee45bc73f833917d238541728f509683322c3108b410c422ef45208d83027e30547f283bf19da13c47c388171ace17dc7358c2a968336947b18c7b18f22fdc58e4af39d9e2ebc73f8af307a63d441768cb322ee2b245a04bbd9fca0efc67684f117262e6c6a181311acd2efe7e890eb00123b9c77186b119e234bc85d8c8d179e2ab47f283bf194e376c7898e29195a163467c8a4b19da2e745388a7314de45dc7888c8b177e2ef45da8ba91cfa27546b38a2b15c231e45cd8d2109c6065c2cf88bf1d9e3a6451c813f150630545554bbf9fa243ac6788a4b1fca0efc6538ddb1e262ab40048b9d14e245dc6458f1114de3b9c69790bb191a32b42c68cf919da13c45df8ae309c6065c615859f172e291c45f868d1d9e31e46658c151b4a3a4c09f4ccba1d63f446788fe5077e329c656858d1a5e42ec6468a4b1bb63c4c5568009173a29c48bb8c8b148e2e5c5398ee3199604fc74c8aaa977f3f446788fe5077e329c6ed8f13155a00245ce8a7122ee3c445378a731dc61ac46978bcf195a163467c8ced1a422b8473e8baf177e2ecc76789d51ee63f448758cf11fca0efc6538cad0b1a42ec6468c7916f6376c7898ae11496322c78889b719522cfc7148ced09e217dc2298aef1ace3c3c5cd8da7136e3b6459f80091dd23b8c7898ba71f4e3da25d3cd990f322f7c60588729b4f375c7e08da721d633c45258c8b17363c4467684f10f323f046a19003108e2e241698ba69b4f350c6d28cc10f16211c5d34f739816157a541cfd109e233b45718c2b1a5e42ec6468fe5077e329c656858d19963a4c09f4aab9fca0efc6538f131f0e30046058cee93ab26dc6de80091dce092434689d516412e9e78388911bf134be7e8902f0d6234ba7b8cfd117763f941df8ca71bb63c4c6768a87150a43f480e8a791dc240840048f711fa22e9c7f283bf194e32b42c68cf915563b3c54190bb191a2eec87e90211bb63c4c7148c971e423e247b98e86974f43ac7e88fe5077e329c656858d19f22aac7678bbb21fa408454190bb191a2a1c5428ee10022407400487d90b82325c50390511bb63c4c53c8e291b1a3c847138f891c5633045d38fd1150e2a146d38631203a00247708a7919da3dc45cf4ba7974e45347438f991c2245ec89e90d319fa2fbc7128c79111a22744d3819b1d452e9e5418bcf174e44f47e44f71974e45247b883e71a412aae7e88fe5077e329c5dd90fd20422a1c542901d001238b46ed8f1314f22f646768baf179a35946a084f31a422b845554bbb9fa23f941df8ca7195a163467c8bbb1d9e402c3618acb150e2a1473c4acb9fa243ac7f283bf194e376c7898cf1195a163467c8bbb1d9e402c671857b0d8640bc5658cc11c52325c6c68a4b1a4a19944b68d111fd62d9c6058ec501222e0c8738cfd095e1ebc77d8ffd18263d0c7e890eb1826439c09c8cf11fca0efc6538cad0b1a33e464b8f211c4e292c7c4884d13de046c712819b2066309c5a88c17091a)) (q (ReplayFast.packedGroup 6 0x33b4159823f1a4143ce67890f31e2128367f283bf194e32b42c68cf9192e394c2578c77109a33a263bcced09e232fc6a150f385da33b479690f31aa5394e50389f5121e12bc5c68cf11fca0efc6538cad0b1a33e464b8a4b19da2eec27890131ca63c3c63b890d07d628445068a831e8e365c5fe8d1f19e630ac7f68a83141a28444fa8b8d19da2eec2788c6f1a862e448788f8f1daa2d746324fed9fda39847f589d913ea2eec5c890f11f1e3b545ae8c6493b3350c15982ed13b23f941df8ca7195a16345fc8de9189127664ec8a1f1c9a2e5c6324e4da1e23e3c76a4c6f921a3f941df8ca7195a16346378c8d18f239346f4810505663f941df8ca7195a163467c8c97177e354c1768f9a98df3c7c61b8a629c9b0acc24983eb121a281c5ff8fe5077e329c656858d19f2325c7908e4d191a31ac6758c6f05da1f0c7008d1098df31bc7438cc11ae2127c06590071bd5393678f8c3714c5380660c902f096205bc7008deb05fe3642700c66b1c012a0e1f5890d140e27cc67684f1170a2e046a18a8309e233b45c28d4317022dd41f5890d1fca0efc6538cad0b1a33e464b8bbb1a3e2f8c11f8a4510a62f841dd87611836302c7268eff191a31ac6758e29198233f47e881231b9a28146f54a839a422a0c78f8c25186e298a541c2b31fca0efc6538cad0b1a33e464b8c8d162231e46f4810515061b046718bbf1cc23ab47f54a839fca0efc6538cad0b1a33e464b8d5305da3e6a5dfca8b151a2e743604a059dee222277fcf1f186e298a63bcced177613c47a78f4d18ee03f468f8c2a9ca72eec71589410476394a5f0c7151775274e5ea901a93972f4480f4af395e62eec5228abb121e3194702ca491c0945267f283bf194e3044810914898df30147f283bf194e32b47428c6f1e3e272c6a24d3197d620e47c249f199e2347c5dd8fe5077e329c656858d19f2292c67684f1148a0eec4f88d311976350c3b0807f1e02274c7878be1180a347c2788ced1976350c4e98bbb148a0eec3b0807f1e023bfc48785fb140a2efc5418c64940b27c47f283bf194e32b42c68cf91d9e347c7c48bbb148a0eec2788ced1976350c3b085fb1fca0efc6538cad0b1a33e464b909b1c56281448f89d31a622acc77d893d21762f345e38c84a17728246788a4b1e1e3f941df8ca7195a163449e8f11217632346088c79173213bc8b28dac97c32f847678fe5077e329c74b8b2d1776291468f83bb0ec2243c7f283bf194e36546608dda965b30446468b2c9b2b2e645dd8cf11fca0efc52584611ace2fac41c8e0519162b747c286b1220938165c981a31f0d3a5e7148b6e977f28b45df8bbb0c6e31945c98f871bf23a5c4dd8b4d1c0932166a28c849df7301468f8bbb148a1d8403f8f011dfe3bec7848d5d1ba636547388b9507c2287450d8e171c09274e2d98bba977f2d746324cbb9a3e2eec5228d311fca0efc6538cbb177e30448108c8d13a532ee5dd8fe5077e329c65d89f11a3e2eec5228d311ee22f8c5238bd521d63f446e64a479fca0efc6538cad0b1a33e47674cbb96de1c546604b799fca0efc6538bd117aa304459450eb97aa3f941df8ca70d8200146718d05165a3234608904d070e3cf27e8cbbb19e2292c24f85b31e1d3dc66788f709a6303f46984fd39fa23f4a71ccfd11c713b267e88ec89be33f446f850b99fa242e2844cfd1211145ce8b990eaa0433f448104c119fa230428a6cfd1229945667e89158a2973f448a550779fa241da890cfd1224140be7e8902ea03b3f4480e4d299a5243aa770cfd11dc135ce7e88d729e1f3c3c8754cad9fa232b269bcfd11a6d3a067e88e809de73f447794ac59fa22b12716cfd11c59322e64590ea973b3f445ce4c839fa2320a73ccfd11cf133ae7e88cea93e32eec5228d1f077627c43b05149991a298c85d49f180fe360c7a54e7f95c23e1279dc1731e752e665cc8cec9f033e0473f4f718b7e3c426e0c8471b81272e7e88fe5077e329c656858d19f22c447b889ca9e8b2b842f58f449d2f3a5c6e9893d13e12bce3c58c649ee33f447f283bf194e32b42c68cf9191a2c446358f71198233aa5f0cbe11bf1272e7db8b811e953dc63108c6497773f447f283bf194e2eec7b889cb182240846468e2f94c63fb24e5d0eb1fa233c452589cb1e1e3f941df8ca71bb63c4c656858d19f238bc7678f711c5213b434486131982344467e8f110cca29dc04788bf1c7138be8758cf11496272c78784f119da38bc6158af31ee245245bc8a1f18c204fc6c18cbb19162e5c5238f8700fe3a2c5c787611d2613b4167879f1cba276c7ac49cb9fa233b47178d2109c613c46158af31ee245245bc8fe5077e329c6ed8f131c5232b42c68cf907e2272c8358cf119da38bc69084e3179a34cc0048ce320363c424e5cecf1396318453b83031b063cec03f80091ab63f6467e86d714861d82835d06b1fa233b471784f118562bcc7b8914916f23f941df8ca71bb632b42c68cf91b063c046308ecf1bd22acc6a18cc117162e441f78df8a0d701fc7e88ced1c5e34842718f7122922de45dd8fe5077e329c6ed8f131c5232b42c68cf9192e38ac8358ced1c5e34841f884e309e230ac57991491fca0efc6538ddb1e2638a44e58a7706063cec0048d5b1fb233f436b8a430ec141ae7678bcd156634cc66080090d62356c817906b1d92) (ReplayFast.packedGroup 6 0x4074004913c9e13338c00485a11b5934b6300901e9ca7338c00486c317c645441248f8098d32f544248c691e6229bc73c86c29453338c8264f97979e36b26e0cb7f0e623702782cd711e0a43347308f97150e27428a5cb85229628645144dd7973a29ec6eb4b9d9ab62e74708ca6d14de3842615cc2f185529a65dd895d1a462c1c5348c2e99d732b42c6505995c630ca502ca051aa533b682c8cec9f673ecc6765069a0d233b267bccf719d930ae6158cec9f633ec467650d180fa4342717cbe315c2114c7ba51518b423cf280ccbc5203137065ca8dc0a2972e147a74c738b9e41f65c8907c9e1720741c780a91eb23c2c7ab4df593962f444db8ca91be938d65d78e349fbb12d46a549e9977627a47ef8fdd1632359c8b883be9edf24247b74c35986a31cc8a591509e4b01b47924a1994323d3a5ebcbd70262373250cca191e8d30de6c589d09cff0f9c73f4f1f9e3e30dc87e8e2e9a1309246844ac7958e3662652c5410566354a506cbbb12ba36e27a4cbbb02863d22881cc8d1776050c8814cf1995a3c7c2c68c8d220733e48814b79979604146e74e99951a2a2c5ce4d3f94e229b473e4df3979a41346a1c3871e79347e5b98f109fcb3f948b88f3f1a1d3c165468a8b1e0940a689d8cdb205230ba7c8c5bf16e63c42594ccf91776050c6468b11147231e261dcbcd203e30ec80d4bbb99da2eec2788a451652243c7c88d1f1a863e4468f83bb1652243c5dd8a451be61d826a1cd431a7e2aea6f9cdf31d32306c7c88b7917c633c45dd8a4b0b6605ec7878a0d194a33ac7298d2c941b283478491489f232eec6788a4b19da13c46158f911a7e31927c8cd431f22376c7f283bf194e39ac6608f71093e2a0c6768d21141a39b400291491a0a272a7c8c5b31e1d39b65418cf11cda354a735c715177539b62a08f1098cb2e3c594890f177629143b08c6516ba2e5c65d8e6d1cd63e4435582cf1da532ee5ae8a4519760e044058f7c965333c45258ced09e22ca47878fb71c56306c74c8df31a7e350c52c8b9918ed29666908ddb09e233b469f8d4317a22e645dd8a451c52296465280051a0a407a715ccf114962ca47878fb717322eec5228fe5077e329c656858d19f2325c6768e2b09e22a046a18bd11d26294c1dd876100fe360c5878de918c22f845b78f9b19823dc48794de9961e13c46788ced1d2638ac5298a811a86292c5948f0f1f6e2e647848de89d273a4c5cb8c649d2733c46768a551a4213c45408d4314962ca47878fb717322eec5228fe5077e3a4c60a842918ca3e1c0d18b6f1ffe38a44e58a5917a22e644db8c4d1952222466e8aff1bd92a065dd8a451c562a046788a4b16523c3c7db8b99177629146768e2b09e231146788a4b16523c3c7db8fe5077e329c656858d19f233b471584f113e230546768bbb14aa2e442148d21149a3c046788a4b16523c3c7f283bf194e2eec5c58e751d2e359c1da8201224233047028c649e0329346788ced14aa34845dd8b9100fe3c047db8fe5077e329c656858d19f2374c6fc8c1f0c3231947888e0516de3b3c7148cc1032e138c45f8bcd1b562acc2418ea11a6527c66158a5313e22bcc5c48ecf173244140048ce31f1131166228c2b14a627c45798c9d220a00246718f88993b3f941df8ca7195a163467c8b891d9d2a0655d8c6514a62e5c7c3880b188b2e447494f899fca0efc6538cf11e2222fc8268f889ceb3f941df8ca7195a163467c8ecf19e2292c5948f0f1f6e2e645dd8a45220a1ac46268e75188a22246f681f5150231947f283bf1f0e300464e906d16dd3a866828e3a949b2e44526807f1e02360c2fd8ea1171228e46e98df90c323d4a7dbca0d229132ee52282cf0ec132965418fe5077e329c60d8df3194a37325bcca0d16ea2de474c8cba98ef28345bc8be31fca0efc6538f091b9a127c6608b6e9da300246d64b0f8e2a2eea6f4cde9161e27c45ba8be31fca0efc6538dcd093e33045b74f09800a341465e4be1800a34146d64f8999822dba6f4cfe5077e329c6f44fff893e1b447ff4b298b662eea6f4cf711bd233045948ceb18d537d66e68af71be928365dd85b319e2292c7878a0d1fca0efc6538cad0b1a33e464b8ced17763e2471584f1148a2f842cc8f091da231dc7db8fe5077e329c656858d19f2422458d8ece98ef350c63b8a69109a294c5c88e690b9e426c74a50899bb63f941df8ca7141a2eec5228e291bd2422475e871519812f865dd8a45141a3f941df8ca7195a163467c8ced09e22f845b78e291982422461f8ecf1c262eec5228a0d1c5634fc55d8c6514a62e5c749880b17f9384e5598d431d7b296475e4c3f9f6e2c6e5c08e991ec142260bd8bba94b33f941df8ced177613c45bb8be717c6359c61584291d25394e7f283bf194e3af46608dda9d7b2f54541849f1b9a1b040028ce31d7a19947984bfd977629145068c65172e3e1a506cfe5077e329c6788a4b141a2f845fe8fe5077e329c656858d19f2325c72984af156233a25fecf0f15062ff47b88cc116dd2ff62578cf117c228347298fe5077e329c656858d19f2325c7908a4b17fa28246dc884d1562416c22b8f471e1e2e047e38fe5077e329c87986c114b242246608fe5077e329c656858d19f2325c6808e6112da2c6c0658ead187e384a5fecfe5077e329c656858d19f2325c7298ce89507)))) (q (q (q (ReplayFast.packedGroup 6 0x294a7c9d01d1d32352261ecc3d1fb1294e8178d4897e345c45cb8715201e450c5b98bf1180a13b46578b492236343c5e88cbd001226dc6ad8ca91bea294c6628a77060632b470a858d0c22407464c4b9797e2301438a8b9722863e4c5e8906f09da32bc65e8009136e356c654917116e6403c6fa8a5314ee0c0c7ec877d19bd37d65f386d11f812ec65f28bb1197a002467186b117a22ab44cb87cb206237d47c086d11e713e4e687917109da2d268a18d2322763bdc5ae8b491482403c55d9151185e42fc6c182cf19ae284c7c983791ead2e5e77b89f913fe30c45cb8d0f1fb633e42c68d7314ee13b4657830322e23c445a48b931e52454c7ce905d21fa3c6464d8bcd117e352c3e58b2717160fbc6fc4fdb992e3e725cbcb971fb626dc6548a0517a232b48b88d1f201e33145f38fc10da213b46574b978b1a33e464b8f9c9fb728145e88dac940b18042d08cec9b732f946cc4a19969e2e2c1f78d4e9def04448b850819906163285cc58d1f7f33e464b4a5999c61b0463f8a591c7e329468f4df58c0237d2632c5a11f7e319286fcb891ba20b4c8b85003a00645c283ec1851a3d339e5f38ce69f6f05ec73049e9a022404c59d49db94822d6c7f0886313b6360c1678e5aa2970b4c5c48dd0986b2e4c4318df895b32b6461a4e6d9cda452a714c9e91c5132ee7db8cba9e972a0c7a54bbba0fa2eea868d0d1177539ae73590de9ba32a0c7a54abb9f6e2aea809ce6d202536ae6d58e28942f285c5dd51579cda455a85fd0bf17752ac67368ab0a0072a0c801515ba2b62eea4efc9df1775420e8418bba9fbf3f7c5dd4e4f9c9e2eea5a4cb4917753cfe79f8bba9fc33f845dd500fa01e2eea5acce6d16b134866908dd096332c645dd5161950645827b8cd211ee242e251cca831471446673691189f173e2c5dd4ff995063fe26d2ca831b4943ee54190fa965f2cbc5dd50cba1962eea80ace6d20293afe75f8bbaa0b739b482d50f9a1f22eea4f2c9e5177541d683a8bbaa18f3dc486350e79cda439a843d08717753fee5418ffa9ad32a0c6d24e459c8a2eea7bdcf7b17753c7678e8bba9ca339445dd4cdf99be38a26b3cd671c513fce7f98bba9b2f39b46cb4c299cda30a2789cf13186936ee6dd8c3499fb33f47144cc1998230d26a7cf711a9d397e72f8bba9ccf399c5dd4e5b9cb62eea58ace6d162935ee5418d7a9ec72a0c7b14f6195063d82598ce6d16613d3e7368f4e9e9b39b47a64dff9cd637fa7beca831e9537ee7b88dfa9bf338ac6fc4f479cda3d1a6aece2b1ab9374e7158dd29a0f3df46834dcb9ee2372a6e2cf7d1b89370e7158dc29da73b4c6b44d839f6e1d827bccf79148245c27bccf791b0645c27bccbbb1cda404c78f8c9b1ef22c447ce858d1676450c83890d9195a35cc8408e6d0cf6305477b8ce9143236e45c28f9b1a1e0bb41598105140a307436b8b0d0fbe21b47ed5081a17e399c8408d0f22ae3314159810503061b442978a059f6e1d846058c1b140a379277bce6d1776284c5088f4d1e9e04245974f599f6e2eec7368c8f1eb2326c5878fb3032e28ac60d8ad11dee3e742c68f1f21b232b45888b9720261d847338b3b1816060c36b867b197e3d347a38b0d1a1e17145c18caf1f3621b415982ed1fb52bc67db8e6d17762e345ae876103060b3c7a38e5b16d6276c7bd4ef7991e3d647bc4ee58a823b948124b0f961e32bc77b8bbb1a3e45c45788aed15ea2b8c45f8eab1f6e2b848b88a55145628f477e8b0f0b6632ba77ecd730b1a33e464b8f9d1df93aae7f08d0f17aa233481286c306c6338c62d902f192a3aac00486c1154a3f046e78a7b1cf229bc6d68ad49def16cc8b88ae11eb235cc2c68f7894073e845014efda27645441dd8760961f3edc8b88a5515c628ac5878d0f10c62aec6178cdb13f227fc8288c9719f2163477e8ef717763edc7368efd15c245c45788aed14aa2b8c5158e0b185e348c66d8f1120ee3e7464b8c9b19f216346b99135198a339c6878b850ec2060c7a34ef79936340c7db8ae11ae62f345768ae314563f9455d8c83185e348c78888bf209a338c0048dac961f347c5788aed161e22fc67388cd204a1b0c67186c11e5a3ce45524b0f9e3e3bf468f8ae115e22bb457a8f79162216346b987151906127c5878ef71112302c6f24b0f9cda3f047478bd11676404c6814a53986a2eec7898a531b75339e46689d317aa1b446734e0b9f6e0eec3b04efda2e23d667db8a83145612143b082591ec527764ee8efd1eb127764ee89671c15360e541848517023d8282eca8320b9294e8078cc498e712148b84c21977630845348c7320b13c0e5dd8a41090a3c0a7e1c6951f8538a67148c34a2a345445254e9381222c32540cb0714953e864fc89ff1f412eae43191709edf29e45d58f6e95b32eec56c8f12a2a3348c82c8c2e9a5b0024696817322a238f280bd13b19f2325c80b4b99950e2a1473c4c778efe2c825e1cbbb14821ad45e14a5997c608fc6e64f799e3e33e45884f9f95063e748158f9f1ff2326a552cbd5175e373c2a0877f1d062f6c7c04f3994f62eb45438e7895ab1dfc56a82211e72167c5528f791d0538ae1b28bba9f6f208c5dd4f7d85222eea769c0cf177539b64ae8bba9a4319545dd4a8382862eea7b8c223177539ae3728bba9bb729ec53e8de698cb2f442d08daca293) (ReplayFast.packedGroup 6 0x31fc7974a439756291455d917122a22e4c5c78cbb217d29a65348b85148641624eecd0f13ba32bc7b78f9d192e40445d58b85148245c24eecd0f13ba2eac5178cc51862329c5f88a3319f216346418c0b17e233e42c68c8313ba2eac6188ca722e23c445c98a411bf2374c6c1869109fe307c3098c1d04b232c47a78b0d0d1a3c942a69011227a280c0048c9b20fa3bd2605cb3b13d22b4c51c8c130d2232c45018c9b0b6635cc14d907d1e22302c241911319aa3752519cc97140527768b88bab145e27e45f8868916cb29047f08b651b0616cc16789db13ba2cba6dfc2531b7d28be5178a33172a211c6e28b691bf13c961698d7a97db2fb47924bf18e2a2fc26c6cf211c4e36344fb8e2521a233a407390c69d0b29647984e879e423f1c7438e8513e6298c66349f793ee27f46744ed3888e3b4a5f8d17117e2325c7f28bf1192e45c477b8a411f3a450c6918c0515c6382c6174c059e3e2fc464b9171180a3e748a1902b20f236347908e27201e3bdc5208d1f16ba3ecc86c8b8f13be389482e8b11119a2f546738cc519493f967ce8fe497e32fc480891711a3e290477b8b851a1e443c4668f5915e2403c67c858d195a33144f48bcb09da2f5c6578d310a3e37d25c2cb851e8e060c6c1510fa2e2403c67c858d195a33146b98bf120222f9c8878bf12022347c63f89d319b63ba45eb4cdba2e2347c63f89d3201e33e42c68cad198a35cc5f890111dee336c5eb510f800a2bc48878b791ec1443e7d98b0f221d3d8688c8b3a95e33ba47d984ed056632ba5ebcf792055336e5f38a411c162b8c52a8b0f0bee30bc65c8cdb0a3e2f5c5788f9e9a771a345bc8bcb0cf62edc63b4f7583223d8a7bbcc8d170a2dfc6818c789a0f341c5a88f9a9dd7290c6c14ee381fa4542602cf1f191a2fc48b88e4f162230147718c151a3e23344e98bd522e240ac52c8f8518263baa771cc1114823bdc5784c059e3e347c8b88e4f162223344e98bd5180a3b8c8078cc520563e163688a589dc7323468f9171195a33042c68bf118223b8c78f8cf91a3e45c45878be31dd23e147bb8f750d86147c69d8c1b119a2c445c08f609a77323467c8dcf0efe31e469d8e9919323ca4727901b1d9d3ca6794901b22c23b3a771cfb3191a32b42c68cf917e230447718c971f3a288c7678ca5991a450c2a08bf1182232b42c688bf13a61b0c1b18ce3205e1b048159079194a404c6e782ed18f22edc83d4a238c42288a771cf1f183623345888b811ec13ba611f84ed195d3bae6628b5796ae07045cd8d0695a737e45c991709e673cc45698f32989b3c7c626888900123bac7748ce31dc6356c3588aad195a16345038f131fa60c0c4e68e151fb229bc19c8535180e38cc8bb8a7b1de62b248818baf179a19947978f8122b232cc2978de522de33ba564c4e3178a289a563cac9158d289e4db8dbd00123b9c62681970d1a366c58e8e329ca3278c78289f713ea28b45a685f91cd639447128a5b16b6396c3c28dfe9e0b389c78283bf194e289a782ce271e423c1464b90111b4a389c7908f05192e40444fc8b492286446c6d686b1140e40bc7f44da5992e2f145e68b3b1b4a326a782cb49140e3fa44fc8f051a5e329c1df91431842343c74c8c2914aa421c838912b1a2930a65038fe91d321b046978ca7077e3c144fc91431842343c89d8b4921b230a468a8f2d1911421e486908698532e0c4868c289a5f289c7134f059c4e3c14697890d1a2a28445a48a071fd2389c4fc914322763c8464b8cf90b1a35cc80a8a5720e229a45878453047e32e428f8f2d191140566918bff22a230bc80a89e91832001452190bf1cce343c5bb907905da3372782c3bf194e3c8464b8cf9195a1632513ccad0b1a33e464b8f2099bb041466e4d2f9692281c7f48e2713f2439c7a78f4d1a2a2e1407e8d2f077e329c7908c9719f233942c64d2fa286343c6918c2f1d3244aa5a4c9f9169234bc1df913b195e08ec5134d2f9c4e3c8464b8cf90b1a329c6564a279e9e3d345b58b6901fa454405b8e51144e399a696c1051bf92d267138b49202233e42c68cad194e0efc6578a071fd234b45038fe91a5e34545c58b4d00fa02046e54d2d9a1e2f4474c8d2c9693325c7905113979a22fc8894b97972e325a87aca6f14da43d2720cddb1c59377e4b690a919aa377a729caad1ca63902646cc8d1e3d2e5e6758cf8951733146604c3782f63c4a67bca8119ee136c7874a8d89b60fc47414cb3959232ca815c4ed195d33fe3f2851f1b9a373c3b68cfe97e32fc48158bd11fca45c2730ce61151a2a2c61b502ba05645c2730ce61150e2a1461b502ba0563c847138b97169216341998f0496932fc48a18fe520de403c5b98cad198a36b44db8ca909da37d46574fe59a1e3f942768333169140ae8b88bf1192e33e42c68cad22862dcc8078cc50e2a13b4657911b1b5a26dc6548df51a1e0ccc5a44bf197e22f3c5e68f9d205643ec64d4bf197e23dbc5cb8dad0012293c7c98d7094a33e747b08c9a949f3dbc6d68009149e29448a88e99203a3eec80b858d1b5a26dc6268ca911123e846769171201e347c6628df51fca35cc749852f0fbe45b27b7c4db07e233b27d0c6b1161e34c4662900f22e12fc62768cae972f2e5c5f88fa1192e33e42c68cad18161c543be8d73161a29dc7ec9171137e356c8078cc51ede)) (q (ReplayFast.packedGroup 6 0x358683e8b6b206232cc6b0907d16d640c46598d0f1eee30c4534913b2022340c64b8ce91e42452c7138b73148245c25b9cb7317562dd46688abb22a22e3c85f8b911ca245c47bd8df913b63c2a5b9ce610cca2dcc45f8c7c9ac3450c50189e9192d2dae5ba8b15111e32cc671857b16d635846598b8314a61b0a5c1cd711706409c4ff89f90d8632cc4b68b99205e3c6480b8b271a06165c8734b8397063a148084b83992e280a5b5d14322762dac6918b831a1e27746e98bab1576454461790bf10da305470e4b83a0fa2c545ea8b8294d3343c5d58a689d0b2c547428d0f17562e1452091709ac3316c0088b75162a19946b04dd3991a343c5d5914316d629a46088b0d0dae360a58acb7517e232bc58a8dd3195a320c88c8a771e12199425a8c5b0022346c04786131619446665991192022325c7908e271a0633a47308689195d2dae5209170a2332fc46e98c83162a32bc5ba8ab122322dac64b8b3b20621b0c1b18c5b1a4e00445ac8b99205e3c64636902f17322d645e3825313f235247e3896d0d1243d46b84c6da2762cc47e38c6d12da43e43448d70a1f32f1c12990f5a09643d422f8b1d1cf12dae6578ab1140644ec59890509ba732346578cb318d616346a28cf91562325c6e9913b20a22cc6598823b16d63d3487c8ee29ba7163467c8c9714052c566468caf196631ac5f8907d1642320c687858d1a8a2c5467c8ab1192e4142784c66518fa22fc68f4a539732294a757d02f0d6236b265dc9fb1e42389c65d4e7b973239ea659ccb316422f347578a050d86338c00489cb1e123a0a757c9d31a3d39ee69f8eaf1cf52c864668d1e9967347c5e68a051966444c67180091b5932ce687917114822eac6598a5517e2320c2c68cf9192e280c89d8abb22a132ce6598fb31a3e2f345028aad175e22fc80f84e3032e00243588ee71d5e366c73c4cb3991a45c47d98d1f1a1e2e4c5e68a0517e22edc45f901f09c6065c61d86b1136e0d5c60d8ad120fa32cc6de8eb7164233046418ca70b1a31e45bf8dd31fc230045ba852f03ea3b6c6098c349ba732bc6e9873119621e5c3098b0c96eb2fc45ba8c831b7616345228cf9192e302c78f915714862fc45ba8c830b1a33e45888bcd1b76347c45f88cd1e5e338c2d98009197a32ba605cc0b1a1d2dd68ab8a0516ea343c7c88bd1154a347c8898c3b0d863c247414aa59e3e2a948a18a43162233e42c68d7322ae2dd46878bd11f2228145b990711e3e2a945218b1119f216346b98cad16ea343c5f18be721b2420c6625071987241c42d98caf093e319261ccbd11396150461c4aa59486326c7ce4b759e3e290c5ba907d22ae2f345529157179a281467180091b592a9680d8d1e96eb2c4464d8cf90b1a2dd46b95157a2ae29048b85157991a31ac5f89157154a340c54b8d0f17e22a942c68c831f22347c6568f6f10a62c34772850f10c227a43bf868d17963acc71d8ef50352373c75c8be31a7638f28abcdbb1ae616346a28cf9192e455c78f8c8d152e343c5218cf916222f5483e8c97202631e48188b83195e2d645ed863f1f352f6e54b8d0f20fa2f548188b83195e382c83e8bd520622e0c6578ab119c61b04361902722e2322451d8e8f20a22f6c87c90d8a2af280c89d4e0b9c16360c8a8818322ae3c742e28f4c971b143c4308eb29707127c52c4a9797562e1265dc17b1cc12a9667c8bf110a62a946568c831dca2c32552ccf9192e2a946468c6b1a8a404c63c8cf91976343c54b85b3170632ba54bca971e3e32ec6878a4b1a46290c5888bc710a63dbc5c68c1d077632248a88c2f19ce23343bf90830cf62d94721886d19bd2e3678f8c8d18d635145c68a431622325c5f88d8318362d5c8b88a591f0a28f48ad8c13093e0bb41c08cc11a0e331254bc5b3195d2a967ce913a9dcb3c7c5218b1120fa325c7b78d1f117e21842878c0b1a1e2f548128ee50d86338c7d986c1161e2f8c65c8a2f154a18fc2b48a971759302e65d8f9d22752e0e78f8c8d148633e45888bd5059e042464b8f472026360c5c18c7918363e6c81882ed14b132ee5d58abb19764542742d07d17aa127c7424a338796346a517cd1f1aa637342a08be31f652d967b78d0518fe2d5c5e68fe696af32342c6903118f231ac8098d44a0b345c482c8b5719d5416678f8cf91e062c426f9cd0518fe37ca5bacbab148a2aec65d91511f3a44ea65dcbab171e2e4485f8cbb22e1452e8548e86973724348284d079736341a61ccc391b9d290e63991711ec6290412c8d8299d733146754f6f9d7e16cc6574ebf93ba08fc1598fb2940b27748378a0522852f6e4ee8bd5175e2f6c5878aeb1a7e3abc73c4f1b98d63232840c9f5194e0efc5f8908119d127d66748cad0b1933a64fd8cf9192d27ee4fd89f519d13c167828f1aa0ef36a42c68df1194e0efc5f88c829b5327dc67c8c969be337c46d449dd93ba41dc64689dd1a1e2eac8a1913b14d2304488d8caf1ede3afa4eec9dd2276450c6878a43223632bc75f8a4122e1290e6468d0f13ba450c5d58bf118d629a46a28c8320223dbc78f913b1486450c6918bab1b062aec8b88c89183a1b5c1679151185e2d747f08b0d171e42fc57b8cd7229621844ed8a1316223c2c83e88bf186a38ec5ba90589d7f2eac5f88abb22e21a248a890bf1d7e1e7c0548b6518693dbe5209170a0b3) (ReplayFast.packedGroup 6 0x2435889b71de6338c6548db91d5a354c7898c831826432c6c64f3997a22ab479c8c6917ce272a53dca7b22e62ebc5e88eaf18362ab46d680090d62341467189d31e623bcc5d88df294f7306c7e18e529b9f3c7c6538cad0b1a373c67c8b11175e2f3453d8ca7195a1634300866d20de168460c8c9914961a246b88ed3109213b46604ed38cda41bc3008a4b0b663b4a53dcb071e2233dc53d8d33155a1b0c5768ce300123502576caed20d129ee88984ed1981373e78f8ca7195a16346e78ca7195a16345e88eaf1a0229ec54088cd17ca4412540ca7b146e3e048824dcf960e33e45888bcd1d5e32646e78f11030a33048828eaf150200246ad83331ae21c546538b751e263f4c2768f0f06063f643be8cfc95db2bb45758e7a99ef2a0467b8a551e1d34ce81781730d6234ca52aca5507e241a2525ca4b1e1d306660c8e3e9da7329c78984ed18d233026e7cbcd160e3c4480d8ce30012441271ccca70cca3c4c7e9845f1c712f9651b8e869f03002467189d31de529ee53d8fc3119a265c6448c8a94f729ec46689971f0129ee7828bd11ca63ce48828ca713ea37c46608f1300121ac44db8ce31952274c7568c8315b2389453d8bf117ca354c6e78c130eda3b4c2618daa94f732246454f819912322a79cce5317a219947988ce3001244126e6cb75182603c46e64df397ca38fc56e8e7a9ca7329c5e88f13195a16347578c991ae2394c5e88d09155a37cc0029105175e00243588ce313a642a47798d5317ca15a479c8f809ca7093c6604e879de60022641cca7195a16346418e8698d32ebc5e886651e6231a453d8e5297cf00246dc8ce313a63bca6e6cdcd17ce359a7e1cfc317a22ab4671902513a60e1c79e8db91de53f0e00491049b732b7c6dc4f919f863e426efc849175e2f4455690a90c7e25b43618ce319a6377c3ec80091c8232f469f8a730e5e28ac5708b9115c22b7c4b68327119e3a047418483030a2b5c56d90a906c632546cd867b1ed636425c8c6c3215206144248467056e3f547888c33160e2e444f28cef182a399a6cbcca7195a16347f58c8399f2325a7a5c4851e95354e6e68d5317c62f9474185411de53d2e764906f20593e2e7c58b691e953b26583902ca23740b488d91729fd7329c5ba8cad0b1a32647648fea93eb329c4fa4df19be2329e6538b75877e2fc678f8bf116ea320c2c68cf91b2e343c5b590df16212dd65ba8d971a1e2eac4d88fe122e12eae6cb8d0f17562dac4ee8a0319362e2452849dd9e3e365c6878bab13ba2dac8a1913b140a29a452189f713f63c845958e27140e2e6471286b11af62c4468f9011191e40647f08a4116762aec5bf8ad322a23c2c85f4b2b9e3e290c4fd89f72276365c8a18a691a4628146878bab13ba2dac5ba8f051c4a35ec5888d1f2022323c5958b7522761a24657888f1486450c6918a051b2e343c5d589dd16d63cec8018d011a3e16346478cad16ba3f845208abb1b06454461782cf0dae42fc2718cd7161a30544f1886d1e1630d45e78c66986b30d45c58e8696572d745c98fe11482398455d8d8314ee12d45959151185e0b3c74390bf19ae2e2c5098a2f9e1637e26bdcb89032235ea79dd02f0d623cea521cd971a1e2eac5b58c9b1a3e2e246bd8c8f04b229046c14a059b2e343c5d5913b1a3e323c5208abb22a22e3c4ed4d979e3e365c502901116d6290c5884a059e3e2dac5f88a051906163467c8a43162128165028bd1145e1ac46d64f9197ca33fa517cf1f145e15a431f8f91140a340c6578b6b22e230e45bb8be31f66272c4db8dbd19522e648178d3b21b22dac7cf8a031e06326a86cd0d91e3a1e7c6628cad0b1a34046398b2898732dd47c891711a3e28bc2b4863f182628145b58c391f6629545878cb91cfe305452090591f3e40bc89d91510776360c6398a3d193634046838cea99ff1ac45e89019139633fa517cf91140a2f4451780051a0a36b2681cf1f1b2e2dac6818b1120222f445028a8b17e233e42c68c831f2228bc0028d051b59340e8b88f031b2e340c5f88da9140a2a2c5e88f91145e00146828cbc9b53320c2c68da919d233e464b8f211c4e389463981911ec5340e8088d03192e36a46748f211c4e389463981911ec52a2e78f8b6b17e2304c17687d7093e2a2c83b90811982320c653858d196233e464b8b111e42389c7cd8f1f093e2fc46418b6b0b1a33e45888f0322e13e6e7cd8e25170e2d443578dfa95171b4424f8a8a9b2f2dac6cb8c7319363afc6578ab114064144598913a9d7f3c7c75f8bf116d6365c6398b1119f21634641849f1a3e32b464d8c1b17fe27a45e5877f0d1a3a3c36080050352327c5c68b0d01223c8471389fb1cc232cc7438b9b941a2e6c8734cb3862a375a6cbcb6b1b2e326c6598f9d227532ce6598b6b1dd60eec8b89151148229547058f79195d3bae6c18a4122e1358622b8d609b2f2dac5c08d7b1b2e09645288eeb205132ce6688b749a7734ec68f4b6b991a2fc45b58c830b1a33e464b8cb318d635145019143162a2c845344b15991a2fc45b58c830b1a32cc6358d4519f2325c501901318f22f1c8a18b1516ea40c4361836319c631fc8178d271d4e29a4129907914b238bc17687d71c7e3db433d8d2ca06332345f88b6b190616346598c6b1a8a404c8188c789ac30fac8284b6b96d6358483e89d31a3d))) (q (q (ReplayFast.packedGroup 6 0x414403e911aa27b37c46fd8355227a31e2627cbcd175e1f2c6278cd3215939ae5048e6b20a1315e78985eb00462b7c5e684b514ee199479886c318ae39dc5468f4517da3d443644a29995a3c6c6a28a2919823c4c5568bcd175e40643618ce30012407c79e84f31d062b8473e8a77066629aa80cd0191916406c7828cad0b1a2f347578c9919f2325c78991451b9e24c480c8cad0b1a2f347578c9919f2325c7898aad066635c453b91051a0a3a1c5ad88bf15c235542768e3f190634a450c8c4d20a12d6e5ad8cad0b1a33e464b8baf1b9e002435889b71d0e3bc469f8e7b1b7a3b8445f84f316ee2c746aa8c7919062dfc5a78a1907de37ec8288dc30bea28b472f51459be20ccc6b8910506ae34147439145117e2b445678ae11aaa13b471f8c831a52138c5648eb7189a31e40fa9051134e36ac7b884c3142d4516656858d19f2325c5568bcd175e373c35883571d0e39ec45f8bb71aaa45146418b7f134e0fbc1aa8dfb16c22d3469090509b972d3c6e5501b979a3c4c5568baf1fce322480d8c3b19c63a0c0048ae11e7a13cc73e8a77066629aa80cccad0b1a406463c8dcf179a2ab46848ac7220934264988b7f1e262b7c5e68eaf155a2ebc7f38e7b17da2ddc6b384611bf13f9e5e686c30d623f9a80ccaad179a40645638d08945332b478d8d45179a3abc2c68cf9192e280c5148f13179a008c71c8f130d86338c63f8f450012407c71f4e399e6242a43328fea945328a463c8c8b195a3c6c6a28bcd1d5e3c4c5568baf1b9e32240c288bf222630ec3618ce318b63a0c3ec800915c23cf469f8e7b1c7238c45e08beb1b2e29f45fa8d6712da379c69489791c5736ac7158dc0945340641298a29001130ae26d83f11855372e5c583ef1b9528d651a8a5f1cc5373e6e78ff31e9d373e6e78c109e9f32b46e78f1b1a8a2c442c690131e9e32b478d8d4517aa38b4656858d19f2325c6b0905b1e9a414446389e31bfd38b67168a6a9e9f33e464b8c79178e38b45358d6120b63d3c7a69051021203f44f190751f62296c5974e119aaa1f2c669cce318b6334c3ec80111c2138b68098cad0b1a33e463c8c9704a62e6c6418d550f96338c62d8cd30fb20044708ce111f6a38b2535cf05195a16346b88c99219a29aa6e7cdcf1f7627e47fb8a629b9f3c14656858d1b9e2f4467c8c971d923d2c67b85b31e2628e45b48c7b190613b43448cc1223a3982764cdcf1d9212145e88b071e2232b42c68dcf17f228e45948c7b20322f1479b868d144e002435889b720d23b9c6de8b1d1cf229c46cd8a6f0a1e2b8467e88531e2529be3588e7914de29b41ab8bc5155a31d473e8d3717662752764cbd11d913cde81785a90d623cda5e8cdcf1e0a32b42c68bd119f23d2c336906f192e292c34485b309da39847898cc114722da46c78c8297a32f446e78db91eea287c51d8a3d0c4233047cb8b86943f373c6dc8a1f1eea373c6dc8c1b1e0a32b42c68f9719063e447fc8f7d1be215a47144a1f882633025c3cf05195a16347578c83170e287c5fc8d691ff23d246f88bf7169e3f7c51289e71cbe2c8c5af8a83228a0d5c80c4f91970e32b42c68f131ff23e447be8df11826127c5a78cf91b96353c6948c9700fa41427bacdcf1b723dd47278dcf195a16345e88eaf1b72306c5ff8f13229a35a431f8d529eeb104c6604f7d9ad2354a727ccad0b1a33e464b8cba9b733c146dc8e4f1efa3e5c5b48c829c9f33047278f751be136e67be8f051b72375c6608f8b1eea37c26ebcf7d1f2e2da46414f91957e3e427cbcbd11f2e0c5431f8009136e2cfc6eb4db9995a16345e88aad1e2628e45b48c831f2e00244db8db91b7a32a46458c7b18f23d8c6448bf70efe31dc58e8dfd176e2e740ec8fc096d32e1c6e84f7d9e0a32b42c68bd11d5e32646b88f631efa2da472289e1032237c2722ccad0b1a2f447578c991ae23914656858d17a23df45c38c8316f62ab431f8c7b1aa63cf456385bf1912322a722c333198127864f08b191c89354e5e88c7b1e7a002435889b71952354a626cca718993fde6538b971fed39864fa8e6096532ca478f5103a2063c7a541cca7150633c2672cca719c936ae5f88daa9fa7329c7e95021994e4082608cca7182232328a6cb752299363e6c78c8ca28b45146464d6796ea359a789cca71e25362e4fa8d8a995b329c6564fbb994e3eea67ecb7519f933066538cc09be337c44fa8e2498f331e46464c7b98f63232588cca71e3e32b42c68cf91621373e78f8ca7195a16346e78b8d1e3e329c6e78c1b195a16345e88d0119f2180483785a1162230648168111198230dc3328f311d061b0a61bcca7195a163464c8d711bbe30da680cca717a2306c656858d1d5e340453d8bd117ca274c6718ed0971b2c1c67c8b11179a2e3467b8d3319323b247888111117e33043448d711f6e2dd4825808f0c2633f25c6cbcd160e306c788901b19c600248824c2f96ea0eec36b8c2f19fa2bdc5c64fb78b663c4a5f2cbd117ca36b26efcca7195a16345ff81111982377c6cb8cf9192e3eda53dcca7183632b42c68a7b1f863ce47df8ca71982272c8338ca7175e2f447578aad17c633fc73d8add15c23a047c08f1313a63e5c6718c830d8237346c65067a05a348c8338c329f87306c7e18e529b1b2b646c64cff8d86274c67f49cb994e2f4455689cb1876) (ReplayFast.packedGroup 5 0x35926e7cf1b179a407400484f31ac9281e5038f1a950b2a1478d4bd997b23c6a543ca871e373c6c6e78a6b1712374278dca6b013a373a535cb1114d6404c78d4a6b9e3639b45355013995a16348098c7919f22f1c1298c97173638446414e6d9b9e32b42c68e6d19f2325a78dcf1b1622304452491051e7e373a524cf13149229dc6e78b93146e3c14656858d10c63f845208d830dae33f4047904b19822f0c1c78df11bf22e2c5bf8c8318f61f2c6af4a4994d62924656858d19f2325c7578a6b1b9e2e4c5ae88631fc229046c18abb0d120b3c501896d1faa30ac7d28b8f217e31e44ed8e5b16fe278c5174a039e0a280c7898dcf1b2e39ac5048df120a228b44ed4a498666330279fcf3f198229244318fe1157616cc6c18fd510162eec61551059b9e3cfc6608a37220a002467191131d0d412e0478a77179a19948258a33117e2b140e24fd59faa292c45f81852226348c61783629d5f2f347578a3718fe3f4c5d78dad198131fe5358c7f066633026d6cf130efa33f43428c3d1b592ebe7898bcd175e199425a8aad222641347438d4298ff28dc882800919c6444c7434aad94ee2ab43618ce318fe316c00480111e7a407c68d8e3f1186330a78dccad1e362c446a28a291fce322c62790ad179a19944298c8919fa061479983cb10c21b0c63f8e73086233846558cd1029a2f72856c7151981313e0bd8a6a945332b478d8d451452313c8568c4f19163c4c6568f1b1a8a2f3462b8a770cca322445f8fdc98af313c5148cad1e3635145358c5722261b0c54686891a5142b66608c8b1e0a32b42c68cf9192e3c4c5e6833314d629dc856833314d62f3464488bf19a6373c50c8dcb20a201f488d4cd399061f2c6698d54a15b37c45c58c830f96334c8568f331d013f9e5d78bcd1fce40bc361871502f6330453580231bdd40be5568dcf205e2a3456e8e8314ae45cc4f28a349fcf3f9c38a8cc09fcf32b42c68cf9192e3f9c6458c892226338c00491049fcf008c5e68eaf155a2ebc7f38cbb0cca3cc46718009203e3a0c56ecadd17d239ea740ce81137d2e2e6e78931195a16345c583ef1aba37e460f8b711bf62fcc1aa8dbf18f139ae5358a031e26320c7358fea98af32246454c4f945232b478d8d45189e28a46568f1b1a8a315c789802315be163467c8c9714062ab45e68baf1b9e34cc55f8c889a6734cc6cb90a912da1b0c1b18ce318fe2a347a28d3f1cf62fb469387d91e1e38fc73c8bb71ace2bdc57e8a7d1bb6380c4bc8e2b18f1313e6608f1315be3c14656858d19f2325c5568bcd1b9e24c41998a6b14ee313c6418b8b07de37e45b88b771b3244f46e78a191b96)) (q (ReplayFast.packedGroup 2 0x2a1c50389d1150a32b4810845720b532b665690b920a12a165428ce51b1616348208e26a0433c6c656858d20422f645fc914922052f6658890211e362f645cc86c3203a359482687151981408678d902121f92f665428a8717b23c6c7898a79203a00247708bcd1b9e38d45708d411c7935965e68009070e) (q (ReplayFast.packedGroup 1 0x40847a39021150e02647fd4b81950e2e048104a87950e2c448108f1b190628345038cac9e373c6c5cc86c3203a1f642e08bd31aaa1f2c1298fca950f) (ReplayFast.packedGroup 0 0x1702)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040180050000004100060440000200040401800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040180050000004100060440000200040401800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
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
  have b40 : plus l z d 40 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 40 = true ↔ _s 39 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j20.mpr trivial)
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  exact peel_all [8,34,47,48,58,66,81,102,106,113,114,128,134,160,162,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b24,b29,b33,b40,b51,b53,b56,b57,b64,b67,b80,b81,b87,b88,b93,b117,b120,b121]) rfl
