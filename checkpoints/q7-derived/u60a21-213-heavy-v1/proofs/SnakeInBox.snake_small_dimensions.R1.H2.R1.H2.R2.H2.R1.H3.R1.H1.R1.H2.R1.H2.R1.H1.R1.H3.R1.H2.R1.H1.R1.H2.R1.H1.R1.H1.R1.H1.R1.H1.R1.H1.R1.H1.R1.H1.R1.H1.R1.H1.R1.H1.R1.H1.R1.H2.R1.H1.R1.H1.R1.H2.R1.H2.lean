import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1218209169838954549289179250796)) (leaf 52822711)) (.fork (leaf 1010214688548219814063071363096) (leaf 4522461))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 7129)) (leaf 89620063739907)) (.fork (leaf 119307280507029) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 35736342732825)) (leaf 136905372803301)) (.fork (leaf 56187573) (leaf 4260119))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1168690358751333830316596461656)) (.fork (leaf 56531679) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 70927023808609)) (leaf 120407194820635)) (.fork (leaf 99515801968661) (leaf 134702322573365))) (.fork (.fork (leaf 119310502109321) (leaf 122606218076311)) (.fork (leaf 70926889525345) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 464584073995)) (leaf 53332287332425)) (.fork (leaf 4309329) (leaf 54628696190))) (.fork (.fork (leaf 67626206978075) (leaf 681)) (.fork (leaf 99517413531813) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 53221707)) (leaf 693292364427837485998026178568)) (.fork (leaf 647) (leaf 133))) (.fork (.fork (.fork (leaf 51809779796) (leaf 138003542139035)) (leaf 72018749874179)) (.fork (leaf 4424105) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 693292363247137775041065943048)) (leaf 250)) (.fork (leaf 122609976598687) (leaf 12645390409731))) (.fork (.fork (leaf 136901614280873) (leaf 69825498701855)) (.fork (leaf 767577834835439090877182820374) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4407755)) (leaf 122608365592731)) (.fork (leaf 61029808365639) (leaf 4571551))) (.fork (.fork (leaf 4407775) (leaf 96218744414255)) (.fork (leaf 455456154355) (leaf 4391277)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 437468783299)) (leaf 139105067180253)) (.fork (leaf 123709622509721) (leaf 47782756376))) (.fork (.fork (leaf 4243837) (leaf 68725987057741)) (.fork (leaf 464718308107) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4358445)) (leaf 45501833335)) (.fork (leaf 58203051) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4227393) (leaf 33538661785629)) (leaf 46440415236)) (.fork (leaf 583) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4366867)) (leaf 4596271)) (.fork (leaf 58022805) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 112706183635021) (leaf 1247920940039705221737177612408)) (.fork (leaf 940910596906454227163330347068) (leaf 48722395174))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 649)) (leaf 121510330736837)) (.fork (leaf 58384725) (leaf 4424081))) (.fork (.fork (leaf 62127843418129) (leaf 56351433)) (.fork (leaf 4440461) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 58384705)) (leaf 136901614280857)) (.fork (leaf 95117218521101) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 7194383321030331514884) (leaf 55777923)) (.fork (leaf 4505993) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 673482905652448238364382052364)) (leaf 439079592649)) (.fork (leaf 4473267) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 95115071037483)) (leaf 4522389)) (.fork (leaf 4325725) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53762445)) (leaf 452368769771)) (.fork (leaf 4432411) (leaf 5014111))) (.fork (.fork (leaf 4440533) (leaf 26941189365777)) (.fork (leaf 1010224360840251973481320841240) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 72018481422339)) (leaf 62128917192777)) (.fork (leaf 57105189) (leaf 139104127590573))) (.fork (.fork (leaf 59930162520133) (leaf 1183547452611514839356069757022)) (.fork (leaf 4538783) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 51129505521691)) (leaf 123710025162911)) (.fork (leaf 4473335) (leaf 124808731320451))) (.fork (.fork (leaf 4358513) (leaf 4358465)) (.fork (leaf 70926889607285) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 6 3 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 46574649350)) (leaf 66526426865737)) (.fork (leaf 4489679) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4292893) (leaf 136904835899561)) (leaf 139104127393965)) (.fork (leaf 112711552868493) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4473303)) (leaf 111610833232003)) (.fork (leaf 1143928535577249675705230868558) (leaf 4440469))) (.fork (.fork (leaf 4538769) (leaf 132507191861423)) (.fork (leaf 4424161) (leaf 4506059))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 136904835915945)) (leaf 4588001)) (.fork (leaf 137997233119323) (leaf 47830433718279))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4260225)) (.fork (leaf 101716973658265) (leaf 48930482233367)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 125909316690019)) (leaf 419212944143)) (.fork (leaf 1158785629363652716749034520660) (leaf 440556167885))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 475322802985)) (.fork (leaf 4407703) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 16084304263614980227)) (leaf 53332690018385)) (.fork (leaf 4587981) (leaf 405521064685))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 47832447000599)) (leaf 1119161876109595754168954421316)) (.fork (leaf 140204713140347) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 643)) (leaf 4596271)) (.fork (leaf 4588017) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 44535523156041) (leaf 18143888220177)) (.fork (leaf 822053845287203943693542785036) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 990414902064898750246649167888)) (leaf 461765157637)) (.fork (leaf 53332689936415) (leaf 51129237069837))) (.fork (.fork (leaf 139104664330421) (leaf 4522391)) (.fork (leaf 437603017411) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4571567)) (leaf 455590388467)) (.fork (leaf 105015642808479) (leaf 226))) (.fork (.fork (leaf 42334217707533) (leaf 4588013)) (.fork (leaf 128104447402121) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 4555237)) (leaf 58006419)) (.fork (leaf 1124119076801860423673539772486) (leaf 4571545))) (.fork (.fork (.fork (leaf 4489723) (leaf 473711993635)) (leaf 4301323)) (.fork (leaf 46734143692805) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 124806046703747)) (leaf 55056939)) (.fork (leaf 96214716899371) (leaf 4334095))) (.fork (.fork (leaf 70926889525313) (leaf 125907840344261)) (.fork (leaf 24740152582149) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 577)) (leaf 629)) (.fork (leaf 4522451) (leaf 4456873))) (.fork (.fork (leaf 96214717030447) (leaf 54335955)) (.fork (leaf 139105067245805) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 52480950366)) (leaf 54122937)) (.fork (leaf 68727597867061) (leaf 51132995575837))) (.fork (.fork (leaf 4276601) (leaf 53746059)) (.fork (leaf 57645927) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 127005338443943)) (leaf 136904298930377)) (.fork (leaf 4530727) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4407727) (leaf 4555257)) (leaf 1178595087991454503742496538716)) (.fork (leaf 105015105871919) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 99509896421429)) (leaf 112713566560333)) (.fork (leaf 464449839883) (leaf 62127843418185))) (.fork (.fork (leaf 140202833862871) (leaf 1010224360840251973481186525208)) (.fork (leaf 54303183) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 65427854876743)) (leaf 66526426882133)) (.fork (leaf 35737416622125) (leaf 4456929))) (.fork (.fork (leaf 4424185) (leaf 136905641074869)) (.fork (leaf 80823433846787) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 53598585) (leaf 4260113)) (leaf 470758843163)) (.fork (leaf 85214097530891) (leaf 432904823479))) (.fork (.fork (leaf 4227457) (leaf 70927023825007)) (.fork (leaf 98416693764227) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 14844950634499)) (leaf 57088803)) (.fork (leaf 673482905652448238364382035976) (leaf 53401953))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 70926889590881)) (leaf 1129071441495734758279361364040)) (.fork (leaf 136901614297269) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 53332287234073)) (leaf 101717107974313)) (.fork (leaf 45636067449) (leaf 51272843340))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 52228882915351)) (.fork (leaf 80814775779332) (leaf 4473305))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 15971647750865510403)) (leaf 46843117578)) (.fork (leaf 127008828317795) (leaf 134702322065461))) (.fork (.fork (leaf 16079800114231795843) (leaf 1064700371882249584611865968782)) (.fork (leaf 136905372803273) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 47380054034)) (leaf 4210991)) (.fork (leaf 130303739076653) (leaf 4473271))) (.fork (.fork (leaf 107211712913411) (leaf 62128917192783)) (.fork (leaf 50796579) (leaf 131403384938543))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC false 21 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 822053844696854088489839919116)) (leaf 1005271996146377638875499642902)) (.fork (leaf 53795217) (leaf 54483429))) (.fork (.fork (.fork (leaf 4588005) (leaf 112705378295877)) (leaf 4309293)) (.fork (leaf 130) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 119311441272983)) (leaf 95115071070253)) (.fork (leaf 439213826761) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 44964896879) (leaf 65424633258007)) (.fork (leaf 35736342732817) (leaf 95110776004621))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 48319692832)) (leaf 4342043)) (.fork (leaf 14844279480323) (leaf 136904298930389))) (.fork (.fork (leaf 53926305) (leaf 1124119076506712518494186946630)) (.fork (leaf 35737953558581) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 1228113899115955198962762645616)) (leaf 4473301)) (.fork (leaf 4538777) (leaf 128105521160329))) (.fork (.fork (leaf 47834058006599) (leaf 4440451)) (.fork (leaf 54876693) (leaf 61027123585067))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (missingC h 15 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 51675545682)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4391295) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 54696447) (leaf 53975463)) (leaf 4522465)) (.fork (leaf 56908557) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 443777786579)) (leaf 56892171)) (.fork (leaf 53332690018391) (leaf 53188935))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 172)) (.fork (leaf 51138609226) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 69826975031351)) (leaf 51944013910)) (.fork (leaf 140204578660475) (leaf 139105066262651))) (.fork (.fork (leaf 48934106603593) (leaf 5218911)) (.fork (leaf 473846227747) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 1158785629363652716749034913876)) (leaf 671)) (.fork (leaf 110511187435657) (leaf 472235418401))) (.fork (.fork (leaf 4489697) (leaf 140202699579551)) (.fork (leaf 4506061) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 36 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4538831)) (leaf 4530727)) (.fork (leaf 575) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 57285435) (leaf 50042823)) (leaf 24740957888517)) (.fork (leaf 6425) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 57629541)) (leaf 4358453)) (.fork (leaf 4456905) (leaf 4456911))) (.fork (.fork (leaf 55614063) (leaf 698225385127853240133640929290)) (.fork (leaf 124801482793059) (leaf 134702859460661))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 48934106112023)) (leaf 58383297)) (.fork (leaf 131403384741935) (leaf 4342033))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 440690401997)) (.fork (leaf 4243763) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 42817151055) (leaf 132507057823917)) (leaf 53582199)) (.fork (leaf 96218744217647) (leaf 452637237995))) (.fork (.fork (leaf 105014032031895) (leaf 103915459813421)) (.fork (leaf 57731273482279) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC false 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(limitC h false),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 72019286745091)) (leaf 70926620958785)) (.fork (leaf 1242966761957119472988094644342) (leaf 4555183))) (.fork (.fork (.fork (leaf 4243787) (leaf 871577492225609516479219892256)) (leaf 463241732871)) (.fork (leaf 99517816021045) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 1208304440598833875863278780520)) (leaf 134705544077493)) (.fork (leaf 136905775308983) (leaf 24740957921293))) (.fork (.fork (leaf 40132468775) (leaf 990414902064898750246649135120)) (.fork (leaf 58384647) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 44535522664463)) (leaf 4522491)) (.fork (leaf 1247920940039705221736103870584) (leaf 55530236715013))) (.fork (.fork (leaf 54352341) (leaf 4243739)) (.fork (leaf 665) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 47961801) (leaf 137997098901595)) (leaf 132506789159081)) (.fork (leaf 52212482138) (leaf 4538829))) (.fork (.fork (leaf 56548065) (leaf 4235779)) (.fork (leaf 4456887) (leaf 57730333745221))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 6 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4424089)) (leaf 35737953542169)) (.fork (leaf 136905641205941) (leaf 4522487))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4407779)) (leaf 56630151028807)) (.fork (leaf 4506001) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 140202699514015)) (leaf 49930502200)) (.fork (leaf 99509359501333) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 139105067245789) (leaf 467805692693)) (.fork (leaf 68726792233005) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1247920940039705221737177874552)) (leaf 1188499817268446144018875940960)) (.fork (leaf 53330676293663) (leaf 62129856700463))) (.fork (.fork (leaf 52228882915343) (leaf 4555191)) (.fork (leaf 397601252055) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 99517815234611)) (leaf 1084509830362490931463398277174)) (.fork (leaf 931005867408065628105368862776) (leaf 4473299))) (.fork (.fork (leaf 53205321) (leaf 46732801155093)) (.fork (leaf 98) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC false 9 18 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 625)) (leaf 4440573)) (.fork (leaf 457201197817) (leaf 4227345))) (.fork (.fork (.fork (leaf 4325757) (leaf 4243805)) (leaf 831958574674898568059919368264)) (.fork (leaf 935920755438411884356153589818) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4268551)) (leaf 1049843277800734667185996464168)) (.fork (leaf 693292364427837485998026178580) (leaf 87421577519247))) (.fork (.fork (leaf 136905372803241) (leaf 452771472107)) (.fork (leaf 69825364418591) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4563499)) (leaf 53330676293649)) (.fork (leaf 411561599739) (leaf 70925010083873))) (.fork (.fork (leaf 50976825) (leaf 62128917192781)) (.fork (leaf 66527500755017) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 4538845)) (leaf 473980461859)) (.fork (leaf 4407711) (leaf 99513654517813))) (.fork (.fork (leaf 130303739125805) (leaf 69827109511255)) (.fork (leaf 99509627953173) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(incC false 18 36 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 140204578889967)) (leaf 425253479199)) (.fork (leaf 140203907735727) (leaf 35738221977645))) (.fork (.fork (leaf 62125695672337) (leaf 35736342700049)) (.fork (leaf 4432411) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 4506057)) (leaf 112707257376845)) (.fork (leaf 47111585806) (leaf 125906229502117))) (.fork (.fork (leaf 52232238784587) (leaf 44532435656717)) (.fork (leaf 70926621122649) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 5021876)) (leaf 70927023743073)) (.fork (leaf 51353703) (leaf 95119232573485))) (.fork (.fork (leaf 122) (leaf 68725718491165)) (.fork (leaf 69826572574767) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 54499815)) (leaf 4358451)) (.fork (leaf 16079734143533146123) (leaf 112706183602245))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 66528037642343)) (.fork (leaf 40669405231) (leaf 61029808201775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC false 24 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 87421577420827)) (leaf 911196408632676376074215096368)) (.fork (leaf 461496689413) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1262776220732490710621275799678)) (leaf 4227357)) (.fork (leaf 458543538941) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4260209)) (leaf 55958169)) (.fork (leaf 4325729) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 95111044505613) (leaf 4538755)) (.fork (leaf 4309265) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4342041)) (leaf 45631544647683)) (.fork (leaf 48051224604) (leaf 39192829977))) (.fork (.fork (leaf 4309357) (leaf 57269049)) (.fork (leaf 4506055) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 29139004465157)) (leaf 4489727)) (.fork (leaf 58384693) (leaf 55810695))) (.fork (.fork (leaf 123709622493337) (leaf 96217938927759)) (.fork (leaf 58186665) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 48338679)) (leaf 53554823278)) (.fork (leaf 4571529) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 52631811)) (leaf 4407803)) (.fork (leaf 58384761) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 66528037642313)) (leaf 841863303177095435342177665044)) (.fork (leaf 128106594902153) (leaf 4587991))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 5021748)) (.fork (leaf 434515632827) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 56875785)) (leaf 123709622509769)) (.fork (leaf 50601672770) (leaf 470624609051))) (.fork (.fork (leaf 94018647187587) (leaf 70927023808625)) (.fork (leaf 635) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 66528305913909)) (leaf 34637770743823)) (.fork (leaf 18143888236565) (leaf 54893079))) (.fork (.fork (leaf 51407077454) (leaf 136903761928345)) (.fork (leaf 46732801122309) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC false 8 2 (by decide))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4342039)) (leaf 443509318355)) (.fork (leaf 131403384971431) (leaf 51714195))) (.fork (.fork (.fork (leaf 4563499) (leaf 980510172086854270676569718796)) (leaf 792339655980340863884071403552)) (.fork (leaf 101716972740661) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 113810124972175)) (leaf 47601309)) (.fork (leaf 4235779) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4407791) (leaf 58384727)) (.fork (leaf 4210967) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 85221748859011)) (leaf 4309351)) (.fork (leaf 44) (leaf 451160662759))) (.fork (.fork (leaf 476933612333) (leaf 673482905652448238364382052360)) (.fork (leaf 56628003266567) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 130304812884013)) (leaf 871577492225609516479488393296)) (.fork (leaf 631) (leaf 139104933028021))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 43085619283)) (.fork (leaf 53778831) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 2163392811492445440261135065858036871672676356)) (leaf 1138976170883411369896697167948)) (.fork (leaf 68725718556701) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 140204577906811)) (leaf 55433817)) (.fork (leaf 138003407855771) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 4440525)) (leaf 599)) (.fork (leaf 4374813) (leaf 54319569))) (.fork (.fork (leaf 4587973) (leaf 4456919)) (.fork (leaf 139100905971885) (leaf 55237185))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 68727732084829)) (leaf 4407799)) (.fork (leaf 4374789) (leaf 463107498759))) (.fork (.fork (leaf 48453926946) (leaf 85221614641283)) (.fork (leaf 4374791) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 62129856897071)) (leaf 970605442699177659059233914888)) (.fork (leaf 58399683) (leaf 116008879808643))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 58384695)) (.fork (leaf 124808194449539) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 16 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 4538849)) (leaf 4588031)) (.fork (leaf 44535388905489) (leaf 4276487))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 458677773053)) (leaf 87421577486363)) (.fork (leaf 53959077) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 812149115899509319876720754696)) (leaf 53942691)) (.fork (leaf 44535523123217) (leaf 55417431))) (.fork (.fork (leaf 134702591025205) (leaf 127008828055651)) (.fork (leaf 54532587) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 457335431929)) (leaf 58384685)) (.fork (leaf 4243795) (leaf 48990863402))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 51533949)) (.fork (leaf 871577492225609516479488393248) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 54843921)) (leaf 85218258313243)) (.fork (leaf 70927023825015) (leaf 29140078338053))) (.fork (.fork (leaf 130307497500845) (leaf 4522493)) (.fork (leaf 457066963705) (leaf 70926621089889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(monoC false 25 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4555241)) (leaf 639)) (.fork (leaf 827006209980988204657079271438) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 42145980485) (leaf 55531042086981)) (leaf 4211047)) (.fork (leaf 4243835) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 66524279119897)) (leaf 61029942616163)) (.fork (leaf 53332555767837) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4424109) (leaf 4227441)) (.fork (leaf 66526426767385) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 55040553)) (leaf 673482905652376172523805573128)) (.fork (leaf 53008689) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4571523) (leaf 55827081)) (.fork (leaf 68727329169461) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4276569)) (leaf 25839664226311)) (.fork (leaf 1188499817268455153417153937504) (leaf 4243797))) (.fork (.fork (leaf 623) (leaf 56711925)) (.fork (leaf 58384717) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(endC h 37 true (by decide)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 42334217674757)) (leaf 4555181)) (.fork (leaf 132506789404841) (leaf 56498907))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 103916265447477)) (leaf 49682331)) (.fork (leaf 55073325) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 58039191)) (leaf 4456953)) (.fork (leaf 4211071) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 57729796874309) (leaf 117110136316053)) (.fork (leaf 4522421) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 99509359386645)) (leaf 436126442177)) (.fork (leaf 70926889607261) (leaf 58384765))) (.fork (.fork (leaf 70927023808577) (leaf 4506063)) (.fork (leaf 69827243729007) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 633)) (leaf 53331750412365)) (.fork (leaf 1228113899115946189564484649072) (leaf 38521659407))) (.fork (.fork (leaf 58384665) (leaf 4424141)) (.fork (leaf 68725718556749) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC false 15 7 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 58219437)) (leaf 955748349207967563039883952259)) (.fork (leaf 1134023806189555049689116655690) (leaf 44025258081))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4473257)) (leaf 435857973953)) (.fork (leaf 48934106505241) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4465183)) (leaf 911196409186092209084383756336)) (.fork (leaf 29138736029701) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 53565813) (leaf 460288582399)) (.fork (leaf 4407759) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4440501)) (leaf 96214716899343)) (.fork (leaf 4407767) (leaf 58384657))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 472369652513)) (.fork (leaf 1129071441495703231432567619656) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1188490447982663666200514658400)) (leaf 67626341195803)) (.fork (leaf 70926621089897) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4210971) (leaf 4440517)) (.fork (leaf 134702322458677) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 127008827564131)) (leaf 4309253)) (.fork (leaf 70927023349823) (leaf 4243789))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 85218258296859)) (leaf 69826438291503)) (.fork (leaf 655) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 62125695688749)) (leaf 653)) (.fork (leaf 443643552467) (leaf 4440549))) (.fork (.fork (leaf 49796268086) (leaf 47415999)) (.fork (leaf 792339658304644129070137081888) (leaf 52451565))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 48933166964805)) (leaf 4260161)) (.fork (leaf 990414902064898750246514917392) (leaf 466194883345))) (.fork (.fork (leaf 56367819) (leaf 35737416605713)) (.fork (leaf 458812007165) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4374849)) (leaf 70926889394241)) (.fork (leaf 4588027) (leaf 43354087511))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 124805778268291)) (.fork (leaf 54494462076) (leaf 4522495))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC false 3 6 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 62126769446957)) (leaf 1084509830362490931464203714614)) (.fork (leaf 55528894341157) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 55450203) (leaf 56924943)) (leaf 4268551)) (.fork (leaf 4555177) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 43433863536647)) (leaf 47832446984199)) (.fork (leaf 69827109511271) (leaf 120406925860891))) (.fork (.fork (leaf 49108821) (leaf 139103053717709)) (.fork (leaf 4309361) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 46734412161093)) (leaf 4473241)) (.fork (leaf 1079557465668652625655670014100) (leaf 89619526868995))) (.fork (.fork (leaf 400822870753) (leaf 15976151900248694787)) (.fork (leaf 123710025162959) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 4489631)) (leaf 118209782210711)) (.fork (leaf 53331750035473) (leaf 58384719))) (.fork (.fork (leaf 4473317) (leaf 4473289)) (.fork (leaf 1247920940039705215139034103928) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 43435608825863)) (leaf 53331750412361)) (.fork (leaf 4276505) (leaf 4276553))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 30239724199943)) (leaf 54680061)) (.fork (leaf 30238247673863) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 53331750412305)) (leaf 42336097181701)) (.fork (leaf 4489725) (leaf 53328528777233))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 742796666782183246296282071052)) (.fork (leaf 55401045) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 139104664461493)) (leaf 131407277777123)) (.fork (leaf 95115071037453) (leaf 4522489))) (.fork (.fork (leaf 140204578889951) (leaf 113811198828687)) (.fork (leaf 1059748007188411278803332268172) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 62129454243913)) (leaf 4505997)) (.fork (leaf 437334549187) (leaf 4440499))) (.fork (.fork (leaf 54663675) (leaf 4424073)) (.fork (leaf 827006209981051255601953816590) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 53331750395921)) (leaf 53332555767885)) (.fork (leaf 1168683104938148213610415063128) (leaf 55990941))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 841863304062557166928214392852)) (leaf 41877512257)) (.fork (leaf 1223161534459014884902752075886) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 53332555702301)) (leaf 123709890928845)) (.fork (leaf 120406926319643) (leaf 403910255337))) (.fork (.fork (leaf 42682916941) (leaf 62129722466349)) (.fork (leaf 5014110) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 394513867473) (leaf 125908377215173)) (leaf 105015105904687)) (.fork (leaf 66526426865689) (leaf 734096635537178628))) (.fork (.fork (leaf 450892194535) (leaf 827006209390692394298373619726)) (.fork (leaf 123709622493385) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 56515293)) (leaf 4456945)) (.fork (leaf 70927023611969) (leaf 134702322327605))) (.fork (.fork (leaf 123709622509781) (leaf 1158778375661147563935220793428)) (.fork (leaf 44535388905541) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC false 13 27 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 7 15 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4440571)) (leaf 56171187)) (.fork (leaf 100617059377319) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 657)) (leaf 125909315919971)) (.fork (leaf 861672762837928402911926845516) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1010224360840251973481320742936)) (leaf 99513654485013)) (.fork (leaf 124805644050563) (leaf 41743278143))) (.fork (.fork (leaf 138003407790235) (leaf 55024167)) (.fork (leaf 72019286728707) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4571575)) (leaf 4358525)) (.fork (leaf 1049843277800734667185862017064) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4587983) (leaf 812149115899509319876720771140)) (.fork (leaf 35738356211759) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 836910939368709853920291733522)) (leaf 56138415)) (.fork (leaf 118208171548823) (leaf 66528440148023))) (.fork (.fork (leaf 4374801) (leaf 693292364427729395758477246472)) (.fork (leaf 645) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 461630923525)) (leaf 140202833862815)) (.fork (leaf 57662313) (leaf 478410187567))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4456849)) (leaf 4506085)) (.fork (leaf 101716973494325) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4456841)) (leaf 4571537)) (.fork (leaf 136904298930329) (leaf 56335047))) (.fork (.fork (leaf 96210421899303) (leaf 66526963769417)) (.fork (leaf 812149115899509316028228730888) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 58384737)) (leaf 931005867666333555936184696888)) (.fork (leaf 911196409186092210184164016208) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4440523) (leaf 43488321625)) (.fork (leaf 1228113899115955198964373258352) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 414648984323) (leaf 119311441666201)) (leaf 31339772813337)) (.fork (leaf 62127843385361) (leaf 70926889607277))) (.fork (.fork (leaf 53330676293661) (leaf 47245819920)) (.fork (leaf 4440531) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 1178586625400023222798062420060)) (leaf 4587989)) (.fork (leaf 4522423) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 50419701) (leaf 585)) (leaf 58384669)) (.fork (leaf 4497955) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4555261)) (leaf 58384743)) (.fork (leaf 53823291506) (leaf 57252663))) (.fork (.fork (leaf 119307280507017) (leaf 14844413698051)) (.fork (leaf 615) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 52271319)) (leaf 822024830477183337389646970892)) (.fork (leaf 117111747322053) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 43756789853) (leaf 476799378221)) (.fork (leaf 52883652708) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 4571533) (leaf 110512261243017)) (leaf 4440493)) (.fork (leaf 4506031) (leaf 4505987))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 399212061403)) (.fork (leaf 52229017165851) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC false 10 20 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 96211495673871)) (leaf 4325661)) (.fork (leaf 464852542219) (leaf 57826173))) (.fork (.fork (leaf 4325659) (leaf 4391281)) (.fork (leaf 1163737994057491022556762914902) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 120406926254107)) (leaf 96218475782191)) (.fork (leaf 4325697) (leaf 4260121))) (.fork (.fork (leaf 4424177) (leaf 4342113)) (.fork (leaf 53331750395977) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53025075)) (leaf 85214231765019)) (.fork (leaf 68727060930605) (leaf 4243757))) (.fork (.fork (leaf 4571561) (leaf 38655893521)) (.fork (leaf 132507057627309) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 470893077275) (leaf 931005867666333557036501762104)) (leaf 136903762026697)) (.fork (leaf 132506789388457) (leaf 467671458581))) (.fork (.fork (leaf 4473321) (leaf 42414448713)) (.fork (leaf 139103322218701) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ca60b48a7a964f215c53d4b258af229ea591c22d14f52c863698a7a963f18842944b1d94f60ecc2ca4b1b89a229ea58cc1a114f52c5e1a48a7a962b0c1453d4b138efa29ea588c48514f52c3e1338a7a961b29ec37b8a7c961729ec1fd8a7c961329ec3da8a7c960f29ec0c58a7c960b29ec1978a7c960729ec48d8a7c960329ec3208a7c95ff29ec1868a7c95fb29ec35e859495f729ec1e0859495f318840344af78b3629ea57ac62112252bce31084f295e3188421d832495df0dac53e4aed807e29f2575c8e314f92ba616c8a7c95cf29f40178252934b269453e4ae594fa18f41294ae3915629f2570c72914f92b7e2168a7c95bb13bc53e4adb86ca29f256cca7b0c8a29f256bca7b062629f256ac78314f92b4e53e848f14f52b4653e885b14f52b3e53e86dd14f52b3653d83dd14f92b2e53e80a114f52b2653e88b914f52b1e53e82ad14f52b1653e88ed14f52b0e53e822704a52b0653e86cb04a52afe53e824114f52af61f18a7c957702ac53e4ab9918629f255bc5ed14f92ad615d8a7c95671cdc53e4ab18c420652557c5d10906133c35782030fa204843bd87f707960192556ca8501f12aae3918262955329ec3a983490f2616e40088aa7863e119a539ca7309ba0a7a551c70714fa26944d08a7e94f32a2c24588b1012e13d44708a78954b1fa42f58495154213e41ec8aa514e628f454082cd07c20a7c18a84dd045e03fc09a8aa2954b0a441aa829e954716b454c4aa1947a150c54d4a9f84421b1c5168a310f912a762a18a3f15371bfc54cc9af06bd2a065378901139a272c10881530c5e29d254bc973152e25bc5408242952f280c4624a9594d61eec4ba897300a20e144048445118a1be41b4882107452a0618586c909ea238450281ed128524fe42c857f048d250e43f8943127a24fc404844500e210024a1ca6b0f76032437c80711012250c2224a9395162a4c24588b109ea025c5404a939516122c04b896d04852a462ec8a8b83762a3e3aa81ed10fe2a34547893f12862a2a547ca8f04d61a543aa82d703da231403889e508892a3e06484010f7629ac49e8808951b25044a28a8b94d62024544c6f90f752a1e148835507b12a161e9830b01c21acc47e8517016221ac06187ae95070e8c2224a8194f22814470844503da01c253fc1ef00a529ee43e8a7a94fb168c53dc6b1076d29e6501824312d6231253bc3c713921b0253ac3c714ae1b02539c89b14e320ec537c90105e529b6052885f0f0e0cd44914a6b8c421442534c7710941299e0ab84a094cb20f42504a6389c21282530c1ad0941297e1ac84a094bb077c2504a5b894209540be4a5989421e8c0be4a5789420ca40be4a558a121652529c1cb0b2929463388594949f0dfc2ca4a4d80921652525c8f50b29292622b86e8948f02fc3744a458c9e1ba2521c6e90b160fb2520c6e9048a0fb251fc6e9015e0fb251ec6e911920fb251dc6e90e760fb251cc4a1031e02e251bc4a1066602e251ac4a1002a02e2519c4a1124202e2518c6e90de20c92517c6e907e60c92516c6e901760c92515c6e90f560c92514c3570b29289e2ca803104a528962ca88d304a5288e2ca85f504a528862ca82c504a5287e2ca81dd04a528762ca867d04a5286e19280870dd1286619288990dd1285e19285c70dd12856192828f0dd1284e23080b89423150405c4a0f83ea02e2506c69d0171282e05c88bf0f3d282605c82b70f3d281e05c84410f3d281605c88030f3d280e05c850b0f3d280605c86f3064927fe05c83f9064927f605c80c1064927ee05c87b1064927e6184859493ef0c9424480b893eb0c940b180b893e70c9442980b893e30c942b980b893df0c94083800093db0c943fc800093d70c94280800093d30c940e2800093cf0c94333800093cb0c941bc800093c70d6c0be49e18bf205f24efc2cb02f92776030817c93b721cc0be49d984b605f24ebc6ef02f927561f8817c93a705f449984a093a305f432a84a0939f0c740be49cd82fa092425049cb82fa233425049c982fa1cfc25049c7875a094a4e2c07b04a5270e2db8252938309fc12949bf90f20fb24dec26107d926ee1fa83ec93731eb41f649b789560fb24dac17107d926ce1f688070dd126c61f6850f0dd126be1f683b50dd126b60be81010f3d26ae0be87f50f3d26a60be84fb0f3d269e0be81c10f3d26964888252934704f412949a1904e094a4cfc54704a526764438252933716c4129499984f2094a4cbc25300ba16524cac59704a5264e12982570b29264612987a50b29263e12984a50b29263612981830b29262e12989310b2926260b6879e930f16143cf498587be1e7a4c1c6690f3d2606478879e92ff18543cf497d85c61e7a4bdc79f0d4e02e24bcc79f00f202e24bbc5b50f3d25d63cf8709017125ce3cf80d7017125c63cf84cb017125be3cf8907017125b63cf82f9017125ae3cf8775017125a63cf847f0171259e3cf8443000125963cf810f0001258e3cf88050001258612982d10b29257e094825292bb206c129495b8a6a094a4acc1e904a5255e346825292ab0e641294953800201ac3cf49518002167c3cf494f800209943cf494d826e00024a5c6a10001252600087df0649251e000874106492516000880d0649250e000852106492506000838f064924fe000805b064924f600088710649) (q (ReplayFast.packedGroup 6 0x27243608a5d16c6148c10882b1052206ac1aa8a290daa30ca644c96d1902038435988fd0a2e02c443580c30f5d2a862a18405062a02a40e68147050200a42b587eb0e461b0c13186371542321e20784950aa217ac1c04c85819210043dd8809127a29aa5b3cb67190731445b44a9b93de28fc54c8263062a03cc3618637081e15441c085eb07c212541668b0b153529d634c8382950310644d389ab139627345408a750b9209440478aeb03012f165e2855899030c2c364824298ff27041a080ca98fb28bc5158a550b4e1caa5b5ca8116d60a7a63dc1b50a6531e65d0817294ef015c567876894df296c52c821114de2d8c53b4bbd81862ef25d8cbb10f5d31de21a832c98eb255c2d4876498e72cbc50b8a150b1a31c65b9879a98df1d4c5464c6d809e1e342a24a7f934a2cf44cc8ae1081a29fa635c3e7160e21b2632cb3d15ca3192634c6b90805319e5ad8a4f047a2392632c7bd15be144a631cafb0f362dcc49f4c6198ae2dd449f4c5f966603c262ecb4b146228ac5e488fb17df2fbc0d84c5b965e266c275814898b308442e44c57945628b40e44c55856224b45224c53829a22525ebc31f0f312aae1668bdd039a051c14080290ad61fac55586c3154a2f5a628ca57150f0f1c543829e989f1a6415f4bab97561e62626cb8703a92c2e3f484f916160f6261bcb39186d312e36180f298930cf40494b0b94b62c2c4e486c1053e2d8c623c35504220a42622caef126d310e20c83c30abe1dbc53b4c418e5e223a61fca650a8930f635780d898770a4c00489ce98731f0424a4c378e9a1c9a61aca2b145a19aa611c589184530ce5278720986330741ec84f90fd12a6651f8bb7153130be5a58936984728ac5168a2f1836308c20a4c2d95421252615cb5d0d7530a62a8870b03c52fa65f487e8984f1ebc37a8498984b023c1e38a6f0b91308e5bf85da98432a7424a4c1f88321b043b783c2983b11d4108829106aa0a7a605c4051816150a604cb670a86101418a85eb07c2125416687c118121a7a60dc433144e03ea5d8c4b1176129e60bb8a7897b72f6c00e4a7394e615ea5eecbdd047d2ede5db85ac97cb179c18f81d4980f2d9c2a18405132e084414884950c8e2a6c6038035116a0a7c48c835508321b542af8721078e0bfc58e83ff164e2f9253ac47514e9306645a8919053d301e3e08c070d3d305e05a8003086a195a60ac263182713a43454b97963a295459487e3172e0a5c608c31f09c9303e21a8002981b0eec19e838898170a7c3f4835517d1302652c83c7053e1fa42af86630832246445a4c078cc61fa2602c77b0795300e0538c0182260c9a51bcb49146d2ffe1fe8555036d2ff618f85e697f7106453ac3c30abe1dbc53a4bf9968a19ba5fbc31f11112c2658e8b9109ee22ec1a884df083a1f8c5848af593e22bd25b3cb67053d2fd65b3829e97e71b543904b0b96160a7a5f8c469081d2fbe38c8678979f18dc5e74bed847222f25f5c6630d3d2fa61ec84f897332e644354be7963a1f8a5f2c7e305b6107438c84f6951b2bec5464be396ee19625f0c38917bf0cf413d4a7d967229f253dc8c111ed29f61d0869114fa040c53d4bdd924e2f6e1388bb7826a2edc539822e97b318dc3614bc7978e15625ebc63707022f562a8840e97a72eac2f34bd195361e3c01a4bcf843a0192538c35514e2023a5e6c85d0e592f2e24886189793235458685f6978f01543d781150dea12641f24bc587ca045402a4bc3867a04e2585ca59078e2a1e3f48a6f150e13e251bca01146228dc0c24b0996122c2c5144bc1819e218a5dfcaa703a92ef64358bbb8d6602c428b88fc97731bfc24a4bb781fe1fa25dac39504ba24d25d9cb5b08052ec62c78a799196075c31283b914f12ebe3e8877a975b12440bf4bab863e1fca5d4c43501f92e9e57d817a974b1ebc0c386f50f292e865d0893d1012100454984130d6623f428b80b110d6030c3d74ba393a20e424c7c7bf131e09ba5d0ca6b0f76032454984130d6623f428b80b110d6030c3d74b9f952223125cec6b30f5e23f4061851710d602c25cdc4f50d92090a5ccc0c30f5d2dce5b9893a972f2d2c12f87f715ee046a5c6c327171a05d25cacb870fe52e4e4cf8b2f074a08125c8cb5b0b122392546cb170f352a0e4a38a8315192e3e4f48942971b21740c44b7d93f22e245be8868971727e45c48b7d048d2e264fc8a5507fe1caa5c3c31f12752e164fc8a2f145621a45be87f097071c644594b8181fa10d428a4b7f867a0eea5bec8b30e3224ba5bdc491095d2de615a8b778e3206c25bac5e716e70c7c0084b71916213d2548c8e103d929e626c8a790fae05945484a7994f205cc0f68b6f93ce250a54dc54315352db61e3829f14de2dae148835496d32d8c3604b6784220a441aa83d909f21fa25b2c4190abe0f1a5b1c9010c5d29be537815294e329c40444a8b812e2a2a547c7ef151d2d86310883296bf17041424b5d8e1a10425adc0db0fa52d6626a81a496af0d340164b55921e18ea5a9c3070efd2d46243815e969f21442b74b4d84421b1a5a5c3cf01292d2645485d2968f10ac07a4b4586c600ea5a1c8db0bfd2d06169874e967f11640954b3d903a14da59dc1eb0d1d2ce61cf806e966f031c3db4b3589660632599c91f0c852cc61888780965f21642bf4b2d846a1b6a595c48d14f5) (ReplayFast.packedGroup 6 0x354e25486611aa53806254816b15e137fe25482229bfb12a44274dfb895223a26fcc33d004233826fbc33d0a4629726fac33d05ba354a6f9c33d08e537c619e81929bdf0cf40b04ded867a21826f5c33d079133c62e6829b19e137a62e6852b1a5d25de2e681fb12ed379e2e687fe9bcb17341c94de38b9a13126f0c5270656273a6efc52700262b526eec5270a9a25da6edc52703c22e8a6ecc5270ff62b9a6ebc5270f862ac26eac5271239374e29386ea9ba3149c1254dcf8a4e181a6e6c5270219372e37082250549372637083d30861371e37088b1151d326e46285ef06d204ba642c8c50bde326c6424dc58e32203c52e4a458e32003c5224dc38e3221ec5874dc18e32137c5144dbf8e3217945784dbd8e321d426ddc71907dd36e638c816e9b6f1c642fd4db5842a33c26d9c747174536c608e8ba29b5f196c5d14dad893e34ba6d5c2c315a936a622589949b4f04245734da5887e2b9a6d1c73315cd36862818ae69b3f147c5734d9d827e25da6cdc46512ed36661c6875a9b2f01645584d95898633826c9c40b19c136463e38ce09b1f046452e4d8d858e29726c5c44d14b936261cd8b0e9b0f1f845144d8586e2354a6c1c8e71aa536060218d529aff160c5784d7d8ef602426bdc0e1061535e61e980f89aef05741e24d758166146a544c45b15112d1e4108a8987462a22630cb4318c12df65978b7c97172cbc5c54c5d96aa3172620cb3318812e165978b8499972bac6654ca996be32a263acb2f18e931fe5ad8c7e98472d1c6114c45969631125a6cb4d0e2d35ce5a580049ae32d6c4724d6f96b618226b6cb5b06dd35ae5aa82ea9ad32d1c1444d67968e10526b2cb470e21358e5a387d89ac32ccc4504d5f969e08da6aecb2f10d1356e597858c9ab32cbc3c94d57932e20026aacb4f0275354e4bc87589aa32cbc3b24b39967213b26a7cb330e3d35365af846e9a972d2c3a24d499696046a6a3cb4b059135165aa86229a872d543b34d4196660ec269fcb5508d934f65aa88fa9a772d3419f4d3996860dea69bcb43039134d659985b89a672d0c2824d3196be23fa697c9b30d0534b650d809c9a572ce40964d2996be1642693cb5f016934965a785809a472d544864d21966603c268fcb33053934765aa81a29a372d542694d1996aa0d2a68bcb5f05d934565af86269a272d0c03e4d1196860eba687cb43111534365a181fc9a172d1c1eb4d0996b6032a683cb5b097534165aa86389a072d540154d01965e081267fcb430a9d33f65a186aa99f72d6c37d4cf9965e20c267bcb2f08d533d6597855299e72cbc0a44cf193a61c72677cb470aed33b65a3822a99d72d1c3684ce995fa019a673cb430cd533965ad804099c72cbc0ba4ce193a6240a664cae51991337e5198b51103d321e59e8c8695cf26940e34a8196962a0261acb431869315e5a18c56951b2cdc5464aa3967a2a8a5e4cb4b179131ae5af8c6a993f2ccc64f4af993f62be2558cac115612e8e5738ba294ef2d7c53b4c8d9666323266ecb4b0f422b4c251498f96b6263a656ccad0709336e5a589a713560c6455e84a299b32d6c16d4cd7968e229c40b81a90aed33565978a2f1456170c5be4cd3824220bc3e84cd1886a156a667c9c310ce1ae41d44ccd96661634008832d063e10d42338515111e28443b34ccb9696219c204893699932cf402982070a252fd657b8bf499032a0c27a89ef19020a1c0b94cc7948230aa662cb390e4d330e59c842699832cbc13a858c953b293c3f84a9995320c542f583e1092a0b345858a9c997f0c7c3624cbd868e0872632c7d51332319265dc4550fa219cc3574cb995e20cf43984cb7968e038a642c26b1909314e371873d0716314a65ac02915230a04537c147181707345eecbdd01520c54605829114de1014548854299670c541f04cb18c36252603f8aab899e2a862418bb18ba2304e6098397176129ae0938a6b15422d9c5554a9196ce0b32535cb0b1541304e01c868b06c2304a5d0cba10d1613a44f6826297432e844f58172982731e413149e993d2304c53549e993d2098a535cba113ce05ca544ca8914d532266578c8909e932be6578a911292250a657c947195a231263cc9ef18f132b66568caf017220a41924caf995e1e7c3bb80b8995f00044228324995b32b465780010ace0c92657c79f05fa02e2656c0b9028a0c92655cb5f04992a0e5c781ed13da27a430288e110422a0c4624a93990a2a4c4f7841302e532a6575827708dd329e5ab888c991728bc5158c8a97eb2d2c5188a2b020a2c943a24c71966e2bec5978c710f252a164f3894303da27ac46288e1142e2a142188a8d0dc12d8e2ce831a96cf27344e58b6695172a2c1214c9396660802643cae501ba26640e949b996be11bc4dc8626989f2664572877306fa1bec0e98c4f074d2a6e4f78263153603cc4e589cd0d86321c54e8c930d822d8c5fa4c87990e18da652ca17142a067458c849c94f3030c53c4ca396be2b4c56688fe99432f340c44c6991ae31a264fc6ad160a223a64ec9ad134e270c24b845e9937238429d4c9982a2270c0f94c97913a19fc4ca4c958e9a0ec2649cc5115392ef639a88f6952f2a5c3d78bbd01c1324635787d094e329c414f4baf81221abc5d74c8f968e28b45178288991b108456685ce98df2cdc6374c8b949e1caa619c29f13a2))) (q (ReplayFast.packedGroup 6 0x2eec4ab896b155a3bbc6448ab9168e13ac6a84ef79bb23bdc4ab896b19222fa44ee8e6316a2285c31582ef1da63a1c6028ef912963722731ce63136a354471c8efa9def3544275871b1dee19da77fcb99177635ec5cd4efd9dfa2e645dd8eef1d062b2c5668bbb1dde3a946bd8b9b12ae2b9407680dd107e354433a88f91c0e37644ee8de09dfb3a047778b9917753bee2758b469df31cbc58b88df1cea2eb460784490ec634f45088c40929738c456f8d611aa234844a587971c7219da77bcac1192d3bd650b88af0cb23bce73a8e7105462bca6c3cb871b0d3bc67298b9a9ddf35ec1d28b9a9ddb354441f8e809dd72f546be8e45001a334a774c941128a39b2658ca0719613b9e47985fd19f52e8e2be8ba2957b257455e8d96953317ac54c8b6718413b966be8c91070239245ea8cd3185239145e788670352079467e4ee3992230f45d881a918093b866fc83891a853b7e0418d5c9dbb286c50b80e71985310e23a8c429db73b347698ed916ce29ea76cca3f189726bc6254ed79af63b565cc8bba93cb32bc4f28941128a39b2769ca3f0a862ede4d78bb69da331445f4802314e13b3e51f8bc09d9b2ef46588c91152e3b2e6be8bc697832fac5e04ec991a211d47058b6518b2008c5748db29d8f28fc7638bc1935e2f02763cbeb1d3b3a7460c4ec59c8a3b0e4798c689d833abc48a897312de3b0472689e49d83394c4b78a8e9d7f26b44d38ea31c8934764d389a91a3a197468d4ebd935a269c4e1845e9d4f25bc5458a0312e639447528ea6978f06d460a8533178e320275dcbf3188e3ac67588b6c9d7314cc5e34eab978a2f647554eb7970e00442e18d5a93fb27ec4fe8c929d6b27344e58eb398b23094758ca5716d127964f58ea6990b32144f285ef0c0a04ba4f2c9e512853abe5b1870f18a62f14756ca9b1d5714cc6134ea992e625bc54d8b6f0a66326c6138e4b178a1c3c48a4ea7973e2dba752c96f1af62e6a751c13313262092750c7c51acd32064b78c809d3f394c5cd4b6192ea25cc656867703a22d8274ec9cd139611d45fd4c1792e625bc7298a051406250c5cd8b9e999b2d546664b0993a229345844b6180a22d82554cb33155131ce59b8c7298c72cdc6314ca596be2c64590819d182e32925a3c051088a20244628369168d2a260288445101217bc01e8a88992b2ccc5898c949d372b9459e834f0a2531a65ad89c318d12e4e4ab8b92972329345c84be793a2044c44f8be69d332b1444884fd0c1d3a5e56285cd008a183a74acac50a4e0dd43074e9393a21c6420e8be69d231c6436b8d2c9d1f27440758be69d1b27440458be69d1727442e58be69aaf17a46ab4ca995c632a264ec6b912ba32725c6cb37163227e457d8b2f0c061f3c5c6824e972f27442d38b969d132d741064b41968228b410c4bf9935a2fe2743c9a716a20c3a742cb51146614e24b1cb3112c61ea2741cae5167a014a740cae5167a0e1a73fcae5167a074a73ecae5167a144a73dc9fd1662109273cca2d1682159273bcb59066d28d65a98a350ae139d657d8b370f352e9e59b8ba69ce72cdc57d824e9ce32cdc57d849c947328cc5a88692968b28bc5a28a3904752d265a48967119d2bd64b0843509ae2bd2737c9610952037c57a4e6d80a211144048605168d2be655f87190d122be2735c9610e320d4457a4e69957e14c457c4e67966e329258fcb3f14562c7a732c9970d32050c3544e63932e1d843544ce99362044c40c8ce89cc326c421a852f19d1397e4d8831f03ce33a272ec9b10e321a1c6744e5b936204946744e59817a12b431486b69caf002c0d381669cab192c3c885df06d929b6211861314da10f2535c7af030e29ac2ce865294f31ebc53c818696c71ebc5358b6298a7314c0b94e5382e60a1c1854e5182e6104c2454e4f830e1ecc3ca4e4d84861b842ba8430951f090c37086c9151d392e121857501f1311e623829e976f0d7c01a86ff0f1d32ce1af82cd176e32ca625c35f006a2edc3234bb997720d7a5e0cbc106bd25261668455129223040254bdb859a00d45ed83e098170b342028cb294f729ec1664cb199620ae41664aa18242078c550882f01b12aae555820302412fc60908c0b17e129be53785bb03c530f60f18c3d15412a46131868515220d1c6254cb584c6019465a884b01e52f661318bd901e5316662c808e97bb2f7428684549c9319cc22a4cbd8d0a01945488cbc9c8f1a140328c1312160f2a722c685121602425d8cbb106061a12602c065180a304a539c7e90e4229cc27c4beb97d61fa2721c035080a191a720c5870579265634c852513292ac634c8407156138fe34c82c09c7b1a641d34e3b8a32182c3ad4e398a3203445584e378a32076271ac51911d538ce28c86169c63146410b4ce18226034c6704a5d82261d0c52e4a298226106c5144e2f822624e2716c113105538ae089856c9c53044c3064e27886a03a45144af1886a1b7c5784e25886a1e22711c4350685388621a82de9c3f10d41e84e1d886a0f52587c31f00da2c3a70dc31f01462bc270cc31f05e1385e18f81fe9c2b0c7c3c24e13863e1bb2708c31f0049383e05683730eb52b9e05682b315cd383605682731561382e05688c69c1302b40e749cf91221e9c4e74ad5912212d456a4e07912220444ca4ba39122113c5d14e05912207c2701c8910be1) (q (ReplayFast.packedGroup 6 0x3f46177899b185a2fa460e88d10cf6311c4a58fc31d02264c41f8cf897a70d1466c8bd31a653f3e69f83ff14b93f365718d209f9714546a14fc99cfa20fc6a84f5793423d5a7e3c5630c66320a7e2c42f1a853f0e6168be9183a1e7468489b71a0d3f062ab8d669f7f2f4c66c4fbd92b230b45f48c1d0cf6266c7dc8d509f7726847b94fb9933630b46138533036a35f45f48c1d11a22c2c5528381145a28bc596883f0e361c9461485891ace20d45e68d71132e2b9473e8acb1b513ede54189ef178a3bc27dacf5d1a7d3ece2668fb18e5e34e27d7ce4914b7177453b4a59984e14cc0da8d7d192229ec52c8a5b1e413e4658c8f909f5b027c4e08dae9f5711f41a08c829eaf2b7c7ab4fa9940e3b2a7d0c96f184e14cc0da8d7d192229ec52c8fa09f4f15f46284fa595d2353275dcf1317820bdc38384c71d753e8e3018c349f43296c7914f2f9e5e3dba7cfce531b913b2e2f5838118f230f46148eca9a47044470185bf1a4634142d085e118753e760ad8b2114e13d2e5168a2f01063d2a7cdc99915be3a0a54ec9f9145e28ac54e4f99972a35ba7cbc08318513e565598ea510863d3435f4f938cf6266c4ab8d5117d2311c468899b19222ec4426883f187a3a046118f8e9f231f3c6014f8f929629ca611c95712da25ac59684eb184607445a88ab91b3d3e367b488349f1707dc7244f89949e3c027c3cabb0db2367a7c2cf531eda309a7c1cf51122a392a7c0cc29082e2f3a7bfcab31e553df611e8d6c986b1334601cc0318693dee55a895d1e213de60ce8b0e9e8b027c6288f4516d13dde6b78b95161d3dd655b8ea49ee72b846648e8316d2008c6284f71940e3dbe53d8c271edb32442998d7d03693dae5a884b71b3e2aec5554f1993de35e46138f189ed32f346b84f67945a28ac46f8d369ecb2f3c0da4f3191a2267c4ab8f311d053d8e5a884b71b3e2aec6694f6197d230744688c4712d62a0c4f68b8f1af2372464d8ab315be267c4ab8d9f1d0633244ec8c829ebf2fa460e867b16162a941c08a2d145e0bbc1458d5114e630a45968f4a9ebb2e0c33c4d919752039c6c84f3d945e28ac79e4f4d9c0625bc5598adf1bb23a0c66489d9139d3d6e5f48f13178230645e28f4911a23d6c5518a73162e237c7a64f5b95ae2b845388f598f9e237c69c4f5792963a0a7aac4eb03a13d4e5b38b0b14f53d464f78b6318a53d3e53d8c909c5338a441a4f4d899a34e27a5c5891acd33de23e83410f963aca69cca2d1456300c69c498d8cda342267accf5131a33da7a4cf131782307474e8be9184e30b429981b51afa324453d8a5914b6310a7a3c9571a013d164cc8f4381ba3a027a0c57d1e6d3cfe6338e449e7b306c7224f3b87b63ce65778dae9e6b3c4c5e08f3518313cde559895f1b3d3cd67418cc916d2311c5b2819917e53cce4e38dae9e632b346cf4f2f94b629646238b6d1e5b27245b44f2b92be22dc6cf4f29813e367c793c9931b5d3c964cc87d51d013c8e26382f71e432da45b24c03980639ca78fc475098e0bdc5fd4f1d96da29c4590819d1d26126c6934f1b985a2fa426382f71906311a5d7c53314f62ebc0da4f19978a394a78bc9ed171e2a2664d8941128a251c5444c4b947a312a78acaa5070231e45558cd31d973b2c53d4bb78a863c4c51e8bb69e2731e45de8cb119223b2a788c4971b2d2f0651e8bc09a4b26bc5dc4a359ac238c439c4b0f841e39c2730ca5300c63982696cea7177629ac5d28bc50a662a6c60b4a5f940a280c6df4def9d5e24544b9896f140a280c4a18e4d173d3c3662885429e1f2d9c2a14d5780a232b47004aa9963239c2531c67b133636a438d8cf29a57245c6954a478a862fa460e879d149629cc761c99d1d852c3656b8b1314d626646f9c34f1cfd31565138b170ea624fc0088aa713fa2c5c3a98a27127e00445c38e7316f6112470b892f1b7a318c10786510f8a0ce441c84bf142e31546f98b0d148e298c5268d3f055e1cbc6534b0d961a2cbc51c8af700662aa2586cd6b085e3c2a6f9cb17170e39cc5238e15154e37cc5868a571aae06742668f0f193e0b3c7864b0d945e2dfc5168d6714562c5c5c38e7317ae385c5fe8aa7161a291c70b8def144a28845038df714be29346968b0f060237d451a804711de329a586ca471be62c5c64f8d351a6e2c3450382cf1bee30ac5268cab194d315658b8b871ce6291c62a4f0b940e37da787cdf31e1e2bdc1808f0b1a493c3e64988a51e1b28447448d929e1717546fa4d2d958a0c7c1188d2c9e13349c5d58cd89e0f35ec78389e51b9222045cd4f079ca2371c4408a8a9e0b17ac4d78cb317722c2c2a14ce58b123392781c94b14e63c062c48d7092971dcc0cc8c82955f30146488a0714f5304e5578c129dfb27a460a8c891dfa3ba45d08b9f12852e5e1748cc49cc731246624ef78e5e070c6698c049dff168468c4ea595be348277ecc8915ca281c5d08b711dfa234415f84470e72382c23a8c1d14ea37545568b99177635ec7528e511dde32c45f48c2114f63bfc4b5895717263bdc4ab8c911d9e2fa460c8a19165e082c0728151106e301461e8bf31da6398c4e3801b097a2d946ec8b0915761ee45554e639cc606446ec8ad315662aec6ed8dc915562e5c5b24e639cc62d442be8b0916c9398e6ec8ad31576376c5558b650f722c2277bcef71732) (ReplayFast.packedGroup 6 0x29c47e68e53178a309c29981b5179e3f3c6e58ab315c6348277bccd31afa06d42998f19184e3fdc7e78bc503223bdc7298f371b913f3e78b820b1fed3f365418dc915663f327dfc9991ee53f167f98c4b149e3edc6168fc517de3fbc6be81b50a663c6478b89ef185a309c5e28e5317d23074468867b188e3d844cf8ff51ee6082c5388fbf18093f167f98c4b185a2fa46238a2f14563f146168b0b0d9a2e0c5e6867918ce3f3a7e2cc1b07fe2db44e48b6918ce2ea428a8fc49ff3293c5858aa507022fa460e8a2f1456306c3f889611ec53efe1a28fbf1ecd2fbe5f48c1d1f0e257c5858aa5070228c45158f6317de334a7f9cff3169e27bc6168b0b154a0e045ea8ff91c8a06d42998c27178a394c5d88fb718962fa460e88d103b6311c54189991ee629c433282af19a6372455d8ea49fe73fcc6168b0b154a0e045ea8ff91c8a06d42998c270b86312c75c8ff3185a2c2c552838117aa3fe472281b50a66309c5e285c313de394c5d88c4b15063fec5a58c4b1fe63edc61685c317d230744688c4713323dcc5388f0312c23574497818916f636f45e684491a7e28e4526819d19b13fee6698ffb1b9230b45f48c1d11a2311c5498bbb13323dcc56f8a71199239f474d8b6916763fac5d24eb994e626744f78bc51ca62cbc6168be9183a23446238a831ee63d5c5388dc916361d4c6664ff99f6e30b45f48c1d188e3fe4539899d11a23f8c4a58c511d0203745b44ff99ff230b45f48c1d1f6e3e1c62588d116162a941c08c47150627bc4cc8fe31ee631445388b690cca0abc6648cd315be35f475c8dc89ff3312c7db895f185a2fa460e88d1188e26647f18f7318a22db45388b69149a2c846648acd1b3e2d447fc4eb9836a3ae47294fff9afa31ee63d8c269ffb372479b8b5117df34fc5f78bc89ff730b45858a3114562bdc7afcf5f083e11246a58d43165210bc6c64f5f96f61d4c6ad4ff99a7e2f9c4054ff39f6e312c6168b0b154a0e045ea8be9183a19ec4f78a2d145e3fcc7228bb1036a14cc78c8c271e2e3fdc5e2899b1ca63fe44f78c2d16162a941c08bd51fe639140da8533184e2f147298f191e2e266c7e989ef185a2c2c552838117aa3fcc72281b50a66309c5e28e531f6e3c6478b899b12ae2fa460e867b1fee2ec462588d1188e3dcc7b08a711e06334c5fa87e717da33447b38f5f1c8d3fe65398085185203dc2ab8d6516fe0e246a18fd39f6e312c6168be9183a23446238f731fa63d82781cc1d1576367c5a882331a7e2db44058a4d16422f9a7eecf1702a23fda606cc0d1a853fce6168be9183a3edc7c3895f189623445858aa50702311c4cc8ff31fc63f747b98c5116da3c5c5388b6901ca054459080dd199229cc7408acd149a367c5a88e930cf213dc69f8f030cca2a827c3c95f1f0d325664a8d411d130b3c7444ff79e2e266c7fa4ff39f6e30b45858aa507022f545f48c1d0cf626647fa8f190a6606d47228fdd985a2fa460e88d1188e26647b98a711f6e312c7a8891512be3f8c6288b6901ba33247408ad7159a2b7c6cf8dcb16a20abc7c78f1d96da293478e4fe392be26644d288d10afa271c6cf8ad1159a36a40768e7c9feb3d1c78b4fb798963edc6168a8313de3bc45e28c270a6606d45858aa507022f547fa8fe313f230b47ee8ff314e53fd672289f91fde29cc7f9ca8313de3bc45e28c2d17d230744688c471ea224544a58f5713423a0c7268ad715b629ac3a98f59841e318a7f1cc2d1fba29cc54189ef1de22f146138533036a2c2c552838117aa3f445e7899d185a2a0c4f78ef1178a309c29981b517d230744688c471ea224547ab8fe31eb239327f8ca4f1752067466c4fef93f230b458585c319aa357432881891bee3fb65e68c669fbb30b454189ef1de22f146138533036a2fa460e88d1188e3d4448a89991ee629c47ee8c2d17d2266460e88d1188e3dcc5388a8313de3bc45e28f51122a3fb46168be9133230744688c471ee629c458d87531fcd3fb67268adf199239f474d8b6916763fac5354fdd9fba0abc7264feb847a10bc0738ee09fd3289c6b84fe7965e170c6664fe5938630b45f48c1d0f3a26747734fe3938630b45858aa507022f545f48c1d11a2311c4a589a11ee629c421c8bcf1fc31ae47e14fdf8c6636ba7eecb4f1afa30b45858aa507022f545f48c1d04a2234462389991f362b7c7b98cc914e22da4332843918a2334c5e789d9156e31164338c449fb7219c6874d9184ea35727dcca671a853f466168a73133a2c2c552838117aa2fa460e879d1d893ef639782d518c13f667a58083029e2dec6ae4fb798963d4448a8fb71fb23edc7a889151c963c5c4ac8c2d17d2307433d8fbd14e6268c0a88d009fb3392c78b899b1ea224545418c2d17d230744688c471fb2266c6168b0b154a0e045ea8c270a6606d47e88c2d16162a941c08bd5184e14cc0da8e45149e266c5f48c1d11a219ec6238a2f14563dcc53882af1f7230b45858aa507022f5472286cd17062f3433c8f3f1f9d3ee63f889611f7235427e8ca731fa22f3c3978f589fb339347ec8c2d184e14cc0da8b0b154a0e045ea8be9183a23446238adf1ee6332473e8e9b14e22da459d8a6b1b223cfa7eccf5714e53f5e1ff8d8c9b2310bc11e8d909eb330b45f48c1d11a2311c4a58f73161a3d645384fd58f9e34e27e9c2af14e1)))) (q (q (ReplayFast.packedGroup 6 0x3fe46458a7b192235f40da8533184d30d67268adf1d3629ac6138533036a35f46488a7b19163fe43018b1118693c763b18c9e991727344e589a71356281c7ee8cd516ca2da42178c8b096e3c544338cdd169e10246a18eb31fe2145275fc5eb07022f5475f8d7c9a6f28b45158d369e5f2dac7974f739fba266450388d1150627bc5e28e531de2257c7c38f151ee6281c7ee8bc5190229ec6488d7d036a14cc7c38f1513de394c5418fe30b863c744af8bc5190226644688a9317762b7c7cd8cc91d3630ec5d281f91622083c35290051fba180c8008f94a00b400c6ad4f1d9ebe37227b9cbb717d229cc6238f7314e23c742be8f411b3e372455f810517ea1d4c58d90049e3b2fa44688c471ee629c44f78bc51ca62a0c6288b6919922b5c5668adf1b3e37245a881051e3940167f58d34a0072dcc73a500187563fe27afca07146228ac57b81c31ebd3fae5e5841e975f3d4448a8e4b1e3225bc5d74ff59e2e267c7fa4f038ea6318a7b5cb171f6528ce5198a7b1ed532863e284bf1ae232846ad4cc1975a2e1c1548011198235c25fdc47503321dcc5fd4f4f8bd60e045ea8c791c8a2ec45e38f4e969723447418e81159e2b8406e8daf1d653fee23a89a11d0633240cc8bfa9d731c0c7aec86719b931863018c609e8b06643b98c3a9fa728b45158d378e5e34da7b4c9a111a21e7474081591a113ede5878b731ab93fe62f5838117aa31e45e78bc7155d3bde4e38ec89d7f324453d89a912e625d44d68ebf19ae125c0e84fb391be3eca7ddcc4705ee131c7584b0b949e170c5c249a3950627bc7298ef11af2268a7eecfdd185a2c2c55283811f763bdc7fc8fb7153a308c53985c5185235f40da8f689f6f30b47dd8ff916162a941c08bd51c8a06d47b44c2393f230b45858a2d145e020c5c28d5d14aa19445bd8d8d1eb72dfc78dc78d1acd364666c8d6f144e36427e0c5891f813c9e5278d7119b216241a28f81036a14cc78c8f170ed6225c7934f8197aa3e046be4ff9985a2fa460e88d1188e3fe477b8fdd185a2c2c552838117aa2fa460e88d1188e3d4448a89ef1e3606d47ad8c2d16162a941c08bd51f763c6c0da8e4517d2311c5278c23178a26647db8fd3069e037456b8a6b16d2083c11e819d1ce22e546b84c23985a2c2c552838117aa3eec7228d7d1dee3f745f48c1d0cf62a0c4f78e531de235e478b89571336225c6148c231aa13d6e5398fab0c5611c478b8bcf1af2392c7298f9b1b96178c7ad4ff99f7e29c278dcfdd185a2fa460e88d1188e2a0c4f78533184e3c6c5e28ff91e8a3bc27fccc2d17d2307454189ef0a66309c78c8bc51e2e3cc47784f279852301277bcc2d1dee29cc4ce8fdd185a2fa460e879d188e3edc06e815916d231fc6284ef79f7630b45858aa507022f5477b8a9d1c8a06d47b44c83920a21046414f6993de30b42998c27178a394c7ee8be9183a23446238a9317762a0c4cc8f1b1f6e3e6c7e9834f15ae2b347788ba51b923d142e1820f0ea6367c4b08c70953b293c54e8b850d9a09d47b44ef79fba30b45f48c1d11a2311c77b89991e363edc7a28fd301ba2b3c5668b691b3e3c9c6284ef7985a2fa460e867b1ea224547258f1713363edc41f8cf49f9b38747454fef949a3fde5908e929f773f746168be9188e30744cc8f1b1f6e3f4c06e8acf16d231442f08f329fa73f746168be9183a23444cc8f1b1d053fce6168be9183a1e74623855d1f5626744e188f31a113ede7ee8c2d17d230744688f1b1d013d5e2f089c7120a2ba46d74fc5938615f47efcae91fbd3f767ee8c2d1f8a29cc6258be9183a23446238a8313de3d5c7db8c4b1fe630b47e28a73133a2fa466a8fd316d93d5e6be81b50a66309c7ab8fbb178a29c472982af1b913ede7ee8b4f185a3f145398fb718962fa460e81db0cf627bc7fb8c2d18963fcc7e28a731fde2fa460e88d1188e28bc5158fcd185a3f14539899d1fa53f365b683ff14aa306c3668be716423eec5384ff79afa06d42998f19184e3c5c7fb8bc505de394c60284390e5e3f345384fd3985a3f1453989c11fba3edc6258be9183a23445858aa50702311c7dd894b14e23a0c3328acf19a608cc6d74fef985a3f145398fb717d2311c7d38c1c97df2f147cf4fe5985a2fa46238fc71fc93f766258ff31fba27e46168be9188e2fbc6168fc514e63edc5f48c471f4e30725f7cfb507fe2db44e48b691ec7170c2178d5d1a863d1e5bd84489f4f257c4ce88d112963a0c7408acd01ba367c7d38b689fbb30b47e28a731fe63edc6258be9183a311c7ee8f471fba30b47e28a731fe63edc6258b0b154a0e045f48c47183a3ed45a88f63096e0ffc4c98cd316da2bbc4a58dae9e8f35f40da85331e323c5c4ab8fb516a20ffc6cf8b6d15a627044a58dae93473c5c4d181511e8d3ed65178a2b1f6a306a7eecc2d1f8a29cc7f98fb718962fa460e867b1fba3c6429981b517de35f27e2cfc51fe6312c4f78fef1fa63bdc7f98c4b149e3edc6168be9183a23446238b0b1ff21b345e68c6714ba0ffc5f38b211f7e29c27e9cd7d036a14cc78c8c271e2e2f144cd8e531fa53bde7e28ff318963fbc77b4c8b93f2322c7ae8d6a9def30b45f48c1d1f6e3e1c7f98c4b0cf62c2c5528381150627bc77b8b4f1f6e312c6168b0b154a0e045ea8be9183a076c33d8f51122a27bc33281c306ee) (q (ReplayFast.packedGroup 6 0x2fa45db8a8313de3c4c5e08c191e922f147788be31332281c4af8e531af2401478b8fcf01ca3fe47658b9101ee06444928c5d12da25ac5598da71aa238e47aa4c5d9b921cbc6a1851517da3d9a6a9cbf30fb6054435c8ecb1e2e3fe444980f71aca053c5bd86031ab53e9e7018da2934727bc5e28e5315062b5c56f8fb31b913dbe7ee90051ede1ae47fc81510fb626844e188d11e262f0460c89a3178a3e145db8fa712de354c7418e811c0e037452c4fa79fba3d4448a8a2d145e392c78b8a071d96224c07b8d65029e2dec7fe49a39fba40147b786b91ff21f6c33d8a8313de394c77889a3140e3b2c4498fa71f0e3f745038f15150628b451780f706ee359462e820916a22ff479b8f671b913e9e5db8be91f4e311a7b9cacd1d053ff63018d5a9edf40147898bc118323f747b78bc51f0a3cbc5db8bf31ffa25bc7b84f6f9fba234433d9005150627bc6408e531de235e47c38a071ede3c5453d8f731e2e3f3c0728ff91d962f945db8be91ec2311c6098fbf1ece29c47f382b49ffb2f147ee899904a223447a889151506392c7fe8f17140e30d47a889151c963ff478b8a07178a3f744cc88d115ca28c451785c31c823d4448a8a8315ae2b7c62a8e4c9c8339f474d808d02b220fc0768c2714d639042998cc1036a32846be8c9114f626a44d589ad1622083c7af8a1d1446395472b8e591aea2ed479a8d771f4603dc2c48a6d11b2152c13e84c89f473b2c0d48fa31ff13cd640a80ef023d3d7e7ee8fd918c63b2c30181a91ff13286432882300ed330624980cd003131563a98c551982328473a4ffd978a3f744cc88d10cf62b944ac820b01ca3fe45038ecb172212f47fe8e7d184e14cc0da8d7d192229ec4b989751aa213ac27181d1158236a27fecf51122a2a0c56b8adf1f6639325c8c0f7145a28bc2ab8d650d6a20d45bf8dbd179a0e245c88d431ad60ddc51c4fe796ee2fd25f2ca071fba3e1c78a8a8306ee03dc62e8b511e6e37246a18be51ecd40167898bc118322a0c4f790051fce3d245e28ef112be3c4c5e08c1917f626844e18e051ffa0afc71e88f31a113ff64af8bfb08ea26847fd8e81159a03746d18c1f0afa295c5b24e078afa257c5678acd17472e8c6d14e0597f626845728e031c0a3fec7408d0915961f947034c8b885e170c6ae8651009e37d45988fdd140e3d4448a8a83184e14cc0da8d7d192229ec645842f0b863574328804f1bea26843a68a6b15b63a0c06a8f63055e3ad2645ce4d1ec62d3c6464fe395be39f27f3d0051fba2a0c4f78fe7140e3f747f18c8b1fba3c4c5e08c191fc6281c5d7879d04a223444d089c316b63d4448a8a831ffa3c5c7af8f351fba281c1f58c270a6606d46be8c9114f626a44d689cb139a2a54373875313f2281c7ee8a2d145e28ac5c5893f16ca19440088b6916fe2ff42178fd31ff2335c76588931ac92a5654a8c9d12ba3fe475e872f001a2e2478a4f359c9a2b7c7cd8e7d1d3633240cc80d5167629ac52c8eb31356269c66a8f35085e039c7db8b4f0cca10e478a8f5d1ff13ede6a18ee103aa2d645eb8bb316ae31aa7afcfdd140e26843ce8baf1ffa3c5c1f588d113863d4448a8a831ed2170c0cc80d50ee63acc7af8e4d15be39f474d815914d6354c5d98b15134e26b45ab81f312c23eda7f3cbb717d23e146238bc51f4e3bc25c4c4b717113d7e2e182af16361d4c6664ffd8cf626844ac8d009edf281c7b74fe38cf62a0c4f78bc51de2268c5038fdd178a3e1c78a89ef1ca6270c7898bc118322a0c5188a2b1ed23f8c2e180d50ee63acc3328f5f1ff92e265038a31145e28ac5e48c5d0fce30442178e1d1712363a6a9c1990ee62962802cf131782306454189ef200a30747a48be917e62f145db8ef11e262f0460c89ef1e922f147298d7917c63fd475fc999140e257c4f78f49178a394c23a8fdd15063afc2e18f1317823a747ee8a0714f632446be81b50a66257c5498d53088e3d7c7148f149aa7170c4cc84751776354c56b8ae118b20abc3a98fe69aa73a0c73e8cc91d362cec60f8ba514ae10bc11e874d16ca36046a98023175211246c98c591ade045c6a14ebf9b922acc75f84471bb22d442be86d916ca3c545948a4d1d2619e469f8b4f1f293afe56f8ab313323c4c5e08e9d1fba281c53d8c911afa06d4299895f08ea2a4c5dd8f9b1cfa332474d8b3b183e2e9452b842f047a2d942be80231bb2316435f80e71dc22d3c62f4e298db22aec6ec4be3940e3c4c5e08c191e923a7423a8a8313de2f14729895f0cea266447c8f4d1b92380c30e8fdd14f632446be81b50a663c4c5e08c1915ca2f8c73e8cc901da30ec2be89c71bb22b447034be392be3f745498bbb146228ac56b8acd15c22b6c6ec8c59174a2d4436c82af033a3c545e48be3161d3dbe6408f6e9fdb27e45178a2b0b862df46ae865103123fb47855005940e3c4c5e08c191fba40147b98f85176e3cbc5f98c8b1fba2664503825111a23d4448a8a83186a2a0c7ee8999140e1b9c1f588d11ea224542e18e290b86281c7ee87531ab619440088b7f17fa3d2c7658d371ff23afc0da8533184d38a67268adf1cfa3a6c59d8159107e29ac6138533036a35f46488a7b135226b46758ecb041e3f642c48f4b143a38a42a250059fba26645038baf0cf63c5c4ac8d00991725bc7b74c35986a27e45038fdd1f7a) (ReplayFast.packedGroup 6 0x35ac2178f0b16d229547ce8be696033e4c5db4cd597d22edc66a8f5112ae25bc7ee8a0714f632446be81b50a6627bc7b88bc51ca63c4c5e08c19200a3d3c5498bbb150628bc5158a4f160211d44d18a21088e322c60d8fb50d9a2d3c5e68c671f2a307c6e4815b1f1d288623a899919923a6c73e8c1f174a2cec52b842f18ce08f45b281bf1bf2008c0738c5899ab2fcc5fd82ef01aa06643b98a331ff23acc21c8fb49f1f0abc62c4f9592ae26647ca4c8b9fba2d4425b8dd915763c524d1cae11ef231645d6819d05523362580cfdd200a3d3c527895712de281c53d8c911afa06d42998f7113322a4c5dd8a2f145623445198c1b0452176c3668b831bfa2f3433c8c671ae235ac78587010f8a16245088be71d962c1c580828b198a3fe45d289a31d352a764f78fdd1ea225bc7b88bc51ca6281c7898bc1183240147a78a830b8627e454e8c8b200a3f747a78a9d188e3e3c60e81db1fba40147a789f90b8627bc7a8896f1ee22f147298a071e262f045418cd5170a35745b68a1f144228943288199004630cc538842f009e2b447b14f8f9f1e2eda645cbe917e62edc5fd80d503321dcc66a81db1d66052c6ae842f009e3d8c3288ad19bea2d3c1578b31191a37224ebcfdd140e2ebc7a8896f1e262f0460c899915ca3fd478b867b0c3a19d447c895708ea30745fd8e0317e6275c7a8896f1fba281c53d8c911afa06d42998f13178230648028f4f152628bc5158acd1ef2376432c8b511706306a4ebccc91cfa30ec07689d713b2325c5688dd89ea33c4c5e08c191fba40147a78f51122a2a0c4f78a2d145e3bc47258bc51f0a3cbc6458bb7140e354c7898bc118322a0c4f78ef1178a3d2446890051fba3e147978c8b176e3d3c4cc8f51122a170c4fc8fd51f363a0c7268ad715b631e45354d539e2e354c315889717e63b2c52785570b12359c41a8bcd1ae1354e5e28f490f3a234433d8d531fba2f147a4867b200a3d3c52788d113323dc46818e7d107e33d26a9c9991e262f045f98ebb1d02056441f8d5298f3083c606c75318e13f5654e8eba9aa734244c98cf899172a0c4f78ef1178a3d2446881db1ea224547258fdd200a3d3c7898bc1145e28ac6458d53150627bc7788bc51e9223447ee900513323d4448a8f1317823f545038d53150627bc7788bc51fba3c4c5e08a2d145e3dc46068c791fba2a0c4f78ef1178a3dc45e38d7d192225d47b78a071e920c8c12888d103b619ec7a88915200a3d3c4cc85eb149e340c73e883f1f962d3c7c58b4f18f22f1c6be8c91134e26ac2f581c3055e1cbc1708f151d6a3fe47248cdd15d6066c04d8d169f1739346a88ea5191a255455b81d11e2a19247c54c0d97e60bbc04280d51ff23b2c75a80f70aae359421c8c0c9fab3e6c7418e4d15ae2b847b88eb5055e3f2c5f982ef1ff2237c7ea4c8b9e2e170c7f689f919153f2e63c8bc7139a272c7ee8f4f0bd60e045ea8fb507fe2d945b48f3f085e2ea47e54f4f940e3d3a6a9ca8313de3bc45e28f4911a2076c7a889151c9640147ee8f13178228bc5158a071e9e354c54189ef1de22f147a488d10cf626647b48fdd200a2a0c4f78ef11ea224545038f4f178a3d2437381db1e262f045168a2f1ee226a44d68ceb1fba2a0c4f78ef1178a3dc48028a071e9e3d24468867b1332293c6818e7d107e33d2675cbf301aa3ad46758ecb01ee155c6b28cd10a2a35ac6a184b7169e0abc78a8f751c993da6740883f19e9354e78b85c31fda27e4645cb7d17e635746458f0b0ca133ae392866d19d5340e5e28ad715c22b6c75a8a6b033a2c3c5ca8cd8a00b3f747898bc1150627bc60c90051a0640146a989c30e0e15747b44d0388ea3a747a48f1f178a3bc445b8a071a060efc7fc895f13de2f147298f13178230647ee8a83146228ac7f884471c1637645698abf15762acc57f8f151b922d9459487f71ece2de46a54d03916e27bc7898bc118323d245e28e531e3e3a7423a8ff1140e22dc4af8fdd150628c451584471c06382c6ec85bf15a62afc55d8ab31a06341478a8dc916a60a545a78949059e2bfc54f8b650b662ca45bb8d4a9ef32eec56b8ae115b631647bc8ba49d7f3fd478b899f1ee53fc64af89991d063a045678acd01ba2b9c6d08c3b15ff271c6d94f738cea23e47018f731bb13ff62068cd9033a3aca6a9c8d1200a3c4c5e08c191fba2a4c5dd8a8313de26646a9896f1e563e1c53f8abf159a2acc7418cc91d363e842638eb3178a394c6e48a07163629ec78a8c9117ea04146be841f036a2f2c2998d410e9a2e926a9cfdd200a3c4c5e08f51122a2a0c4f78ef11c962f147978bf3140e354c41b83bf09b63c5c7fc8ecb11263d2c0a78b7b1ff9354e7ee8a8313de3bc45e28f13178230648028a071ea22454725899910de19ec5168a2b1aa63c5c57f8a4f1ee226a44d38d1d1a062d3c3ae8eb51fe21f9c75f8bd31ff12bfe5038a8313de3bc45e286e711a23f7457f883f02b23dc44d489ad19d63e347654ebf9ea224545418885098239345fa8f149f1b3f642c48f4b144e3e3257fca8313323d4448a8e7d15ae2b7c62a8e4c9927331457f8c929aa725646804f6f92e63dc2802cf13178230647ee89ef145a28bc8028f6f183a3d245f48bc5176e394c6bc8a071aa63c4c5e08c191ede30745f48bb71e922f1454189ef1de23afc7ee8f6f183a))) (q (ReplayFast.packedGroup 6 0x2d940118c5899d3294c2cc8ce89b530e94468867b12ae25b44cd8da91dd93e764ab899b1aa2340438d876b1d232ae456089a51baa376477d8c9713ba3a1a76bcd79182a3b5a562cac51d212e6e00b851c9f43293c7d04a33973a2a2a7cacdc109ed3b565b88ed51ca13ed64d18c151f6a3e545cc8bbb1af628cc5cd4f9595163fb45dd4c4195ee070c69a4efb8632375a7c9c0f70aae350c542c19f1b093dce3928f72946730544b5899b13ae2ec477e83a51466266c77e8c1517322eec6448ba1150a3ba45b88e5113ae32c47678b17074a255c4b5899b191236a460e8c1917f62fcc7c9821f186e29e457382bf1cca29d477d4a8593d2250a519caaf182a2cdc4cd89d719622c5c46f8a33150a0c845d68c0f189211243b18c3714f22b9c4688b010e5e3e546204a3397322eec6448ba113d239445b88ee9128530de1748c369f2711d46078ba91cce319c62c8b4b82b6307a6d4c95712d6266c33d8da91df73bec6a84b019d9e30745f48ed31e3e3062573cadb1d35399655c895713360afc2238a75156237546ec8d01063227643b58e869b532ae45608957134a266c33d8d9f1b2e354468089d90632193438d876b05de3a1c6d48e65066130de50d8a17186d3e565088d4297032e046b84fb5934630546d98b99177635ec5cd8c1517322eec6448ba113d23ed45d885c313f2285c6064fb59ca22dc477489429737371c6e489e51ca13b465f48c4714e23b440ad8b689faf170c4fc8d5d16f611247b18fd71a7d2a2e5458d7b1ca22e6c4f24c0d962e3032645c65d1cfd3ba67748b9e934730545564db3974227a46d9896b1936250a6d9cc15191232145cd8d7b1fda2eea642cee91909275e5ce8ea6976317ac1c08bd5176239146488a0714f63a9c5dd8c1517313fb660a8b989d5f3abc48a896f1c993dce1458cf29f7f237c69b4a9d8b523c5a7edc7031fb52af60068abc94b3237c2f18d389e531e74468894b1a120a640ac8ac91cfd3f063928cf29e4f133446f8c029fab11ec6794ebf90ce271c1ed83a89e630aac6cf4f43889235aa63cc7531ce53d465168a2f16b219b47d480831acd3aee3a98c6f097e35627c1c9ef1af23e0c729896f1ee22f12765cab9092e31fe5588da49f43133466c4ff588fa0df46844f1b945a28bc2ab8f1a9d1f0ffc7474baf92de3dc2789c9751ee13fa62c48fe8a00b269c4d681f295932b2c5648da89fbb3f748028f4f1e262f045168a2f175e281c7fa85c313f23e844688c1d18fe2e146ae8a55149e19444978dc517e62dfc2e28f1b1d9531fe7d082bf1c7a234460e84751fba40147a78ff513f2170c5038baf1e262f0460c8999145a28bc5c28d5d14aa293c3288b6517e62dfc63f8b590cda359c7654fa19fba40147a78ff513f23e845e285c31d763d444b78a0714f632446be81b50a6627bc729899915262eec5418f9b1d06372456b8adb18f22e927facfdd1f422f1450389ef1ca635e45d78f13178240147a78a2d145e3c5c7fa862b112e3b2c2ab8f4313de3e845e28e531af23c5c75d8a07175e3d447898bc118323f748028f4f13322a0c5178a2b11a23cc47cd8e8114fe2d4404f82ab1b9203747598c1b1e2a3afc04c4f43983a2fcc52785891ace20d45e68d709d7f30445fa4ff59ea227bc7d08bc51ca635e478b89571d762ebc4b789991fea3afc30e8675013e380c7a18c3a9d773e845e28a0713de394c6bc8baf1ea23c4c5e08c191fba40147a785eb070228b45178ebb05ee131c2068f1f1faa3acc33d8f171fea3c9c44b81bf1d962dfc7e04fa1975e3d444b78f13178230647ee89991e923e844688e831d022b3c56680dd1e5229625d7cf5112de3f74802899915262eec54189ef140e3dc45d78a7b178a32447298d7d036a14cc54e8fbf153a3f745038baf1e262f0460c90051e9e26645168a2f14563dcc7f68f73153a3d447ee8a071e262f0460c90051e9e28b45178a2b12ae275c23a8c1d1b663d447ee896f1ee2281c53d8c911afa06d42998a9d13ae11d44ab89ef178a394c7898bc1183240147a7899915062a4c5178a2b149e268c7418111088e322c60d8fb50d9a2e0c5a78bcd0cf23e546338d711ad6372460f8b5916a613c415780dd19e225242ee8c589b672fcc0428ecb01ee155c6b286b51706306c5a884b707fe3c545b28abb15de27045738db29fdb3c5c2e189f91fda2e145be8d5d132e19444978b7f1bee2e0c2178c1b1aca2d4425b8ecb1e2a3ce45f987151ff22c047648b4b1d0611d45708c589f7f2edc5f48c1d188e19ec4688fbf1f363a0c7408a711b922b5c56d8b3b01ba2e945b4874d01ce083c59c821f181e31bc78b8f931fe92c0621c8f6293af255c4cc867b11a23a0441f8d509ee72a745038f5112de3f748028f4f13323c4c5e08a2d145e28ac7b985c313f23fb45c28b7d1aba265c328892f16fe37dc5c189d3085e306c6b28b51096e3b2c78a8f3917e619b468485ab1106335461d4f73953a3f745038baf1ea225bc4cc8ae51e2e3fd44ab861d0cea23e47b98e031d06275c7404cd595de376a79ccc1d1e722db24ebcacb01ba03b464b89dd18752a767ee8a07175e3d444b78f13178230648028f4f153a3c5c4eb895719aa2a744eb8f511fba281c5d78f1712ae25bc53d9005183a2c046238c1d1ea225bc7ee90051e9e28bc5158a331836176c3668b830cf2) (q (ReplayFast.packedGroup 6 0x28645ea8d0308ba3b6c5048bcf1ee630a453182ef1de9298e572899b0f3a19ec5b58cf314c62cb423d89971bf6235c4c780d51d6a0abc07b8d430a2a19e47108c6d1fee37126fdcbf30b123e2415484f7179a202c6fd854514260ffc6368dc49427284c6b54d03933632445de8ec711a219ec5b58ecf1aa2340c680883f0e4a1c6c5708ac91d0230a475a8997002e2fcc7338b951e013bce5b08d7d19222dac5de8ecf142e28641c08bd51de6258467a85bd1d32266c6488bbd1d8e234450b8d53064231245738c371a593a665e7828b05de30a474c8bf299eb0e046be8c91177a26a44d68ec71de625844c984eb13361b9c33d8a1714322f5467a8a0b179e33bc6148a5d19222ef476384eb0cf6117467a4a5d9db63a6452e4eb79d5231bc3a98eb69d333e2415484f71bf63a644d24a5d9d8e1e745b58ecf1832285c50c8bf311ae341c06a8eb5055e03dc2ab8d430a2a19e44058e211d3231b452e4a0b942e28245054ef389d6266c6be8c91177a3b1c33d8b6b1d9e285c50c8bd518b635441738edb14122f3c7b982ef1dea30a26cac4f719b133be40b8cee9deb2fcc7c482a909ee2ea46fd85151dea0ffc4d24ef581ee35aa4d2cdc50aae31b27fbc3ff1fed282646f8d530e5e2eb460784490ec6327c5088d42941711747695003a006282c5048fb51afa32442f5838117aa2f6429989a51dd2250a7b9c99b1ee5400e7da8d7d192217ac1c08bd51f1629ea619cfb5176230cc7da8d7d173e3242631c9f9142e318a619ca07186635f46488bbd1d9e3d4c60c8a9b0a6617ac1c08a7b1d4e3b1c6f78b611776076c2f988d1200632446f78b61177a3b1c468867b142a285c50c8b2f133613ac29e8cf51aa225847f18f9b15ce2cec6968b111dea36546e08b1d1b8a30fc19085d71de5400e7548adf1332400c5888b19174a3ad418b8917069e34ac73f8a7d158e1c4c6a7500393f235f46488def1486285c51f838117aa170c8018f9502623b6c6ae8651125e00440c48c771bd62e1c70b8bcd1ce23a646e2804f085e3cfc61f8d81194e39ec3af8fd69f2b2f546be8c91177a3b1c50b85c320062f3c4cc8adf13f221bc46881db16d627344e58ecf1832285450c8e9b1fc63e6c6968b3b1f2a170c4fc8fd71aba2d3c3288c8d18922cc45cb4f959da622143838f951a3a32345f98a25163a3e045988ffd1e4622b46c24e99942a286458e8a551b8136165e68d849f2b27344e5870717e6293c7ca8ffc987f286c50b8a19178631245cb8cc3141a30fa6cacb6b19222ef47678a55149e37145f9862b01aa021476d8eb518523b74073878d0fda3652619ca071afa32442f58a7b153614cc6be8c91177a3b1c4688ea717762dac4f28eaf1d9e306450d8a15142e286461989e51d5e35f46488bbd1d8e234433d899b12aa14f46a8883f1fc530ce75489f915be26644b1813118662c0c5888b19174a3ad41a78e7f01aa2fcc5278a291b82062427b893f0dca3362619cd7d19223b6c56f89f9156a2ef4763825103b63a9c5dd8a9b0a66285c1c08bd518c6180c5e78c3319a63f5c5a781f71a9e39245988929174a170c74c8b969f1f0d3c7c74e999aba31dc10f496393322b7c5728ab511a2076c7538bbb12e22b044a0893d1a4235846d98fe31f362b9c5a78b311c92258c59d8ba510262c446628e99189236ac0bc8ad9077a3ad4732c28d195530ce3818cda9d5327ac7544db39a4221d46b04c8b869e322c74d4b9f8bd60e045ea8f8b14f6282450589431dd226945ec85329dd33ba44a38b9e9f17305c5e28c2717b214ca4d2c9a512de281c53d49a5984e2f1474f4efb940a280c77489429bcb266430e86751bca380c74d89629a0726647e4c67b11a23f227dacfb51a063bec50b8c15155a25bc559896d12d626945038ba117622b7c44089991f16340c4cc8fb511023bec50b8c15155a281c4b78a7b15662ec44ad8db31102266456f893d1866256c560896f1962269477e8d511a0220fc392871b1fc6234415f8e65160238fc4ca8b55173536ce6d985c31d223a945a7896915ce0afc2238ab11bb22cfc5a8879715562c146ea8aae92d325bc53c89691622400c5574f8b968e3e2c4cc888109d6255c63a86751e9a23e27c5cdb30b8627e47c58999062e0d3c51a4f8b94f22c448018f8b10861afc7488e031322332474189cf1d2a27546ef4f8b85d22b7c50a8a1714323a946b08b4f10ea2cc44a48b97043e0f346fe8e211c461a8c2a28f8b148629a43c68a651cf234ea7c5cdc51a932c7452a8e269bab22146ea4b0593f2180c8018ce3160a2c1c4978b771a913a4674886be92d324f44408adf156625a47528d6110ea1c0c44289631f161a02801c9f90c06400c6714e9191023d344214add95ba0c5c6b04efb982a2e645dd8e5116e225b45d08ee913d2250a6eacab31332220456f895b158226941a78ae7146a0afc2238739156237546ec8efb1d2238c47438299035e34844ed88470f9a3da434c84531a5d3da62d28dde9f17256c560896b134a37546ec8e8713b63a546ef4fcb86762522619c6751866380c5734c33956625a430e804d1bca38c46194d03982a28ca695cadd062e34aa6caccbf1b292e5e50d8a17172d354e73a82a31ce12b465ca8e709e8f3d1c69e4c339a42358443a89629f1f2fcc510c0d51cfd28d656f8a351cf92f9e4fc893e9ddb) (ReplayFast.packedGroup 6 0x29ec6488d7d182a2e746908ecb191a28cc6448bb1155e3dec33b80b711a2076c76b85c31962286c50b8ed3173e30545038a17176222144a68b571ce219641908dc5009e30fc5c94ed39da626645738fe3167629e47e58cc5079a32fc6c18dc49b3726645738a78939f2e7c4f28a0714f632446be8c15173a348476589cf1e0e3fb45dd49cf93a22e7c6588c8d140e29ec6488d7d182a28cc6448bb1155e23440ed89791436285c56f899919922b9c7f18b3b139e29e46cd8fcb15663cdc6628f2b1d4a2d446248ed3169e0e2469f4fb5969e2d4c6a14c8d940e29ec6488d7d182a2ec45f48b9917762a2c6468a0714f632446be8c1517322eec5458aaf1102295c5cf8a0714f632446be8c1517322eec5458ab31f6a28cc6448bb11ef619dc46881db1436285c7c38add155629e459482e91f963314624817915be26647528db319922d3c1d5894916d2399462c4c8d91023d045b64d83885e360a7e5ca071662139c7e58c8c9d9734845578b9f13ca281c53d8c911afa30545ce8cb11d9e2e6460c8bbb15163b2c5cf89e5140e29ec6488d7d182a2e745cc8bbb15162acc5d8895f19623b3c60c8c1d08ea34845578b3714ae307c56f89991e0e3a446648ea5057e2d3c1d58e3d18b23d346528bf29d9722045cf8c1513ca2e645dd8a8b176211d45b2857d1886013c5ce8ab312be30745198c891d96376433b84470d7e2b7453c8c3f06422b7c5d18ffb1cce2fca5d1cb9d08ea2d947768c591732271c5748bbb15163c1c4af8ab30afa2e8a6a9c1a9102e344a727c9f91ab92e4e6468ea5062e2acc7278b92929b0efc4428c8d129a344a74dc9c313421ae47fd8bfb057e38f46834d21973e27945038a7b192235f460a8b9d1dae2ec469088d11d363c1c7f68bba9d37266456f8a1b142e3a6c7f18b3b173229e45dd8b111516354c4af900306422cc47314d21933227945ce8adf0b86180c5198c89140e32c47678475183a2e6460c8bbb1516257c5598f071d2234846d98b4f12923d1c52b8b650afa3694531867717e63aa4266823d1eed3d1e4af8ecf186230644cc8c1f01ba39f45a888b71da613c47a38d5a9d532e6453c8bbb1e0e2b726c3ca15142e28646c34f7796223dda6c3c4cd149e361c5d34f4d8d723d326f9cadb1be53b5e5cf8bb10bd60e0476b8ea91f4e2a6c2998c27178a3b04754895912f63b34763867b1d9e306454b8bc71afa324450d8a171336258a76bcb9f13ce250c4f58bb11dae281c53d8c911afa30544d18c89151228cc33b8dd7133e25645038a7b13ca13ac7018d511dde2e645dd4fa792b225ec7668ec70cf62a5c5e38d7d16ce285c5ea899b1f8230a47d38ed301ee313454b8bc71afa25644bd8ecd1d8e19ec7e08c2916ce266c7d38ed301ee0fac7678b6b135a269c4f381c31932070c57b8b1712b23f0461480f7148612dc69e8515089219e47118cd1179636ec5bb8d4118820b3c50688df146e2d045e484b91ac932662ab8c9917e616246a185151c4a33444bb4c4d99a62af45b08c5b04162f3c39788df151a31346a14977968a32da64cc9591931258e29e8d5112c613ac5b04e03933e28cc4ac8c8912f232c4767867b0c3a19d447c8475183a380c4bb8c19074a38a45738b17155629e457b8ef918b204146fd8e6717e6270c0a88e049bf71d3460787631a813be65708cc91d06008c61d4f4d9386235c4798bb29baf3b5c5cf8a0714f632446be8c15191228cc33b8bb113ce250c4f589a3151225644bc89e5173a267c29e8dd71912187433a88f91e9a25da6ebc4eb1aa1400e56f8ab31d223582519c96b14652e4e5dd8a8a9daf3b5c6be8c91140e29ea76bcb9f13ca3b5c60a8b9d13ce250c4f589a315122ec44cd8b9320062e645dd500392ba2a2c7778ab920052e4e4cd8a0714f625746588ecf13ca285c60e8b9917762a2c7778b9317322eec5458ab9196230c44ae8a1711f237646eb8b51116e125c7698ef9155d2e4e7e08b931bf630f40a88aaf162e2fcc2668d530b123e625cecdc9173a35ea801d0031b2d3b5e76b8d7d1922281c53d4ed79dae2ad45d8895d127a2e7c6588ecf13ce250c4f58a19140e305453d897913462a244cd8b9917762a2c7a985a908ea307460c8adf1bca36947e08b931aa22d9461e8151107e2fcc73e8b5116113b5e76b8d7d1922281c53d4ed7973e279c4a189eb1dae14f463f4ed79dae2a2263fcb9f13ce250c4f58bb113462a244cd8c7e99172b6c6454da593322b944ae8ac1138e15f473e8da501da26525dfcc9f177e34f27d3c83708ba34026f2cadf009a38c46d98de51ac139f67d38e7c98ff31fc5458fed17752e7e5cf8c911afa27a45d089431de63ba26fdc95d1bf5284e4cc8ae69fef24244248a4498db2e945dd498d938626744c64dfb8416340277acee91285298e4b78dd91b42111c7a28e8296e72dcc5d34a09963e3972681cee9128525564e1855d1a1131fe55c895f18fe340447c8dd70dfa376263fcab912be06444928c7e9f83266c0728fc09de7305476a4eb7982a3b52801c67b12be400a7a9c67b1572257c2d4899b1b2e400e6cf878b1a0130ce61888d116d2252c6434fb58c7e2fa25d8cbb11f6a30cc8018a071ea53f564cd8d07131e264c7ea4f539afa32447a98a170bd629ec75b8b171de60e044aa8ac11afa32445de8ec70cf62dac7678c19142e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c3018aaf14e2296c6148d6716d231445748fd118c62f147898c2d17d2311c6b38b6918a22a941c08bd5184e14cc0da89cf179e2abc0118a709fa33f445a78c63178a2a0c6138533036a35f46488c191e920c8c4b68aa507021cbc1bb84631c9a334c7248ae3195234545ab86cf18062c445354fd198963f447ab8c0316162d5c539866d1c29359e552838118c62f145418f13185a309c29981b51afa296c6148be91e122f544e78bcf155e29c43018b4f192230647a4832312da359c6318bc51e2630b45f48c4718323d24191879d19063f446018b57099a29dc53989e31c29359e625872f06ee118c7268cd31c922b8c57585dd02b6345270ac5c5131d3f46541896d162e3b347264a5b98c62f147898c2d17d23c24552838117aa309c29981b5139e2f3c5578a710c062d3c6be8c91188e30647a48323145a28bc51588931ab619440088b7f17fa359467380f7115a0a845ab8c4b16d239246418a5a939f3c2457d8a2d145e2d0c4e788931fa227e46ae8651125e00440c48b7f170638546b28d6701ee22b41508f8f163a295463e8a291abe084c6064fd1939e318c5e28f13184e14cc0da8fd11fb23d2c2c48a27106a2f346b849cf939e318c5e28c270a6606d46be8c191e921b9c4a98951154a0e0461481a919d9273e6318bc51e2630b46138533036a35f4552838117aa2c2c7228c23139d3c266318bc515063c4c6168c270a6606d46be8c9118323d2405b896d154a0e045ea8a2d145e3c247268b170ea6315c4fc8c61127e2f3c328801116fe2a9c5c38d35193e2f1c57b82cf142228345ab8cd31c9235940aa8c2903ca33fc5858b4a98af25b45418f091c9a1d4c58b8c63178a3c4c6138533036a2a941c08bd50b86356c0088bfd18ae2f3c62a8fd099ff219c0d48cfe9e13318c5e28f13185a309c29981b517d22a941c08bd51e1229cc54b8c63178a3c4c7668fd718952a5e7e88a97179e29c43018f909e13318c5e28f13185a2fa46238c191e9223447668adf18963d8c5b489c9190e2db40ad8a4d14e22c640ce8b211e11273e6148b4b94e619b45a54ced8ffa14b46764aaf9632180c3e78c029697318c5e28c191e921b9c4a989510e2a14b46764f6d9d6a309c53d8f6c92ef14f47264ded8892350c69f842f07fe36327f4cfdd13da2e3c22e81ef1c962a2254ecfdd150627bc7298ef11af22a746e449e79fba2a0c4f78e531de235e41d28f169fc330b45f48c4712963f825b9c2af1a86284464f4f4392d625b40e84edb975e3932763ca8313de394c7638dc89a3b06242e18d5a9d5b170c6ad4bc1932e2e12762cfdd150627bc7624be197c22a7a523cc47177a2db44e48b691f7208f46b74fb98fe62ea45eb85151f7231aa5decb21149a3c22687cd131a1e1d2c24b8b8198c62c0c0e84f63847a3d8c2178a271702350a61cca0718712f465e88bbc9faf281c7eb4c0b940e302c5238f049e2b281c78a4bdb940e17ac5ed8f0f1c8532ce5038cb297e72fcc5e04e9d9d3a2f026e5cead1b95362e5038d8a9b1f281c6c74d8d940e36326fbca071bed3e3e5038dc49c973ab47254949940e25226c3ca07181539367568e4c983330645e04a7b940e29ea552ca0715492c0e54189ef12d63a7a631ca8313de25b474f4ea7932e1fc2585ca07154a0e045ea8b0b1c893ae67b285329d8b07bc74f4fe193863f827cfcbc118323d245e28ec69d9f3b3c7cf4a97940e2a941c08bd51fca3912767cfdd150627bc0398e9e9d8f3f7454189ef11023a7a766c1311fb925ee5278cd89fbf27047ef4b9f973e349a4a3cb2314963c22798c6971e6136de2b182a714ed28266db8a08978f2c5c73949d78ac60df467d4cb189022c6c6934c5382623e6a4c6c7db13192d8e5268d7097d72a6c29989e515b62b7c5d28dc9177635ea608c99d0c663b9a730cb230cca398432b8d269c27384c6088a37179132166578c849e333c6478b4c3998162fa42a14bc1977a2f045d88beb18713ab648a870f178a3ab45b18c52977b2ef46488d7d19622f1c4eb4f839f062ec2736c9451282251c7364d2197d230864f78c2117613b5e4f48ba11de92e7e72e849a9d5725b47558e9e976317ac1c08bb1173e279476b8d2112f63abc2e18b170ea631ca4bdc97b1d9a3b1c3ce886f0dce3b3c54b8bc71afa32445b589ad13522f5456f8ec5152e2f1c5ea8eb913f22b7c54d853312f63b3476388d11d9e30647538bbb16d626643018c6316062c4458c8d87174a3e3c75a4eb9979e2a5c5e38d7d1356269c4bd8ecd1d8e094475c8cd3192221bc68e8edb096e3dec5b086e7135a26a466b8c2911263d0c7274ec59332170c762897b1d9a3b3c5b58a170c062dcc4bd8ecd1d8e23447678c19153614cc5108c7296e72fcc2668b731ab53b165e78f7b1a3a3b145b08edb17e6335c61480f70b12279c32881bf1fd235724f3c9e71bda2dfc4bb4a2193323a9c5dd8b1116322e9475a834f144134761df88851a393d0e07b8b7b1e853c464af8ab91e2134865cf8d211dae170c58b875318e53cee4e38f3a9ddb11d47768c5914ae2d2a690cb9f19623b3c5d88a0714f632446be8c151a422abc4e78b111632266460c8b9d11a2366c7838fed17752e764f28b9d08ea31645cc83ab17762a2c783895f15663a4475249cf940e29ec6488d7d139e3c1c7f68bba939f273c5cf89e5140e) (q (ReplayFast.packedGroup 6 0x3722802cd371d8d2dd675c8c2d145a28ac5ab88d71ff2180c5ba8ce69ee340147b84e0992f2318c7ee879d0b56220c29f8e3d1d3a379c6e78e091b3a3f044c08bf903e537a675c8c2d190229ec6488d7d036a14cc7ee89ef15063bc44c089ed1f062e3c544899d1e9e33dc5db8a9317762c5c69b8ff911ae31a42d588830a7e37a46e78e0b16ba333c78a8f45188237cc1728ba51c560ba4107874d167134de69b8b7596ea3ab27d8ceb919ee2edc6168c1916ae17f452c8bc5153a2c5c7d84a5995062ebc7b68e4d1632296267bccf71fd129663e78a589d9b237c7fc4cf799ee3b344a78c191e923ae46168c031ff211c46168ff919261d4c4fc879d133a28bc515893f125e2e0c4798bb318d23a9a67bcbc51d89346e1418d1a98073ae44a78c930ea62c5c4fc8c191e920c8c6168c0318c21f3c5a787f719ee3db478a8aeb15c23532649c753162e30b45ab88d718063fe24a7cc191e921e744ce8eb9185a3f745418f4f138615740f781310e0e39346838b170ea62d5c46b8c031ff1329e7b68f4915c22bac06a83231a992dce5208a3d178e2dcc6534eb99d722a941c08bd5129e324c4a78b671782253c75c899d17d2311c61888d1154a0e045ea894b13ce37cc5e28c2714d614cc588820f036a35f479e8be9188e30c43ce8ae1186631444e08c109e7b29c479e8aa507022f545ab88d71ce22f3c5d684391bd93cf679e82e9133a30c43ce8aa50702314421780e7138233ec5ac866d19c230a441a8f1a9e7b2da44e48b6d14aa0ffc5908fcd1e792f067f48c4a992739140da8533184e2f144f3494f9d722a941c08bd5129e39140da8533184e2f147638eb9154a0e045ea894f1c8a06d429985c3133a2fa46238c3111a22a4c5dd8b170ea6252c649875318ee356a649c763043e37cc5d282e9041e1d34649494f96ce253c2e18b6717d2311c5e08fab1f8e312c53882af1fad2f0658b89f90ea635640088b8718f22d5c75c899d18621e744798bc119f5253e4a78ff316ce3ae461185c3133a30c43ce8be9154a0e045178a2b16fa393c5c28b6d125e265c5c18c1b16a212dc6d78f3915d2334c5508a710cda2e3467d88d71809253e7668c4a9d9f2a0c4f78ece9d9b2a0c7ee8ecd03de39327f9cbe91296311a5b3ceb9133a2fa46238c3111a22d9c5498bbb1f0a29ec7a78bc5192235f40da85331296279c76389f90b8630341078df317493ae65f48c47150627bc75c8ff31f0a2f144a78a711f8a2fa44a78a711fc23ae47f98c47145a28bc3ed86b91f523fe4041860315c2356c6198f5b0ca13f167e28ef09e532b8473f494f9fc23ae47f98f85178a253c7fc86b91d723fcc7c28bc5138626745f48c4718623f7454189ef1de225fc794494f96321f3c3018d390bc63b1a7f0ceb91fe63f827e2c9c3133a30c43ce8fc518a22da41be85631a113ae65f48c4718621e7475c894f1eca2fb47f28a2d14561f3c21c8d329fcb29c47f28fc71ad13d967b2894f17fe2fa47f08fe514e21f3c7354fe19f0a2f144f34f65929e3ae45f48c611f7a10e45388fe51f0a2f147634e6b8cae14543008b190872349c5908b251b1610bc51c8d449ad33e0c6688c77133a26347d48d691dbe054478b494f933a2fa46238c310f3a23445528381129626344a789c3133a3f945708ff91cfe1ae44518e6a929f29c458c894f1eca3f845e28c0513ce3b1c6668c28929f2c647c28fa9178a279c7638ccd965e020c3a982af199939ae0ac8bb29d7325844e1899d17d2311c618879d145a28ac75c8bff15ea31dc7358bff15ea31dc4ce85c31ab6180c3a98f65129d39ae7c28bc51d5a1d4c7634eb98a2a3ae42e18e6b0c06356c328801116fe2ff46738b570f9e29c47f28f51139d39ae4e1899d17d2311c6188aa507023ca43ed86b91ff230147f28f65185229c45e280f71cd63b1a4e7c94b19f539ae1578d429d7325844e1899d17d2311c6188eb917fe39ac32c8961138626745f48c4718623f744f68b8f1e52279c0a88bc515123e147258fe5110229c44e78dca9d733ca4552838117aa054435c8eb91e31273e3e78f0991be2f1a4a7cbc51d8d3d96552838117aa309c2998fe11ec93c4e4ac8fc11f5135a64e18a2d145e26346848fa916b20df46b487ed16d13fce7f98c4a98c72a941c08c63178a3c4c6168c270a6606d46be894f18523c247f48c4b01ee273c5168a2f0aae359441a8bcd1f122a941c08bd518c62f147898c2d184e14cc0da820917fa3f0c4b68a831c963c2478b8fdd0a7a39346318bc51e263fa47e98c4a9f872f3c35a8b831e123fa4625896d1c963c5c4cf89cf17d2311c5178a2b12963f841778fc3183627041ff8b6c9f133e245394fd391be3f4a4a7c96d1c963c2478b8c63178a2a0c7898c2d184e14cc0da8aa507022f547ee894f051602145e78a731e4e14f4726494f98c62f144b68e4b1e123c5c60c8f490cf625444a7899f19e53c9e58b8f26939f25b47258f091e2e318c5e28c270a6606d46be8c191e9219ec4a78aa507022f5472289cf1f8230a24e7cc63178a3c4c6168c270a6606d4552838117aa39144b68e4b1e123c5c4e78c4b155e082c0a88bcf172229ca557cc63178a25b47258f091e2e266c60c8f490cf625444a78cf2939f3fa4784cc63178a3c4c6168c270a6606d46be8be9188e30647a4879d154a0e045ea8f09139e) (ReplayFast.packedGroup 6 0x31ec0d48f6d1f1a3ffc7a78eaf0a2a31dc5d48d91099a2d5c0ce8ec7178a31ec0d4867916ee0e2460c8f9f016e28c45158be914e214b46898b4f08122f445e487b91ec637da7b6cc2d1eda14b468983ab1db53abe7638bc51f1a3ffc7578c191f3e0fac4688f4f18c62a0c6c68bad16f62c3c5358d91179a2fbc6138533036a2fa462389991b1a2eb45878a6b1be63d3c552838117aa13dc3f98bcd1c322f5c68e8603179e06a47c78c270a6606d46be8be91f0a26646c68b7b175a3d3c5528381047a31447bb8a6b1be6008c5388b19148e39c433284bf19a635744b08ebe9f1f3e3c5b48bbd188e2da44cc8a6b1be6056c5388b1916421d7c6638d28977b056c5388b1917792fbe68e8c2d0c063fe45f78b191ce22cd45818baf1c9a3dec0e888a7102e36625f7cc2d1ff230645f7835d1ed9366618b8d98961f2c445874d8d855233646b78a4d047a3632757cb57099a06745f78c7b178a3b1a7ffcfff178a3b1a7ffcaa5070230a47ff4bef98323e7c7a781a917de02dc7a78eaf1ef63f6c5c08c191e9e229c6a98d0b07563ad453d4b8197022d845e28a7b17a23ebc27881f71a853abe7a78a831d5e393453d8f111e86229c6854bef992235f40da85331d8e309c5e24f9f950627bc7a48f9f17dd342e7a781a9185a30c405b86e70ffa14b46858fb51a253d3e7c28aa507022f5472281b50a66309c5e289e71f0a2a941c08bd51c8a06d42998c27178a3b1c7c28f4f185a3ef45398b1718a93e167c28a3d149e2ffc5c2496784a202dc6318abd10ce337468889670e96074263dcaa507022f545e78c7a97a32a941c08cd31ffd3dc67d48f70988b0f6c6224a3d9f7a29cc67b8bc51f0a28f47638ec50ea62f445f38d1d1a6e004463b8c011c5a2a9c28a8b729f5328f47d44b8f9fba27b47d28b8e9f0b279c5e28cf7149e3e146258fb91f660b3c27882e1153e2f7c1c48c609f672c5c7d98c191fba306c1d28e4b1e5e2fa46168ff917c23db260dcf8518962c5c4f38bc519ee3ecc60c8f4904a22a941c08bd513da2e3c5448f191f06392c2998c2d036a2fa46be8bcf1836318475c8fae9f732c5c0ce82af19b22ef427b8fb91f1d2f866168c191e920c8c5708be1185a2c0c60c8f49154a28ac6138533036a35f46488e491c26007c4d589a90b26094463189ed19b62d1c01b809b1699384e78a84b70386384c0ea89cd1396350c69f842f07fe3c825f0c949003e2f8451584b70386384c0ea8d3e97c33c54575835d0136345a797cb1719ee3ecc7978f731f5e0b3c27882e117c231827b9cb171d71318627882e11a85312e7ee89ed171e3e967d283a51102372c5444fa59fba2a0c7258e4d0a7a3c5a7d7caa507022f546168c270a6606d45e78be914e20d745708d7d192230647a483231c92007c7d78fa518a13ebe60c8f4906462a941c08bd5185a2fa46138c4714e214cc5b481b502b635f45e78c9106ba3eba7d2c0231f493e167c28fe918953e164f38bc51fba3e0c7c28f1708ba2eda7d4cbd118963e1267bcfbd14e62fcc6168f2e9d7306741578a469837293c7ee898112fa2a941c08a2f1456145433c8e1d1752319c66c8f8f033a0ffc7498a7118362ca46658cd29ee32f147634fbd9f7a2ffc7b84fbd9f7a3dc475c8c2d19ee2edc7c18c191fba2a0c5168a2f1f523ef475c8cf7176e30b47c18c191fba2a0c3368c611e2e279c5e28f49175e19ec3ce8f731ff214f452c8e4d01aa2c5c39788df131e2d5c69c4fa99f523b7c78b89e701ee155c5e28d651e922ebc0a78cd10cf61e745d685150a7a39347668fd501aa350c1578f6c9ee719b44ce88d71ee6264c5d94c61933a3ef47b88eb919ee2edc6168c191fba2a0c4f78a2f14562e144cb8a5518c22f146408ef10b86401472789811ff2194449788d71e162e0c5d989d318361e742d58883096e2fec61d8cd51e29318675c8cf7176e3dc44fc8c2d18323d243ce8bb31a12235c17d8ff91eda10e46304b858b862e127decf711d7233dc5db8c2d1f06306451689ed14562e3c7de8f711d7233dc5db8c2d1f063f745418a2d145e3b7c78b80f70aae0bbc6b28ff904122ff44f38fbf178a2ebc4bb4fbd9f52021438a8a891ff227e43018fbd18c224fc5a783770872004478a8bfd19ce2d5c7638ca717893b7e5168a2f010627e476f865116fe03dc6b24f719d7233dc5db8c2d1f0628b44f68a2f171e3d3c7b881510d721f6c5448ff91f52020c3018d5b0ca22dfc07b8d649ee323cc75c8c2d16063f7454189ef1ee22f14778897f16e9401630190049d9b30b45ab88d71d9a2f1a7b8ceb9185a3d3c4e1899d19ee2edc7c18c191e920fac3ce8bb31a122d5c46b82fb1ff23db458c84391a72180c78b89591ee12c0e5818f6f17892dd675c8c2d1e9e270c4ce8f831832318c7ee8a8313de27b45c78b751d7230b47a789c3133a30645978e09176631a47fc8fb111be2a745e28f4907d63dc27d8cb2f1fba14f47d84b7595122dd45d9879d0b56220c03a853f1e92379c6e78e33178a394c7788981075207cc5fc8de90ea6180c6e48ff9092e343c2968b810e920d4c4538e0e9bd3318c4ce8eb9185a3d3c4e189ed1f062e3c5448b75176616ac6f388831b9e3f744f78a8318321e747a48bc51de226040f98bf90752394c03a8e3319ee2edc8028ff9092e343c2968b8106a6229c6f48e3b0e92))) (q (ReplayFast.packedGroup 6 0x3aac5b8892f1ca2338c5dd8a7b174a2b6c1a78df3057e111c7c18bb114ea255c5d38f711b8a0e045ea8c2d179e26645728e45183a34845ec8533184e2f146598e531af22fa460c8caf08ea354438d84eb168e2b0455c8ab1192e39f44da89dd17722d945938ce8974f3e0c60e8dc507022f545ec8533184e2f1469083a51d55338e30189f919c612fc5d34d37983a34847004acb983a3e760138b5a985b3e0c6e2838117aa30746908bd90a66309c5e28c2d1d553de617f8b5a985b3e0c6168a7b074a255c4cc8dc507022f547b88e45183a34845ec8533184e2f146598e531af232bc52f84f71d8e3de415f844714ea3e727bccf83183a37141c08bd517b214cc6908c8516e239445dd8a13174a297c32c8999183211d47418f79161e2fcc5ab8aca9f3b3e746a884eb168d3b1e60e8c191dda2fec5f98a4f18da336253dcf83183a34846e2838117aa2f642998c27178a394c6bc8a0315132814544894295973e0c60e8c1917f626645728dc507022f545ec8533184e2f1469084751d063a045678acb1d5603b40ac80dd139a2d944e08cfb1106376c4c18c969e4b09b47924c2d9b8a0e045ea8f711c8a3e0c60e89f91a42297c2e1892f1ab93dc67c18c1d1a4227a45d08eb71a053ef6479898e9c033e0c5028a031c0130865d48c669b8b307474e8c389deb394c6e48ef4996725ac7554b6b96d626bc6594b459f062f625b7c9eb15122dba76acbf314e62dac6c34ed79f06305476a8ed696b72d6c5d84e9793a6310c60c4eab9d3e32165028a031a05349674f8ef4947f2ec451f8a731a493ba65e28e531b923ba44a14ef19de232145458bbb174a31e40738c0f0cae31aa778cc27178a3bc2658ca4b196131b65d88c1d17d212044d78bb89b8f3e0c5918c1d1d3a30e41c08bd517b214cc6908c4f1a52371c0738c6d1ca132c62408cb1175635b2736cc1d1a4239b2657cf83183a3a7461c838117aa34847558cae9deb28145018ef4989f0abc6584e6d9d3e39b25adcbe91a49273652b8c1f1831272e4e58f57183a30e2790c9cb139a3c8275aca711d6a30e2617c6d9157630ba691cbb114762ee46598b6b17d125c64b88d2298ab2c5c62a4b3d967a2d6c6274f3192ae3cc2645c999191531e658b8c78968f32b45a34efb92ea3bea4b2c9651d2d2b164ff8ac493ef27dc5a24b4993562d22539ca730a852fa65f485429f9326647e449478902251a61fc2e9187d32c65918cb0940f281c6e24ff5933a3fd2773c99d1dcd3cc655d8f309b6f17f46db4c37962630da703c9c71c0d3eb61a08fac9dbb2c5476e4df3933237ca768ced1184138a64af8e2893cf178c5e74bb7855e10bc28a8d42950f361c5438542982327046084bb197623e0e7c18bb70b86279c7de8f7117e62dac5398c2d14f63b1c7c187531a6e3fe461e8b17192235f40da8533183a311c5498bbb12fa2cd41078f85174a2844278842f12922da40f28855021636b45ab835d18f229c460782af1e393e167c28fbd1ee229cc61689991fba33dc5e289ef15063bc44bf89e717e62dac53d8ec71f061d4c69b8ee31ff22c5c6488d7d036a14cc60e83eb11a2311c7a78a931776083c5d28df31d7e3ef47b88a73185a2fcc5b58a7b192235f40da853315262eec1078ba5069e266460e88d11be60ce459a8ec71f061d4c2f9815b13be29c453e82af166237d44168c9e9d7f2da452b8b6d1d7e008c5558a7117ea3fac620497d9fba3dc467b8bc513de2a0c778898112fe25f47c289e71f7a2fcc5b58a73185a29ec7638f830ea634dc7718ff9162e307412883eb1e9e29046378c0d0642303c50e8bc31be21d8c6208f151d7e332c5b68a7114ae0abc73b8a0f193d2ede7de8f7114e633dc5e28ec5176d283e50785449f07279c7b88fbd17e6307433d8a73185a3e0c7a78f131e2d279e7b88cf7178a279c0418ec70ea628b45178d1d1d5a30043288c6f16fe3a82763cf7119ee2f147634f719ee22e3c6478bc51ee230c47f48fa8991f3dc44f34f49899a3c22618cf71183230c433d8f49178a279a618cf4f1ee230c46168f831e2e3c4c07b8589191e33444f64c3197d2311c61888d11ee629c47cf8be91ee6311c58b8a4115ea2db44e48b69047a10bc0278d6f15ee070c6a18ee1089207545e58e19192935be7c28c3117d23dcc5388af516da311c4e48b69047a2ea46b78b571472013c21788dd1b7a338433c8b631a8528e651c8f8517d22ea46238af516da27245b4823d1ae2287c6b78b5719a23dc478d804f085e38846078f7314e230c405b8f6b154a35ac0ea880b1c322fdc6708b63151a0fa478c8f4f12b219ec55283811f8230a45508c0507b610244b34f198a8a3c645068533153e3b940da4a8d94822a345df820f1d113e7e7cf8a5716d22986570815b190d27b67b88f9f149a2c7428a8b1715f627b46a18d6b14c2389c7c28afb055213dc5e68bad1cde370423b856105ea2a145464e279ae21f1413a87011b021d340cf8301151a362456286589f3f14543008f851f3e362a5b1cb5d06462d3c0118a7695eb3e147b88af517522bec58e8a4d16c618c47134f9f885e350c6b581c314713dc67b88b171f0a31527b8cf71178a3e7c7ff8fa89ee33e7c7678f709fff3f745418f8d83de04c47264f9f98323e7c05b8f8d1ffe3d3c5418eaf0a2a31dc5d48d9116ae13340ce8ec7178a) (q (ReplayFast.packedGroup 6 0xa9c6da8b5308ea307460c8ec7138e2d945f48e071d3a378428380dd1316390c7de8bf3133234846e2838117aa2f642998c27178a394c6bc8caf180e381c74e8de1054e141c06e8d1b15c226641ce8987131226140cb89bb187634c46518aeb1ac23552603cddd180e11d460e8c191d8e271c5b28be9138a2ee45938993157237141c0895d07fe1ee45588eeb1ee1301e76b8b471afa0d4c60381971b622cb445384f7037e30a46dc8b7f0b122d226e8c97915ca11d460e8c1918b22fa47218fbd17e6381c6e88dd31d8e32bc74e8ddd1d923a5c68d8b3d15962b645938bb91bb624ac6178abb1ae52b2e59e8c1d1f7a2fcc74b8ec712be382c4ae83ff183a3ef45f98e9701ba381c6d884f716b63a5c5268dcf1b9a3b1c65782ff0a0e0a9c72e8db5167e0ea434d81bd17f13b2660c8ec71d3a27346f0857d1d912d264fb8cb69ae711e45a48d729b6329347fb8db092bb293474984f71fee36c660e8b5a967b30747de8bf31d2e3b1c36c8d1b1bb729346e2838117aa3dc46be8bcf19a6354459484f719b12b9623a8c1918b22b8470389991d8e32bc74e8ae514c23a0c3ea8de11bba271c57489811bb53ef670389991b8a0e045ea8bd90a66309c5e28c191d8e32bc74e847513863ef429f8e3d1c162cf462c8ae514c21f546f08ae91b6215f47368ddc967b3ef429f8ec71386381c59e8ec712ba3dc46be8acb1b8a0e045ea8dc7179e125c69b8c2d156a383259ecf711afa2b2c58c8ec71386381c60e8dc507022f545ec8533184e2f1460c8d2108ea371c5e788d7167a3dc46e2838117aa381c76389c31afa2b2c5d38dc7179e235c7de853f1c1637cc60e8bd90a66309c5e28c191a4227446218e9b183a30644e88c431ee235f46908dc507022f545ec8533184e2f146598acb1be6381c7298ec7195e3a742be83db1bba334c63286651de22a3a74dcddb159e3a6c4c68d24967b2d9459e8adf1cfa3bd269bcacb163239f673e8d37000d3ef660e8c191f7a37141c08bd517d211d47748b570bfa31644d78bb916462ec45e78f709b8f371c5d84ba7995e30746908dc507022f545ec8533184e2f147298d7919662d1c4cc8c191d8e25640a88ba709d633e44e18e0499f319d467c4dc79b8a0e0460c8ec708ea2b645928b2119a62d941ed8dda97632c6421c8d271a6e001a774cec7138626644798cfa9c0f30746e2838117aa2f642998c27178a381c6908d249cfb0abc60e8d2716462d6a572cc1908ea31647768f289c0f111c60e8dc507022f545ec8533184e2fa460c8d211c0e3bb45fd8f1f17e6390c5728a1311022d6c73e8c4f140a280c7744ae5983a30647038eed17f62fcc5f48f1f1c862664572888116322ec46218b5b163231b473e8dc695cb307460c8eed17f62fcc5f48f1f1c862b9456f8b5b1cfa313c6164ae5983a30647768bfb17e62fa478f8e4316be3b1c2a486bf088e2b946648c1f0d4a15f44ea8b191b422acc61682af047a32c45ad4da1983a3b1c4af8be91b42368c4b28ad515862ee44a38c1d1b8a0e045ea8bd90a66309c5e28d21169e0abc62f8ef49cfb292c636865717523362703c883088e30745f48c1908ea37cc7f88e431c0e39f464389cd183e2d941d28881183a37141c08bd517b214cc6138bc51832348423a898d18b23bd452f8a7b182224bc3a98bf317ce31524c6c8811b8a0e045ea8bd90a6626345dd8ba51596039c60e8dc507022f545ec8533184e2f146908c9718d60abc77a498d983a34847288b71190939f64408c1d1832348423a8ae118b239f423a8c1d18322b8462c8ad7110226646e2838117aa3b1c4e68b2117622fcc4e1898d1f7a0df467d8b5715822eec5cc8c151afa2f3c6148cbb01ee349c7178d429cfb310c73e8e5116e2321273ecc1d1b8a0e045ea8bd90a6634845dd8ba51596039c64b8c1d1b8a0e045ea8bd90a66309c5e28d2118d60abc77a4c979406281457886569c5f38bc4054ac1983a34847288b7119092ec65908c1d1b8a0e045ea8bd90a66309c6908c6d140a280c77482af1a4e2bc432b4e079332306476384751d063a0470380dd139a2d927f8cec71d3a22dc0f78ff09f7b306476386b911ae2fec7de4ff785fe33624ebc99d13ad346e74b8c1d17d226bc5dc8b2714a2346c60e8be90b5e390c2048dc507023dc46be8cd30f7234847008e8c9a370d7461dcb5f183229847768c3a96532ca43dc8e92967b273476389c3167932ee76389c31b8a0e0460e8be9169e10e427f86111c86334c65d847d0aba3fd421b80c51c7a346a59ec0dd16793e0e7c18ff69d6f3e0c75b4f8b9f063e2a52fcf8314bd355e7c18d569c373e0c70d4cb99f0632e2548cf831521390e7218bb09db33b645d84bd99f062f62522cf83148935fe7c18d7e97732ee45d84af19f062bc265acf83196936fe7c18dbe958b3e0c4d689a71d462a4277ecf831df930567c18c14980f301c5d84dc3958a370a6a8cc1d0ef22d6a53ac4f719c930ee39c8e3702223a745708a771a9a2ba41538c3a99c721dc72e4ad18e020ce45688d6c959730744848b5a93ff27ec4ff8dc29c3b387432f4ec79f0630746908ec714be1962616cf83183a34846e2838117aa2f642998c27178a394c6e48c849d8f3e0c6e2838117aa3dc47228d3705523b1c6168bcf15962c3c60e8bd90a66309c5e28d21140a280c6428a5f1afe) (ReplayFast.packedGroup 6 0x1d4c4fc85c318e1290e5b78eef1a822c6c5218ed90fce09643b18d21183a2a641c08a8b1e62334c592810515ed29e65218ed91a4230744688c15191629e2680ca8b1486340276ecd41043e30da7c6ca431db22a6c2998d21183a23446458ba51a82087c61b4d4194863b6410f89e51a823e3476e4d4193ca2eec6bd8dc914863b646908c1d11a23eec6294af795ee35041678a371a9611446a34f7f80e63dfa521ceef0cae18b428a821f148627ac52b8b2114362c6c61b82af195631846154a1b9dde27ac5908a57163a195c3168515043e286c50a8a431b122c647774d899b1239a433287b9195635142788a11172e30aa4f5ceef1a42087c2b48a9907022f5460e89e513d62db46c5842f176e350c5a7866508721d7c6cd8d7d188a2f3c6698ed1009e39ec6c085c317d639346908c1d03b62a6c2998ab715de220462f4aef9516392c5dd8b6f15de2e92726ce4d1b9636a26cdcc151b35350e6c5842f0a2a350a6d4cda916dd2bbe29e8a129b3734845cc8bbb183a23447838ed11b3531166908c1d04a22a641c08bd513ca35f45e78cd310ce31145778c2f156e393252acb2114aa0ffc7454eb19a42311c0cc87731d613b767778d21183a23446238a9b0a66284c4cc8fbb174a3a0459d80dd1dba2da2680cd011db13b46777861f1db93bbe6908a71183a23446238eef14c22da2777cd211dde3b4454d8533183a234479f8d2114ae2db45388ae11dde2e6460a8ed1183a2a641c08bd5174239147998b51162234845388a5716da2ba475b8ed91da230741918a17085e30fc19083891ce235346a24f3f9be62e925d0cd2114e23b4460e88d113323ca459d8b111d6e3b645d08a4f1a42295c5b68ed114e2307479f8f3316a22ea42178d6a9e7f3bbc5cc8c1517422a641c08bd51e7e30fc0df4ba99742286c50b851508922ea46fe8d7114ca330a75bcd211dde2e6460a8ed114e22a6c2998c1d11a22a641c08bd513ca285c75b8e4515c237cc53f8c5313322e947258e4d1d062c4c22e8b6f13f23c0a75bcd21183a29c47ab8b6d1a4229c45708ed1183a23446238a57190e2da2777cbbb1af635e47688d2114e2307446889e513322b847418eef1e0e2dbc58b87530b8631ca680c99b1a42307433d86971a01340e2be8f3395d23cca5d0ca3f1a4229c460e88d1188e2e845b68a5714c22da25d0cd21183a1e746084d4d96ae2d3c6a64d0192b220dc68049e993d22e8475b8d029937326c4a14e519ca22dc46424c5b92b2082c62d4bcd94a619444978189179a319c7498df693b33b1c468899915be22046cf89d91d052c5658a80e71a5132e65028a03197131a65028a0315e13716479899d1b8a1e7463449f593ea27c46e049fb8cae2ea45b58a4b0902336275aceb5183131a665a8c691521280650089fb1a953c365ea8381169e0b843af81f708c62fc45b58f0d1b8a0c8c60c8a81187229c45758b1e9e1b2fc45ea8381169e30645408d87150e3c3460482ff1b6d2c7e5708023137136de5288b271b2a282427b8cd89b2b29447498d94981337141918f2113a23b5460c8a81187230245388db716d12a065408ab71bdd396e59f806317e2102466e4e93964e0ffc7494e8d94a206cc7468e5b07fe2c7a796c47108fa263a790cc191e4230e45438f2d188d2dae5b58b5a9e4b18d45b58b5a94273b1c4688a129e3f345c4df8d10963f1ee458f4eed9cbe1fca763cc1d18323b1c4cc8eed1e3e3c9415f8e3d12e231646368c1d18323bb478f8e071cda37141c08bd517b214cc6138bc51a423b1c6578e9d08ea382c6ee8e0b01021ce4718897118b231b460e8c191dda3c7c7038dcf1b9a2fa47638caf1d3a09b457f8eed04da1f54040897118b231b460c8f1f1d2e3bfc2d08a4d169e141c6da8b5d18d6195c5d48cd895ff378457f8acf15a62b645768bb914963464134898717f2341462c8eed183a37141c08bd517b214cc6138bc51a423b1c1df84291a3e33c476b89e71de934166828b4f1d462cfc58c8b9e9d472ffc7514d1992e230647768f1f1a322d3c6784ddd9bba257c0f78dd91c522b4c5598aff1dea3b5c58c8b651afa29345908cd3020a349c32b8ba919b138f671e8bf311e62552792cc191dda3c7c7038e6d195e3a747928ff11bb933c662c8b19128d25c662c8c6d18323bb478f8e071cda3b1c6578e9d08ea2d442f08757116e2d946f08ddd149a3fbc06e85a11e4a09b44b884f7093604445a78c6b16ba33c45ac8d6c98b330647768f1f1c0e39b47638caf1d3a11d462c8ae51c16346c6ee87d5139a17846f085a11ded27367768c191e3e11d462c8e6d15ca1f547058e07139a168477bc507054e36d24e6cc191d8e3a744e68ef71bc1346e60e8c191dda3c7c7368ae51c1611d462c8e071b8a0e045ea8bd90a66309c5e28d211d8e3a744af88b703de37645698ab315fe3bd476b8de11a362f3c6a888df162e39cc52f86589ddb39b460e8be91832390c7768c1917f63ef2776cbf31dda381c60e8be91c8625e471b8b191c693bb67768de29c6f30746e2838117aa2f642998c27178a348476382af0cca3b5c77a8d7d110238a466949799c0e39b46578e9d12f2377271acc1d128e2d6a736cdc507022f545ec8533184e2f144b58e6c9bc711d460c8c591c0e3b1c74e8ae502220afc39c8e0b1bc638c471a8e371ba2271c6f080dd0a0e)))) (q (q (ReplayFast.packedGroup 6 0x399c6e28ed494a337e44c98bd5070225bc61c8a5116da27247ef8dca939322047a04fdf9bf2264c5ea838112de30e45288b6d0afa367c7ef89c91da93f7e70082a913262f541c08a5118ce3c824e4c9c91fbe2b32528cd9f13262f5452883809d172b7c4408cc894a30ffc5288c691d162c9c5b54993932635e26fccd791bf22d144408dcb1302367c6bc896f1872361c7298bc5184e14cc5488b0d13a63c8453c8a5116423bbc7474b0d988e256c5b48b0d1d6206645db8c211da92c365868e5b1c020aa40038c671daa27047ef8daf1d6a2b641578caa9bf30e045ea8e53178a309c5ec853293272f642998c27178a394a655c0e719552d166cf8d7912de284c5a2899317aa0e0461c8d871d62394c6238bc5184e29ac29982e9152237e45488c391d62274c7908c6914a937e64ad8b69033210bc0738ed518ce08f46fc81be932735e47298bc5184e2f642994b459332367c6bc896f1f363a0c7408dcb15c20374566838117aa394c5e28c27168a14ca566cc391d6a311c5b48c69176d367e4b78d9f070230e46c38bdb03de3eec4cc8acc9b3f35e47298bc5184e14cc5ea8bd8959b3a0c7408acf159a03744ad809f1b3e264c6d74e519776394266fccdf1fdd3bee4e189d712b528fe6c78d6c9feb361c76a8ff517b52b163b6849b1a4e34a43828c2a9937292c1548cd8940b28145018c9a9b2f365c7554f2d93622daa7fac8d708e23fd44e0895b0a0e3cb27fac99d1fea341c1a0895a9c8b210453b4e6789022daa54ccc0f0cae349c5918b6a9e3f12045278cd89dbb2a4424b89e499c72cac6714ab38ef22daa4ecc2ff16d532b60138b6a95f72c7457d8b191642370a578c051195a2bc24afcd2512be2acc4ec4eb19d6a29e40118f8c9e53086c7384cb983321dcc4ad4e5b9be629aa763c1b91bf127ce4f98ec69443288472d4eef9dde32e2690cd211e5131a67778c6898b73ac462d4f7f9efe3b1a796cedd1e59305660a8a991e3d275e76e89d69be734846f94e019dde3802659ceef19653f7e7ef8ec69d573bbc7554d259dde3492530cd2114c13bd67778ef49e773cec76349559dba2552788cf111d8d314e6908c529833348460c4c119dba30427c1ceef1f05322e6908c8a9f933f247634d2b9cce34aa564cac91d8d3fd676e8ff4961b34845864a5f9dde297a6abceef1aad3eb67d68ec69eaf3d5c7634f9b9a423e6a7a0cf411d8d386e7778e1a957b2af47634d9f9b3e3b1a643cd21190d33266908cc8982f3bbc60b49e99c8a27a265eccbd13d129167778a449aff3bbc6bf4dad9b5a3b1a578ceef15e12f3e5e789e89b7f3bbc6df4e539dde394a773cedd1dcd27964f28ac49b5f36bc76349b9982a26e253fcd2114fd29f67338a7c954734845514e839a423a0a740cd211d01353e51f8d4e9cff348473f4a77982a29da698cc151a6133765108cdc9a272a646894d1195323442686ca991a19342676e8d089a0f3b746834cfd953233f24c7cedd131d33ee76e8cfa97673b745d94cf39d6233ca4c1cd211d8e260c4c08e811d0603b45644a5194a22daa74fce9f1df5340e0cc8a8696bf3b1c5af8a791f1a008c6814f8b9dde2d7c5ec8533184e2f1460e8f8b15ad30767778ec71a06349256bca871872295c53c4b339dde292c5224d8f847a363a4f0cedd1a0e27845d94d17982a2bac204835d1a2d2fa67dd870717e5256e4ad8be89af726bc5dc4e9f9dde25bc74f4b1f982a2ba458f4d979e223b1a4adcb99188d3b0e76e8ec29573292c7638ab912b624245918d6d09ee397459f8d9696df3b1c47988d71b592e667c68b68955b2c846934c1586463b1a76ec79d1d8d28861288ec6942f1b9c76349e587d63b1a54cc0b71d8d34864688ec69ccf17cc7634a3f83b63b1a758c67b1d8d39467778e5093d33bbc4f449f386ba0c8c05b886715d6102478f4d5993e227cc6ac4e47974a0e945094e4397d2390a53ccec711a2311c5388a6116d13e3652b8b6c9ddf3bbc7c68c0f14f2391c7588e67147d29e67c68c0f1dde267453c4e479f1a303c7778e471cce28fa723ce471a423e346078a9907022f544f28a1711ae288476e8e4505de30545568b9916de2eec6378d7b16663722723ce4714422d5c56b4e479a423bbc54c838117aa391c3e78ad69a433e346078eef1a423ac47338a3e9a43266456b8b571f1a303c7778d21183a1e744688c471c422b7c73f8c8702b22da47338a57147e2db44e08cfa9c43348460e88d11be6266456b8b571f1a38846078eef0f3a311c54c8381153614cc4f28a1714322c6473387cf1cea28fc70f8d21183a1e7433d8a9907022f5477e8fd505de2f3a70fcedd1c3e27e46378a151b922db46bd89c913822eec5b48cfb17322e9430f8b590cda30542a28f971af9387e7c68e1f15320e045ea8a9b0a662dbc5798d79155a35ec60a8bbb179e2e945b78aad182a35f454c838108e21c5476c8c2905d230dc715880b1f253b766908c1d0f3a3b72599cd21183a23445998f071f3529e67338a3e9a93293c66c4ad79f1a303c7778a17155128864e18d21183a1e744798cfa9833306456b8a20984b309460c4eb39d66306250acf8d142a28646a44edd91e6263a7c6cf8d177635ec6bc8a9907022f5476e8a791f1a2eec6bd8d791a022dbc6a087531dde2c6c2e18c7294f329e46be8e4514863bbc6a08b1b142e) (q (ReplayFast.packedGroup 6 0x3c2469386570936251457c8e4b15f6340c6844af1979e32d45f8853315e22e944ad87731be5294e5918a530b3210e45cf494197e22bc45434c6996322c8c4e58e9f178a309c2998cb50872349c6348656936f2c645b58b2312d625545ed86651a4e31a432b4d099ca2270c4e58df31a122e940a88533140a180c65a4955938615743838955136e341a773c0d51dcd2bc60cc8f3a92d72dac4ce8ed514963fdc70082a89a4b34945ec85329a4b34946138bc49a4b25ac6924945928a25045784e4b9b3e392a53cca791cfe27047c64b3996722fc45758d309f173e2c4f44df994fe3aaa4e5cb6b1396309c2998bd91bf22d0c75a8dc5077e1ae40d48bdb1daa29bc4ec8a4b1fee13dc0df8db916fe2b844f98bf11dda2ca44fb8f210b121fb42ab8cb69b8b2d0c75a835d1b8a292c4ec89cb184e14cc5ec8df915c227cc5f88b2b13520d742d7840d1a2626fc53b49a997b628fc776815b0046256c6c389a912de25cc4ba89ad13ca3b747258b47167e285c66b4b3f967e29bc72e8a749b8b37e46e28ed4947f292c51f8b0f1cb53bb65258b2b00c63bb44bd4a3f8cb22eb45c38b29147d37164e189a101aa341a5a1c9cb184e14cc5ec8df916862c644848dc512122c646fc8c9b15522cd45258b231476272c613853317b22f545878a6b1efa397459f87c51ada0aa43f98bd71a52349c5ae8705169e2f7468684a7069e29f2686c1231aae343455e83bf13262fc26e2ced511ae270c35c8dc513422ecc68389bd0e0e2f6c7308bf110ce33f27bec4f71efa2b1264dcbad1935272e4e58b4f1b2e3c445e28e531af232cc4b68b471bf21d2c68949cb93962c646fc8b6b1d86251c76a4d9793962c646cb8bc51bf2305c6058b4316ae235c76a8b6b14762c8c5998aa90f8a35b427b87f314122f5c5a88d269b2f2ffc6fc4b51978a272c6fc8665020a2f6c77a8f7f1a492cce32c8c0f0cae29145998b231cba28245a8805f1a4d3c466fc8bc51e223aaa4e5cdf913962f146cb4dc99ca6372464249cb9d6a37e41ae8bc5182e361c4e58f2d1daa2f1460b8df91d6a394c6bc8cb312da2d1c3a58c0b16d60bfc62d8a0519b20aa45d68c791dea34441d58ae31b2a30545748a869a2332cc1ae8e531af23444105899b18b625644a88cf29a23315477a8cd907560aa46888d5693972f6c2d789cb12b60a9c722496d92da3492688c74b1a27344c1fb8d1092a325445a34c5598aa281260ac35d182a24946894f2d9d8637e67968df89cff267457080d51cfe056467d4c4f991629aa4c9c66517b537e65a18b6b1bf2292c17f89931d6a0d746278b11041e2c3c32c8321175a2e1c62482a9164e2dac6fc82ff189e2c3c5d682a912f52c9e4f48bd513322b845938b2b15a22ce46d682a9149610346b68bdb1d1a363a6d6cd21011a05646d6852d19ca29ba593cbd5168628245f88b27140e345c30f8b3996ba026c59c84e717b9313e7288993189e264c75a8c6717b616bc58f8c6717b6264c52b8c8b14f229ac61c8bc51d3d313e5488533184e2e945e28df31d623a7c61c4b1f99162c7c5358a87178a3a7a633cb6b1bf20bfc6ca8df91e42319c70082a893272dac6fc82ff14962bf45a18b2313262c644fd8c4f1a4e19946db8f21047a2c546b682a909ee2eb45bd8dff15f22aa47398dc3097e2bcc5118d5c9bf339445b58b431daa37e47498ed51fde3c345ec8533184e2f144d58ed51bf23fbc7868bd90a66309c5e28d2316d6295474f8a8693573ad4530895b1d3e361a749ca910a66309c7f78bc51d26309c5e28a6112b63a7c6c34e939d6a2c8c4848e9f1b0e2a1c4ad8e8d190e2eb456d8b0f174929564848b191646294c52b8a551d262b146078b0e9e1b3b545b58a531bf2235c5ea8f0d17aa3b547f78df911e6267446b8b6b15c2298406a8e7f12b6263c0468d870e2a26ac4d38a6f144226e45f88b6f165612dc52981f706ce34f428a867903aa38745bb89f11402386a5b7cbdd0246026c5b74f0d9d6a2c8c58c89091e1a398459f8bf11d8e048c0aa8d1093732bac20489b89d8f2f743af8a991a4e39c424d817906721f147498f210fba3b1a786c90916322c8c5ea8b9f1cba3c3432c849b17ba39c46948123166a2d745b74df99bf22f6a7f7c99911ae23cc7fa4c878ee6321a7fac199138233ea4c9cb6b1646399c5258d2316862f6c58c89931fea399c6138c8b0a6629ac5488b0f172a3c7a7facbc51fea3fbc5b58e6714963fd45a88b1916d6399c73887c515723aaa7f7cb511ce212fc3e28d6d055213dc3f981bf1aae39747f78e1117ae2dfc3a58b3f1e42349c6948a670fba2d3c5a08d0d082e358c5374cdd81ba256a5a8c659175a2e1c7f78a3f855228fa7facbdb132624245918a3b16323fd45a88b2316862f6c32c8c0f0cae33746fc8a4b1a4e282402f8e5c9feb2c3c7388e9f0f8a3fd45258d6d09ee1fcc6de8e5d1c322f5c6938d2900be1c147428a57185533765d682a90cb22c8c5ed8a531e3e39747fa8b3f00c626ac5f884c119b9264e728890917b227a42998c8b174a2c3c5d682a91e3e37e676a8be911ae23cc238898e9b3f367c4b78df913262f541c08c3916be3ad46348a5113a227247908bb71b952946634865713262f541c08df912de30e45288b5f1d6a26646bc8e53178a309c2998d871b3e2a1c4ad8e8b1b962c6c1578aad1e4a) (ReplayFast.packedGroup 6 0x30043b180111d3e372458b87531ab1272e63c8e9f1b912e564d78bd90a6627a44fc8b9514e2309c5e289cb121206747c1892f0cb23aec5018a7293972f642998c27178a272c5d28acf14252e564d78bd90a662e545ec85331382309c5e249c1938224245ad49c193d2270453e8dc90ea631e45c3801117cd27065ec85331426272c5d24b95984e2f145ca8b571ef22fcc4e08a7d1b922c5c3a988f313d227e44cc8ff51d66321c56d8f5917492e565ec8533184e2f144f48acf142627045d28bf3161e2e546a44adf97b214cc6138bc515be372458b875318f2303c5c38c010ec600446ac4adf93422b7c53e8cc91ca23a0a6accd5913fa35fa74fca7d1d3d39ce0cc8b9893f727ec4848b5a93f727ec5e28e731d8619644d98a4493f727ec53e8dc918f2297c32c49fb97b214cc5098ba5161e297c32c4ec3933227ec7614e73963239cc5ad86031d853a7e74f899915be3e6c6648eab1e823dfc3528de10a9129ce5398d7a9d7729f475d8dc89407311c4cc8bd90a66284c5018ba516d2083c7c68c6f03323e6c6e44acf93d229f46e4875318f22e1c0088be6938326645018eb3033227047418acf1d56260c6d749af97b214cc54489af14e2309c5e28e471ef22fcc4ec899e9c8f392c5ec8533184e2f147238b0f14be19624cfc99f14063acc4e88c2512ae3aaa612cc2517aa27047418e8101da2b22501c0dd0ee63a02544ce4b14062a224d7c9af1c962f642998c27178a281472389cb16ae1f3c484819d179e2ee453988f319720bbc4c74ec3979e3b0c5f98a4b164628ec58c8bff16662c3c7388c4f1efa1f147218a091ada19945d549fb96462c6460789fb0cae2fcc69389550872390a4e5cb0f14be1962723cbd90a6628147238eaa9ccf2fcc5e789c30d7226844f08d071ca306647594a059a4a2812723ce471ca12f560cc8c2493d32f544f44bd997aa2f625e7cbd5179d2e965d28e509b932f545ec85331b92309c5e24d259a4a2f565ea8e6707013b5653e8f9a9ccf399c76a89cb195a32d42998c27178a3a7c61c8d87133a29e26c3cd8714be19626c3ce51139632b465a85331cce3b546138bc51d3e361c65c8df3161e2e924ecc3a51d55399e73389d912f638041544cad995a399c53f8bdb1daa25ec70082a894ff32b453f8e671632294c5b54bdb995a2f6c5878eb514f230e474f8bc501aa396a5edca5f0cb129e675a85fd14f129fe53f8bdb191637e45e28a6b161e297c32c4df997b6272c6fc8cb51cce3c245d682a917d23e8476a8e9f1b0e2a8c7554f09939637e465a8a7f17b63c246298e9f1f7630e27d0cfa11ccd2fa67d08be89bf3394453f8bdb1cce14cc6138c8b178a2e945878bad055237e475a895b1872361c7dd8eab15463b5478f8b6a9547266455181ef159e3a047d68cdc92b714cc6138bc51d3d37e62998c27178a37e45ed4a7f97b6272c656899d196a3ad42998a7f184e2f14755499d92122daa733ce511cce3b544ce89cb12b6265c4e18b6b197a27a45488bd50a66309c5e28cad1a4239444e58e671daa256c4e18cbd152214cc6568b6b15fa27044cb8b2316322a1c7338ed512b6270c5488533184e2f1474f4a879b0e2a1c65c8b1d1be62e94587865913ea27fc6df4d219d6a17f406a8d2115c2304453c8df3167619641908c39174a338c6248c19041e2ce2608ce671daa17f46088b0f1e123a7c5638d871df62a424adc9cb12b6399c76a89cb13ae14cc65a8e7f1d6a3c944b5495b997a2a442998c27178a256c7288e7f1d6a309c58c8cad178a399c76a8cb91be62e945878a9917b6314c78785e31de93c3e73f8eb5195a2c645878c0f0cae3c3c782495b9d3e361a782cf051646349a54cc439153139fe7338ed50bfa39fa4ebcc27178a275c5b58e671daa24244b549d79d6a275c74f8d8693af399c76a85fd13ae256c7338c111da9399e4e58e67197a2a445598533184e2f1466c82a9175a2c3c5638f0899b3399c5b589cb197a2acc5258cd89ccf399c75a8a61160e2f6c7ab895b1b0e10345b582ff1d3e2f1472d89fb161d3c267848dc8960f399c75a8a61160e2dac7588f8b1496272c65a8ab319b20aa45d68f491bdd3e2e2998c27178a3a7a758cc391b0e3ac44ad8f8b1e762fc460e8bc505fe28fa583cb6b14960bfc5838bad05523362583cb6b05fe292c58387c51ada38041544b0796d60bfc5878a4b139639c45838e5f16d60bfc7338eb51a562f1460b4e5f9cbe2b1c5ec8cb510ee2fc466c8abd1aad397e5258e5f0fe633626abcd5705512b1e7288533184e2e945e28a1314fb22047554d2b95c22c3c5358e5b122e0c5c1a78d2b14fa2b1c3898d4e982f305c6c38a6112be256a733ce671dce2dac4d88d229dcf3b9c5ed8439128e2daa773ce671dce2dac5258cdf1cba2dac11e8f211496399c4db8b6b14962c8c5aa8e671cbe21dc6de84f719b126de3f98cd89cbb35b41548bad1cb9337e5b589b11cce348a6decdbd19bd3b9e51d8b6a97572eac69349fb94962eb41548ff69cbb251c58c8b2314962c3c7398f7d028239724a3cb19128d348e7288b1916d62c8c5258d23139632d45998533161e2e947be8c8b14122f6c33289fb1a4d25ae4b58b6b1396270c4aa8bdb1dce3ad45918b19136e31a45788bad153210e45e78e8d12812bc67288d8712aa2f6c4e58b0f11e62bc458c8e730872))) (q (ReplayFast.packedGroup 3 0x29f475d8dc9125e2f3458b8f2914893de67bc8b0e9be72f642998df3174a309c588820f178a3b546378dc8951326bc5448ae117b214cc7558c2717893aae75589d912ae3f22527ca4f0cb22eb41548ff712f635c45248a4497332e646234f2990723ca2637cc6f0ea6303c5c38c010ec600446ac49af935e2e5453889fb16322d5c3e78909033a2f3c5398c471342270c35c8d0713c239ca58ccbd90a6627ec6138bc516323a7c63c8a5f0cb131e65ec8533184e2f1463c8a0314fa372274fce9f1b921d4c63c8c0f170e30043b180111ab129c65388adf16ae3de47ce8e6695bf2f642998c27178a2b7c4e58c0f170e) (q (ReplayFast.packedGroup 1 0x37246928c549b93372453e8a13174a3de452f865893d32a244d78a6113d237cc06a840d00462e645f98e43149e3de45ec8533184e2e945e28a1313f2) (ReplayFast.packedGroup 0 0x27a45448b2f135e29847258bff1be603540118b9917e62f642998c27178a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040182019000004000040480000000060400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040182019000004000040480000000060400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    exact eq.mpr (j4.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ _s 31 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j20.mpr trivial)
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
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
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
  exact peel_all [8,34,47,58,65,66,103,106,114,134,156,159,160,169,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b32,b33,b51,b53,b57,b67,b78,b79,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
