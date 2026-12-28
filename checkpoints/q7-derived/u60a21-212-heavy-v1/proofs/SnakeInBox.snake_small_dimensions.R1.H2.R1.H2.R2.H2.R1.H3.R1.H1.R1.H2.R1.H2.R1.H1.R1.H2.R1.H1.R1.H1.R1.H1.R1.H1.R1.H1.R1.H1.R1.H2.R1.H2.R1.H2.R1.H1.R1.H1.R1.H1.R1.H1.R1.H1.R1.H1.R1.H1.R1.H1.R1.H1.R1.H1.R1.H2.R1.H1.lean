import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 107212249784323)) (leaf 56171187)) (.fork (leaf 4243837) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1129071441495734758279226654792)) (leaf 123710025162911)) (.fork (leaf 53959077) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 72018481422339)) (leaf 127005875314855)) (.fork (leaf 4571549) (leaf 24740957921293))) (.fork (.fork (leaf 4538779) (leaf 4309291)) (.fork (leaf 55401045) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 673482905652448238364382052364)) (leaf 46843117578)) (.fork (leaf 575) (leaf 4456897))) (.fork (.fork (.fork (leaf 55450203) (leaf 140204577906811)) (leaf 57269049)) (.fork (leaf 665) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 22541666164741)) (leaf 4260105)) (.fork (leaf 464449839883) (leaf 38521659407))) (.fork (.fork (leaf 44964896879) (leaf 4235779)) (.fork (leaf 99509627953173) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4292989)) (leaf 43432789811215)) (.fork (leaf 1010214688548219814063071363096) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4292893) (leaf 657)) (leaf 4301323)) (.fork (leaf 140204713140347) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 106115557138605)) (leaf 4571547)) (.fork (leaf 127007083520135) (leaf 125906229502117))) (.fork (.fork (leaf 4506083) (leaf 4227441)) (.fork (leaf 4407759) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 30239724216359)) (leaf 629)) (.fork (leaf 4276565) (leaf 136904298930389))) (.fork (.fork (leaf 4587983) (leaf 4555191)) (.fork (leaf 123709622493385) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 836910939368709853920291733522)) (leaf 69823350956087)) (.fork (leaf 4227417) (leaf 452637237995))) (.fork (.fork (leaf 107211712913411) (leaf 47245819920)) (.fork (leaf 4440531) (leaf 69827243663455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4227369)) (leaf 58006419)) (.fork (leaf 53330676293661) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 42817151055) (leaf 54499815)) (leaf 139104127393965)) (.fork (leaf 48856629288) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 121510330736797)) (leaf 111610833232003)) (.fork (leaf 113809185431687) (leaf 87421577519247))) (.fork (.fork (leaf 4571561) (leaf 117110136316053)) (.fork (leaf 114912724033613) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 53332287348821)) (leaf 130304007577645)) (.fork (leaf 990414902064898750246514917392) (leaf 4456873))) (.fork (.fork (leaf 57285435) (leaf 62128917192781)) (.fork (leaf 455456154355) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 29139004465157)) (leaf 4456943)) (.fork (leaf 52212482138) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 55614063) (leaf 4555265)) (.fork (leaf 4391267) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 130306155323469)) (leaf 136904298930377)) (.fork (leaf 4391239) (leaf 4440565))) (.fork (.fork (.fork (leaf 4260137) (leaf 56924943)) (leaf 4506085)) (.fork (leaf 138003407855771) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4555261)) (leaf 250)) (.fork (leaf 22541129293829) (leaf 440556167885))) (.fork (.fork (leaf 112706183635021) (leaf 1010224360840251973481186525208)) (.fork (leaf 668530540958600925356459376646) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4522395)) (leaf 141304224555201)) (.fork (leaf 14844279480323) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 94018647187587) (leaf 99513654550581)) (.fork (leaf 80814775779332) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 713101823203226734181224775704)) (leaf 34637770743823)) (.fork (leaf 11545476112387) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 7194383321030331514884) (leaf 53401953)) (.fork (leaf 965653078595662189055595044870) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 14844950634499)) (leaf 87420906365063)) (.fork (leaf 42334217707533) (leaf 133))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 140200551833759)) (leaf 1267728283084220674327277207680)) (.fork (leaf 583) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 117110136348821)) (leaf 85214231765019)) (.fork (leaf 68727060930605) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 450892194535) (leaf 4571563)) (.fork (leaf 767577834835439090877182820374) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 31338833174537)) (leaf 4276521)) (.fork (leaf 99515801968661) (leaf 451160662759))) (.fork (.fork (leaf 435992208065) (leaf 56351433)) (.fork (leaf 4424149) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 18144022454287)) (leaf 91819355463811)) (.fork (leaf 123709085556881) (leaf 4407707))) (.fork (.fork (leaf 69827243728991) (leaf 66524279119913)) (.fork (leaf 4391279) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 42334217674757)) (leaf 4530727)) (.fork (leaf 58203051) (leaf 44025258081))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 103916265447477)) (leaf 65426915254343)) (.fork (leaf 4473315) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 443777786579)) (leaf 55056939)) (.fork (leaf 641) (leaf 54628696190))) (.fork (.fork (leaf 134702591025205) (leaf 4456919)) (.fork (leaf 4276567) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 99509359386645)) (leaf 822024830477183337389646970892)) (.fork (leaf 117111747322053) (leaf 139104127590573))) (.fork (.fork (leaf 128108608430249) (leaf 136905641074869)) (.fork (leaf 86322065793051) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 1158785629363652716749034913876)) (leaf 140204444672231)) (.fork (leaf 53331750035473) (leaf 123709890863261))) (.fork (.fork (leaf 120407060602907) (leaf 141304224768245)) (.fork (leaf 4342025) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 72019286745091)) (leaf 4587989)) (.fork (leaf 851768033450251791294590943256) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 470893077275) (leaf 53332287348761)) (leaf 46440415236)) (.fork (leaf 4424105) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 112707257475149)) (leaf 103915996995637)) (.fork (leaf 4235779) (leaf 5014111))) (.fork (.fork (leaf 4571585) (leaf 5021748)) (.fork (leaf 1010224360840251973481320841240) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4571575)) (leaf 51944013910)) (.fork (leaf 1049843277800734667185862017064) (leaf 470624609051))) (.fork (.fork (leaf 4456857) (leaf 61027123585039)) (.fork (leaf 437603017411) (leaf 2698708711537573147103288501221146424141955106)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4374849)) (leaf 56138415)) (.fork (leaf 437334549187) (leaf 4473299))) (.fork (.fork (leaf 53565813) (leaf 18144022454295)) (.fork (leaf 1247920940039705215139034103928) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4292891)) (leaf 906244044492244896076461097006)) (.fork (leaf 4587981) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4374829) (leaf 55531042086981)) (leaf 435857973953)) (.fork (leaf 1163737994057491022556762914902) (leaf 58384687)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 53762445)) (leaf 4596271)) (.fork (leaf 4432411) (leaf 139104933028021))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 62128917192783)) (.fork (leaf 4506061) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4358443)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4456839) (leaf 4243757))) (.fork (.fork (leaf 99513654485029) (leaf 57731139264581)) (.fork (leaf 1044890913106887354177939357734) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4276569)) (leaf 807196751205625974773244248070)) (.fork (leaf 16079734143533146123) (leaf 62129722662957))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 141303956119745)) (.fork (leaf 911196408632676376074215096368) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4211019)) (leaf 45501833335)) (.fork (leaf 51407077454) (leaf 56498907))) (.fork (.fork (.fork (leaf 4538837) (leaf 56515293)) (leaf 470758843163)) (.fork (leaf 473577759523) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4587987)) (leaf 4399639)) (.fork (leaf 141304358969569) (leaf 69825364353055))) (.fork (.fork (leaf 48453926946) (leaf 1247920940039705221737177612408)) (.fork (leaf 69825364418591) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 985462537371051437238592258062)) (leaf 4588001)) (.fork (leaf 4440475) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4555257)) (leaf 141304224751809)) (.fork (leaf 473846227747) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 99509896421429)) (leaf 599)) (.fork (leaf 4325697) (leaf 4505987))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 55777923)) (.fork (leaf 52229017165851) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4555237)) (leaf 35737953542169)) (.fork (leaf 444985893593) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4243787) (leaf 53975463)) (leaf 72018749874179)) (.fork (leaf 4555201) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 69823216607263)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53823291506) (leaf 141304358985967))) (.fork (.fork (leaf 55220799) (leaf 8246941245443)) (.fork (leaf 58186665) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4571571)) (leaf 436126442177)) (.fork (leaf 95115071037453) (leaf 62129856700463))) (.fork (.fork (leaf 100616656707719) (leaf 85221614641283)) (.fork (leaf 1129071441495703231432567619656) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 141304224768237)) (leaf 1143928535577245169356555534414)) (.fork (leaf 18143888236565) (leaf 134702322327605))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4374825)) (.fork (leaf 98416693764227) (leaf 127007486189767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4325753)) (leaf 4440573)) (.fork (leaf 105014032031895) (leaf 478410187567))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 931005867666333557036501762104)) (leaf 463241732871)) (.fork (leaf 935920755438411884356153589818) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 53025075)) (leaf 134705544077493)) (.fork (leaf 1143928535577249675705230868558) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4292987) (leaf 14844413698051)) (.fork (leaf 141304358772929) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 15971647750865510403)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4243795) (leaf 64328208916533))) (.fork (.fork (leaf 4325659) (leaf 4391255)) (.fork (leaf 35737953558581) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4309347)) (leaf 4210991)) (.fork (leaf 631) (leaf 4506027))) (.fork (.fork (leaf 31339772813353) (leaf 136903761928345)) (.fork (leaf 4210987) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 469148033815)) (leaf 4325661)) (.fork (leaf 4276537) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4276581)) (leaf 24740957888517)) (.fork (leaf 4432411) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 643)) (leaf 841863303177095435342177665044)) (.fork (leaf 4522497) (leaf 4538829))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4342113)) (.fork (leaf 53778831) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 1109271653573455062323789299776)) (leaf 4473241)) (.fork (leaf 53332689936415) (leaf 4260217))) (.fork (.fork (leaf 25841275035655) (leaf 4489627)) (.fork (leaf 4424161) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 66528305913909)) (leaf 69827243728959)) (.fork (leaf 747768376060085868192602570766) (leaf 4538781))) (.fork (.fork (leaf 4489697) (leaf 66528306044981)) (.fork (leaf 35736342749201) (leaf 4292897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4538849)) (leaf 1143928535060736335292688089166)) (.fork (leaf 623) (leaf 54483429))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1188490447982663666200514658400)) (leaf 4227357)) (.fork (leaf 56908557) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4440501)) (leaf 101717107974313)) (.fork (leaf 4325729) (leaf 53328528777233))) (.fork (.fork (leaf 58384741) (leaf 4538835)) (.fork (leaf 434515632827) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 58219437)) (leaf 4407719)) (.fork (leaf 48051224604) (leaf 139105066262651))) (.fork (.fork (leaf 114912723574861) (leaf 54335955)) (.fork (leaf 52883652708) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 120406926254107)) (leaf 911196409186092209084383756336)) (.fork (leaf 4588027) (leaf 4243755))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 69827109511255)) (.fork (leaf 464718308107) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 767577834835439091427274276902)) (leaf 53332555767885)) (.fork (leaf 141304358985951) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4563499) (leaf 138003542139035)) (leaf 4309293)) (.fork (leaf 101716973494325) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 58039191)) (leaf 4456953)) (.fork (leaf 123709890896077) (leaf 4473271))) (.fork (.fork (leaf 138003407790235) (leaf 62129722466349)) (.fork (leaf 4325759) (leaf 4276489))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 34636696870927)) (leaf 469282267927)) (.fork (leaf 51132995575877) (leaf 4342033))) (.fork (.fork (leaf 43756789853) (leaf 68725718491165)) (.fork (leaf 4309265) (leaf 891386950410734484999266664520)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 118207768879239)) (leaf 74225826193411)) (.fork (leaf 1188499817268455153417153937504) (leaf 432904823479))) (.fork (.fork (leaf 4374801) (leaf 128108608643239)) (.fork (leaf 53332690001951) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4440571)) (leaf 62129454227497)) (.fork (leaf 4210971) (leaf 4407751))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 106115288703129)) (leaf 4522465)) (.fork (leaf 130) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 68726792429613)) (leaf 4596271)) (.fork (leaf 4489725) (leaf 54319569))) (.fork (.fork (leaf 49796268086) (leaf 4473223)) (.fork (leaf 5014110) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 141304358772959)) (leaf 87421443301511)) (.fork (leaf 44) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 136904835915977)) (.fork (leaf 68727329169461) (leaf 985452865374135659451705769998)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 54843921)) (leaf 871577492225609516479488393296)) (.fork (leaf 68727597867061) (leaf 50467438656))) (.fork (.fork (leaf 4325683) (leaf 4391243)) (.fork (leaf 98) (leaf 61027123585067))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4424089)) (leaf 45631544647683)) (.fork (leaf 57662313) (leaf 1223161534459014884901141201006))) (.fork (.fork (.fork (leaf 4325757) (leaf 4456849)) (leaf 4391281)) (.fork (leaf 101716973658265) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 69827109511223)) (leaf 4571537)) (.fork (leaf 4456905) (leaf 4440499))) (.fork (.fork (leaf 136901614280873) (leaf 66528440164439)) (.fork (leaf 57645927) (leaf 112705378295821))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1049843277800703140339202981928)) (leaf 114912858317001)) (.fork (leaf 53330676293663) (leaf 4440549))) (.fork (.fork (leaf 52228882915343) (leaf 990414902064898750246649135120)) (.fork (leaf 4227373) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 119311441666201)) (leaf 25839664226311)) (.fork (leaf 655) (leaf 4292961))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 136903762043081)) (.fork (leaf 4522397) (leaf 4374835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4243741)) (leaf 4260193)) (.fork (leaf 4276503) (leaf 4571545))) (.fork (.fork (.fork (leaf 4506029) (leaf 87421711769627)) (leaf 53582199)) (.fork (leaf 4211023) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 4342101)) (leaf 58383297)) (.fork (leaf 57105189) (leaf 4555189))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4276563)) (.fork (leaf 24740152582149) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4260159)) (leaf 4260161)) (.fork (leaf 4530727) (leaf 4243813))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 841863304062557166928214392852)) (leaf 851768033450220264447797690392)) (.fork (leaf 35738356211759) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53332555702301)) (leaf 103915996749877)) (.fork (leaf 4522431) (leaf 99513654517813))) (.fork (.fork (leaf 35738356211743) (leaf 4211015)) (.fork (leaf 4497955) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 114912724066501)) (leaf 639)) (.fork (leaf 461496689413) (leaf 55990941))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 33538661785629)) (leaf 58384669)) (.fork (leaf 4243835) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4366867)) (leaf 56892171)) (.fork (leaf 66527500738601) (leaf 476665144109))) (.fork (.fork (leaf 4538769) (leaf 467805692693)) (.fork (leaf 99517413531813) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 139104664461493)) (leaf 4210999)) (.fork (leaf 140204578660475) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62127843418129) (leaf 43488321625)) (.fork (leaf 80823433846787) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 58384705)) (leaf 727958917284696619459446849542)) (.fork (leaf 76425118900227) (leaf 4374793))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4358465)) (.fork (leaf 124808194449539) (leaf 48932092846089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 123709085556937)) (leaf 4555181)) (.fork (leaf 4358513) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 123709085573321)) (leaf 87421577486363)) (.fork (leaf 55073325) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4505991)) (leaf 53942691)) (.fork (leaf 443643552467) (leaf 57252663))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 452771472107)) (.fork (leaf 4309361) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 140204578889967)) (leaf 4522491)) (.fork (leaf 4292907) (leaf 58384765))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 476799378221)) (.fork (leaf 635) (leaf 128107668971721)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4571583)) (leaf 4424093)) (.fork (leaf 118208171548823) (leaf 226))) (.fork (.fork (leaf 17043571204103) (leaf 99513654485043)) (.fork (leaf 54876693) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 105014032031887)) (leaf 955748349207967563039883952259)) (.fork (leaf 647) (leaf 57826173))) (.fork (.fork (.fork (leaf 58384681) (leaf 4489665)) (leaf 55433817)) (.fork (leaf 91818818592899) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 61027123585063)) (leaf 1054795642494563965795006758954)) (.fork (leaf 53332555767837) (leaf 29140078338053))) (.fork (.fork (leaf 4407791) (leaf 460288582399)) (.fork (leaf 645) (leaf 4374837))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 56875785)) (leaf 4342043)) (.fork (leaf 1079557465668652625655670014100) (leaf 4456929))) (.fork (.fork (leaf 53926305) (leaf 4538755)) (.fork (leaf 792339658304644129070137081888) (leaf 4260111)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 112713163448397)) (leaf 4473301)) (.fork (leaf 140204578824383) (leaf 112706183602245))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 130305886822477)) (.fork (leaf 52822711) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 46574649350)) (leaf 443509318355)) (.fork (leaf 4571573) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 1105924)) (leaf 136903762026697)) (.fork (leaf 101716972740661) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 23641312026627)) (leaf 55958169)) (.fork (leaf 56187573) (leaf 53188935))) (.fork (.fork (leaf 4374827) (leaf 742796666782183246296282071052)) (.fork (leaf 139103053652125) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 53331750395921)) (leaf 114912724066449)) (.fork (leaf 64328477483107) (leaf 95110776053773))) (.fork (.fork (leaf 53330676293657) (leaf 106115691372703)) (.fork (leaf 69827243729007) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4506057)) (leaf 112713566560333)) (.fork (leaf 58384693) (leaf 54893079))) (.fork (.fork (leaf 53017886822) (leaf 53746059)) (.fork (leaf 1015176725534081272640691126410) (leaf 44531361898505))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 625)) (leaf 106114751766673)) (.fork (leaf 4334095) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4227393) (leaf 585)) (leaf 4407803)) (.fork (leaf 4506001) (leaf 4456895)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 66528440164409)) (leaf 4391251)) (.fork (leaf 122609976598687) (leaf 55810695))) (.fork (.fork (leaf 40132468775) (leaf 698225385127853240133640929290)) (.fork (leaf 141304358985975) (leaf 55237185))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4563499)) (leaf 122608365592731)) (.fork (leaf 50601672770) (leaf 463107498759))) (.fork (.fork (leaf 106115288719541) (leaf 472369652513)) (.fork (leaf 56531679) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 135805726941411)) (leaf 473980461859)) (.fork (leaf 35738356228129) (leaf 4407687))) (.fork (.fork (leaf 56548065) (leaf 1158778375661147563935220793428)) (.fork (leaf 134702322458677) (leaf 127008828350631))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 103915728511021)) (leaf 127008023060679)) (.fork (leaf 141304224751841) (leaf 747768376060085868192602603534))) (.fork (.fork (.fork (leaf 4424193) (leaf 136904835899561)) (leaf 792339655980340863884071403552)) (.fork (leaf 58384761) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 86322064891931)) (leaf 99513654485013)) (.fork (leaf 53332690018391) (leaf 113810124955783))) (.fork (.fork (leaf 4391269) (leaf 139103053717709)) (.fork (leaf 139100905971885) (leaf 4407723))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 649)) (leaf 131407277777123)) (.fork (leaf 58384725) (leaf 4391257))) (.fork (.fork (leaf 56367819) (leaf 15976151900248694787)) (.fork (leaf 121509793341517) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 125909316690019)) (leaf 136901614280857)) (.fork (leaf 121509793800269) (leaf 124808731320451))) (.fork (.fork (leaf 22541129293831) (leaf 4473289)) (.fork (leaf 58384717) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 16084304263614980227)) (leaf 120407194820635)) (.fork (leaf 136905641205941) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4407779)) (leaf 121510062301261)) (.fork (leaf 85214231748619) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4440525)) (leaf 4555235)) (.fork (leaf 4374813) (leaf 472235418401))) (.fork (.fork (leaf 18143082831881) (leaf 475322802985)) (.fork (leaf 827006209981051255601953816590) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1247920940039705221737177874552)) (leaf 445254361817)) (.fork (leaf 53008689) (leaf 4227453))) (.fork (.fork (leaf 4571523) (leaf 48185458718)) (.fork (leaf 72019286728707) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 99517815234611)) (leaf 455590388467)) (.fork (leaf 136901614297269) (leaf 460154348287))) (.fork (.fork (leaf 4276601) (leaf 757673105447744466510940487698)) (.fork (leaf 4555247) (leaf 1267728283084220674327277469824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 87421577420827)) (leaf 69823350956063)) (.fork (leaf 453979579121) (leaf 4227345))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4260113)) (leaf 106114751766697)) (.fork (leaf 99517816021045) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 125908377215173)) (leaf 66526426882133)) (.fork (leaf 4407767) (leaf 41743278143))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 172)) (.fork (leaf 615) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 445120127705)) (leaf 448073278175)) (.fork (leaf 464852542219) (leaf 4424081))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4473257)) (leaf 4243739)) (.fork (leaf 1059748007188411278803332268172) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4465183)) (leaf 123709890928845)) (.fork (leaf 448207512287) (leaf 17044242358287))) (.fork (.fork (leaf 4440533) (leaf 43085619283)) (.fork (leaf 4587977) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 454113813233)) (leaf 140202833862815)) (.fork (leaf 4489679) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 473711993635)) (leaf 97318390243373)) (.fork (leaf 55530505150469) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 113810124972175)) (leaf 990414901474535384244131266576)) (.fork (leaf 25840603750407) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 4227337) (leaf 141304358969537)) (.fork (leaf 4301323) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 577)) (leaf 53330676293649)) (.fork (leaf 688339998553290462583100424198) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 476933612333) (leaf 440690401997)) (.fork (leaf 69826572574767) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 34637770743847)) (leaf 53331750412365)) (.fork (leaf 4538777) (leaf 69825498701903))) (.fork (.fork (leaf 130307497500845) (leaf 141303956185305)) (.fork (leaf 55253571) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 58384671)) (leaf 61026049810447)) (.fork (leaf 469013799703) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 53598585) (leaf 7129)) (leaf 125909315919971)) (.fork (leaf 4497955) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4260209)) (leaf 653673446877058986333161201670)) (.fork (leaf 58022805) (leaf 56335047))) (.fork (.fork (leaf 47832447049751) (leaf 69825498701855)) (.fork (leaf 68726792233005) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 136904835915945)) (leaf 4358525)) (.fork (leaf 1247920940039705221736103870584) (leaf 4391245))) (.fork (.fork (leaf 16079800114231795843) (leaf 141304358985919)) (.fork (leaf 123710025162959) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 47380054034)) (leaf 119309428007063)) (.fork (leaf 4276535) (leaf 4243797))) (.fork (.fork (leaf 140202833862871) (leaf 4440451)) (.fork (leaf 48934106603603) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(limitC h true)⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 136903762043093)) (leaf 136904835801289)) (.fork (leaf 55528894341157) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4489723) (leaf 49259331630)) (leaf 41877512257)) (.fork (leaf 747768374289135386171611070478) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 140202699514015)) (leaf 4325755)) (.fork (leaf 136904298930329) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 57056031) (leaf 681)) (.fork (leaf 29140078370853) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 55040553)) (leaf 461765157637)) (.fork (leaf 139103322218653) (leaf 58384657))) (.fork (.fork (leaf 139104664330421) (leaf 1109271653573446052925511303232)) (.fork (leaf 54532587) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 4489631)) (leaf 118211393167559)) (.fork (leaf 85214097530891) (leaf 467671458581))) (.fork (.fork (leaf 54663675) (leaf 4243789)) (.fork (leaf 121509793849421) (leaf 22541666164743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 447939044063)) (leaf 136905775440087)) (.fork (leaf 53205321) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4407695)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424129) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 5021876)) (leaf 653)) (.fork (leaf 45636067449) (leaf 4334095))) (.fork (.fork (leaf 122) (leaf 125907840344261)) (.fork (leaf 35736342732817) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4366867)) (leaf 58384685)) (.fork (leaf 127008828317795) (leaf 4522489))) (.fork (.fork (leaf 122606218076303) (leaf 4506063)) (.fork (leaf 100615985488007) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 464584073995)) (leaf 112707257376845)) (.fork (leaf 1158785629363652716749034520660) (leaf 4211027))) (.fork (.fork (leaf 135805190037703) (leaf 68725987057741)) (.fork (leaf 46732801122309) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53221707)) (leaf 99509896388659)) (.fork (leaf 4391295) (leaf 442032743119))) (.fork (.fork (.fork (leaf 54696447) (leaf 112705378295877)) (leaf 4268551)) (.fork (leaf 4276533) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4268551)) (leaf 1049843277800734667185996464168)) (.fork (leaf 57613155) (leaf 43354087511))) (.fork (.fork (leaf 109411004637315) (leaf 1208304440598833875863278518376)) (.fork (leaf 54494462076) (leaf 53332690001999))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 112706183602251)) (leaf 39035280089091)) (.fork (leaf 99516339658901) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 4407775) (leaf 38655893521)) (.fork (leaf 1104319288879598739917588643902) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 437468783299)) (leaf 4440493)) (.fork (leaf 58399683) (leaf 53328528793617))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 100615582834823)) (.fork (leaf 139103322218701) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4358445)) (leaf 4407783)) (.fork (leaf 4473321) (leaf 4227433))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 871577492225609516479219892256)) (leaf 54680061)) (.fork (leaf 4555177) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1010224360840251973481320742936)) (leaf 52231030431771)) (.fork (leaf 4211071) (leaf 4456911))) (.fork (.fork (leaf 55531042021381) (leaf 53002939)) (.fork (leaf 54303183) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 85221748859011)) (leaf 454248047345)) (.fork (leaf 4555179) (leaf 4276531))) (.fork (.fork (leaf 54352341) (leaf 55827081)) (.fork (leaf 4342093) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 737863646672391243276268879882)) (leaf 671)) (.fork (leaf 4407711) (leaf 116008879808643))) (.fork (.fork (leaf 123709622493337) (leaf 56711925)) (.fork (leaf 4489643) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 461630923525)) (leaf 4407743)) (.fork (leaf 68725718556701) (leaf 466194883345))) (.fork (.fork (.fork (leaf 51809779796) (leaf 95115071037483)) (leaf 122606218076311)) (.fork (leaf 871577492225609516479488393248) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 57629541)) (leaf 452368769771)) (.fork (leaf 120406926319643) (leaf 51132995575837))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4522493)) (.fork (leaf 68725718556749) (leaf 4440477))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 58384737)) (leaf 931005867666333555936184696888)) (.fork (leaf 112713566101581) (leaf 55417431))) (.fork (.fork (leaf 62129856913489) (leaf 55024167)) (.fork (leaf 940910596906454227163330347068) (leaf 653673446877058986332691415044)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 51129505521691)) (leaf 1084509830362490931463398277174)) (.fork (leaf 112711552868493) (leaf 679))) (.fork (.fork (leaf 4292909) (leaf 80823165411331)) (.fork (leaf 57088803) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164454a4b2984de2a52593c60908660c72592c655152d2c8e1ae8a96964300f454b4b1f91ea2a5a58ec5f5152d2c6e16e8a9696332a5c016825c936726cc54b4b17952e18ac12e4b158b922a5a589c719152d2c462128a96961f044c54b4b0d8fe22a5a585c1d5152d2c261aa8a96960f2a5431d8a96960b2a541858a9696071e0c54b4b01952e126c54a4aff952e05e454a4afd952e21a454a4afb952e15c454a4af9952e1b0c54a4af7952a0f0454b4af5952e02cc54a4af3952e231454a4af1952e174c54a4aef952e10bc54a4aed952e23ec54a4aeb952e08dc12e4ae9952e1acc12e49a393462a5a573ca9704922a52572c3cf152d2b8e05f8a9695c3234454b4adf8e522a5a56ec8b50b8e032256dc5c50916136411187ff027d2a9e553811695b31c441354ad786fe0eba56ac01115a70c5c23a4a8d951a13ac1524a99952e26cc54c4ac18602279c4f289e1157a1ac446b850312a62ac42f88ac108812b465578ab309261dec45c80ab0a0623bc5494acf8fd22a3452982d1079a0a9418684eb07fe08f408c846d03952b1e3e08a53158d2b3611986af148229143e24acb842e072a564c7c1158f20d40e54ac591722b0e28188ee958320bc1c64abf92c207e255ecab3060202ac358862f0a0615ec4778a15041e2a6a55dc5410a0a0ef41a282a49573219c2b782509537225454d89491296202c220806b07e52a6e54387b901d21bb4035880b129e110255bcaaf15662adc24988b90a061dec0558a9311de083c0358a9b088225f4507824c9537172c24988b90a0602ac3bd8a9a956f2acc557877b092602ac4c08985156b0934505857a955f172c559c1d90e96083c44a8ab11566252c4a78aae95672acc13d868b0e960b6410788d700d6278c2204ab381d20fcc3dc8a871292202c4ee89df0882235c2cf82d90d152ac64a68951155f242c543880b155b1bb43dc4aab934a237a554c297068a0ef254fca8d079a0c3454f8119047a13ac1524aa7876a0c0407c869d1222147c061887701ba1e92552c3b5142e28445524a9d8f82150441a86f715392a96492802f0ace2a8e2bd897d04992a861c68440953f05441ff85a308da2a761a68a4f03952a6e2bd8a93142a23bc220820f00d52a661088054952b223c54a4a978b322a5634c839c95272a4c4be8983049a283446b4a938af6282c509824d12fe235a548c3af13921aa2547c3af14d21aa2546c8ad15172134544c91705dd2a1e3048518950b18642584a8385e612c2540c769096129fe42984b094fb155c2584a7b845a12c253cc6a5096129de1d584b094eb00c42584a7391ca12c2538c5e9096129be0fe84b094db12c4131818e94d712c43cf818e94d312c4190818e94cf14442c34a6583ce161a531c6690b0d29863f586d294bf073c3694a5d91d61b4a52dc5ed0da529663a186d294af116c3694a558c8a1b4a529c6d3049e0f72528c6d311b60f72527c6d30e620f72526c4b1035a0332525c4b106620332524c4b1002e0332523c4b1125a0332522c6d30db60c72521c6d307c60c72520c6d301b20c7251fc6d30f460c7251ec8a10b0d28ee215858694731fe42c34a378a0e161a51ac3470b0d28ce2c3845104b928c62c3813504b928be2c3881b04b928b62c3852704b928ae23580cc9453053c0664a2790660332512c53f0199288e10a80cc94431a440664a1f803a033250ec3cb0199286e06688cd0f31286606682bf0f31285e066843b0f31285606688070f31284e06685130f31284606681e90f31283e06683690f312836066804f0f31282e06689030f31282606686df0639281e06683e50639281606680db0639280e06687a906392806316858693ff0bfc2c349fd8ef2161a4fdc31d092203324fcc31d02e203324fbc31d10be03324fac31d0aca03324f9c0e7063927c63db831c93df132418e49ed835e0c724f5c333063927a600c831c93cf0c74400800093cb0c740f0800093c70c741b1800093c30c74024800093bf0c742ff800093bb0c74171800093b7041c0c749d98fc2063a4ebc4f5031d27560e4818e93a70d2c0c749d180c6063a4e7c18f128212c24e6c18f0c9a12c24e5c315031d27260c787370961271e1cb825c938b01f412e49c3913a09724e0c5ad04b926fe144825c937b1be412e49bb8af20f724dcc24b07b926de1ee85170da526d60f783dc9367248c12e49b184ba01842c349af8b1609724d6c25d04ca161a4d5c25d01a6161a4d4c25d127e161a4d3c25d0c96161a4d2c25d018a161a4d1c3b704b9268624f8798933f05f43cc499d90da1e624cdc6c70f3126661e28798932f02dc3cc499591921e624c9c5d90f31264647f8798931f18043cc498d85ca1e624c5c79900f603324c4c799113603324c3c5ab0f3126163cc833b0199260e3cc8021019926063cc82f7019925fe3cc876b019925f63cc8489019925ee3cc843d000125e63cc8127000125de3cc8809000125d60a1825c92e720a412e49718a6a09724b7c20904b925b6340825c92d70e0c12e49698002222c3cc4967800216543cc4965800209c43cc496388de00024b0c0750001257e2d2800092bb185c000495b85e200024acc7670001255e00087d70639255600084ed0639254e000873b0639254600088190639253e000852506392536000837b0639252e000805f0639252600088810639) (ReplayFast.packedGroup 6 0x1d945474c9d979a0d2264dc2430b7d30265988c0899332e143334c9793662624286837d18352eae5d582a4992b2eac1524c938d761c3a648c0ed0e1d323e23b813e991b0a4c3174c35986a0a92645c47708013226384867297df2fbc5574c878486232a641c09f0ee21f2434b8905119e0c3431f83cd00660dac41f8c83027d321604f87710f921a5c482872709461e242ef803306d620fc625813f038e231c15e8c8384d231d2640c6590d2531fe1de8504984b286450d8c2503092fae5f5887698fb2d843ed4bef95622fbc1884ab1965e2ac263dc04d01d93086546856b184131e6149812f18ef01642a64c7590260792639c12f18e301644234a9796f62a5a637c8c70786105423a87db168e16c2636c8cf12092a565228a41147e279c4f285c50916136404086050946314461282d10582233c3c489050066088c09f8c47038e231c4098c6098a3128c2ef836b148a290451f809f18961dc40e387c9118e1a5c15e890503ca1c9c4098c50952f0e243448a97023a2a52635cb8f038931a64988c67850631960a88c27984e2a3411e4c639612146a630c2bd03c9312e04f877118961f2262fc549021a100462ec6230d55316e1da8301052630fe61f854c98b3027c3b887c90d2e2414467830d0c7e0f34019836b107e0d8409f4c578c460dac62ac5490801314e5648c518f1200ca627c34515160262626c8cf0c7e00ca625c83f027e09a46234c49893a180a623c8e9168e17aa622ca17158a1e94149859308f60c4c1bb8c438d961cca620c8b90926102c4238c3f80b21e940978c3d8dc230ee25483d2987325f450b857b0f4a2e84370840b0952211c61bc3d3025e016261aca6b075e2aa63f48a89155214125f6cbed044930ce5048a451496064a618c0f110e530be4be8a170af61e945d080dd081630b643b8c2b8d3a030c28f891098531bdc2514c2782321fa2612c97d142e308e2bd8c110f4930260338901181219f2610c5050fd1307e60c84bf0f4930764d98989100619e460dc1e3113226ba60cc57f182f23740fb8c158c1a0e7c5574c139216202a608cba108161a74488851f018621dc06e867f03a213ec29983e70dc20c4c25486cb07a61ccc097837700b2057c2a688a9052600bc31783b51172045c2818a93105e2a8446b88ef041e2f6c1354c0f8f921dc2606c9c10e1d302e24e819098131c2415e4c0786e61b72602ca530395300e3d2819d0dc21e425fccbf91292202c1f98ab708161a74488851f018621dc06e87a4980327341bf4bff8bbe128c3e086930cb222fc493841117fe1aa45d18bab0aa615041d783ff14d60c341e682d097ff29a453683af05a22a241e68297061a0d141ff83bd0a0a15025fecb3114a20c3c32082b9118e1c842778b2713ea27e451a4abd95662af431788d7142615ea5fdc9b315c2230c0f14bf9950e1ee40748ab708161a74488851f018621dc06e87a497ef2ec446b4bf58d3a1e9448880dd0a3e21dc0614bf393ba11025f8c5030d6209325f7c22517db244428f80c310ee2fae06e87a4977b2ef44a34be997260e2c1f7824d006626cc570868d03c52f9e5c682690ffe2cac09d4be586222cbc5a9816904b12f8e18f8bd9030d2f8643586b497bf0c94096880c95632d643ca4aa192a62a845584bdd962e09f41b94a93860217c41ac850311721ac43178a9297b727844f28a9a97b321ac0d14bd793fe299c1f782c90e352f5618b894697a71c2445d4bd196c20e3c34686dd0aee11c40194bcf836a1efc463867308f12f3619a83a0979721ac1924bc9893a12f25e3c2bd178b1c240e34bc3838e1c242564bc18ce62034463886b0f7e0c940da8b3d0aed2efe2ed8bbd862e00425ddc32b0852002a5dcc947062e24ca560c9e713ca235c4a9898315621104560838d152620bc3178bb50be12ede01a867f06a209ac4f089e5153606141078ad108161a74488851f018621dc06e87a4958b25f44bf857b11ae18bc5624bb59172140a5d9cab30926102c0c24bb191de083a557c1850f9e05cc5574baf875e0a94544829706892eb65d186a8975708a414b8345077a14143f44ba988222e9e2a983ae974b074404f87710f921a5c48288cf0946150456383ff061a0f341b585490802188c355810d04d52e8e48b861495132a240b34a8b9516023a5d0c77b155d2ace0558ab2973f16dc1474b9d8dfe10125cdc4df03812e661a0802a972f24843144b9585fa1dda5c9c48f02d92e4642d8562971f08cc3574b8d876602925c5c8b50b8d2e261548716970f108c0884b8586a600da5c1c2d50e912e06230814496ff20ac29b4b7d841a1a1a5bdc38700d12de607187b096ef13140d54b75925618e25b9c3090f012dc6433856e96df09043604b6d892a2a525b5c17715292da64318a9496cf15a454a4b6584762a525b1c6b915292d8654a839b0b0d2d7e54a80850b0d28f651e8a9496bb136c54a4b5b837a2a525acc33d15292d5e0138a9496ab247454a4b538c4a2a525a8c2fb15292d3e3ba8a94969b123454a4b4b82d62a525a4c27315292d1e54a86e5152d2d1654a83eb152d2d0e54a80df152d2d0654a84c3152d2cfe54a81a9152d2cf654a832d152d2cee54a8013152d2ce654a8929152d2cde54a8637152d2cd654a8307152d2cce54a8499152d2cc654a86a10b0d2cbe54a83a30b0d2cb64448a949657)) (q (ReplayFast.packedGroup 6 0x2cac64e8c61075e1f0456486930ec61fa41528cc10cb21b7445f89270822154c24188e3183613c41b94cdb827e20fc11180f3120a0814467875f09462b240848cda997300cc3c4863f1592233c3b189050d2e03cc102809508fa05a465c4cdb82d2012c3b18cba99b309ac66bc4fb0cfd31be3398c6f03e930f60e88533197a19fc27d826b17b6083c568840b187a1a7264ec8c3172625f45b587a5194630442bd4ca3965616c441e815908ea0ae446383c301aa071c0fa813b059e0e445c58c330a0224324fdcb6114ce2dac3ed8be7053a282618b84f299832d6451b85b10f2a32163aa8c518852000a5e1cbc317cd318625188cf120a1a5c60f8bf917da0e041888bb70b8a2d64595848b01e6204c1348205021231840f28b8b0e4a232c15c824301aa1d5461988ed00fd33565638a94997b305440780c310ee03743d24ca1936626240dd895b12ba25646508b91197a2e3435f81e30a1a048414c83a70e5a09844a18b25136932f66508b9103761f2c4ad895915d232f44d489c71132307460d88af0906100c6418cd5192a0b442a083ff18b132f66508cc9118615b46338cd505a2027c3b887c90e3e00cc00f83cd06d620fc3ff813e99072e5c3134cd5813e1dc43e48c350a820ffc38f80330c7e177c1b5883f0ffe04fa647c6ab0c4610041b08c8e994306ec65086bf199227144ad898912b226cc0f1850d05321cb44da4cc992b606ec4c489591366078c21a822b007e14b42868299100a0f543e5895d15d2252c4d78469134a237c5c287130ccd3286650871303761f2c66481bb12b625645748cd51352271464b82990e5a26d266acca10e2606ec3e5895b12b22ba45d38cd5192a120c60d8417192a120c3cb8c2101da1c3a66acca10e26027c3b887c90d2e24140dd87cb05622dbc4ad895915d2335404f87710f9215041ff8c3b061a1a5c4828b6f082e320c04f87710f9215041ff8c3b149629b465e84a318a232142ef836b0a921bec6604c8385a2233c1e684a30c7e0dac5638ac90066152437d82050ebe1f946418725057a0ae446387210742035414381c7189628245c58193171e0d5c38187d113f6297459388ed0671335660e8c97183622bc14c8483112e002411489cb052e335404f87710f9215041ff8c3b061a02f40f58697120a1c9c43981b7197a331c6518789042e09ac01981cb193a061266ac2d1119e128c3e086930fd20a9432c83450d7631ec3874cc9936626244ad895d12b2252c4e3856d1992078a669c7e5009533461528ccf8fd233361a28c7e999732a46254ba7931225744ac894b17f6230c664c50d086a0a641158805007e32642344c7b86ce03b265eca4b013e1dc43e4854107fe30ec18680bd03d62b1c564818504d63274019863f0bbe0dac2a4883f18961bec09f81c7040a231c15e826908fa1f940f24c9d8f4a285c50d8a19193a188c355810d0a66204c61c86e1062212a4597816907a604bc02c854d05262b141078a9b05421d8c0258b5919770f1c605887c993b29345258a4902b610042d98477040a04fc3af82690fca311c64e870298770c3434b8905148e0b4446783cd0c7e0dac019883f098e04fa660c7e5040931465268a4b1492027c3b887c90d2e241439384a30f12177c019836b0a92312c37d8349040a0ae43af83a10366006c07e4ca18376256c4ac8ae9194226a44e28c9705321cb44da4ca1926e06ec4ad895915d2328449b89b3131225f40dd87cb05622dbc4ad8959129625244d288df07aa1b342c08299115e08ac28685a10ee612dc0f18bfb07622e4c2b689cb18a230846604c5198a2061404f87710f921a5c4828c3b09461f0441a86930a820ffc31f8033039632fc152854107fe0c3405e81eb02b60a2c012809f0ee21f2465d82d1174a0f34299836b107e04fc4098cbd075e2a2414b83450d7631ec3874ca19836120c5d5895b037626244ac89b315d226bc296822b086a078c5c98bfb18a215041ff830d12b606ec4c4895913662ba44d7852d045610d40f18b9317f6328404f87710f921a5c4828c1b09060ac46648cc705a2233c5d283cd094618fc299836b159200cc41f813f0fd20a9432c88bf124e204c2088cbd174d332634987c1030a128c61d4cc794d60ebc15287e90aa61964662c4111987249c45f4c3d987a244262fc36b18bd31461358ac718a1330663d870e997f19643f44c3b92fa177c467836b05a2152450b84010af61e943118ba10d56102c086869d0a6624443708c3b088d32f6557826916d61e9437084a907a6111c4888225062205a448082bd118e071c5f34cbb8abe1c440a0897d142e286450d857b0f4a2e842c9840b06261b2c16380590a9a211c1498311158a2cbc1078a9b0ec605a45ac82a1102632e643e8caf009530f62238c3d0f4932de6368cb4983726cc4c48c1a996b32d456d8350996b09ac4f08bf90cfe2b6c01a4cb388ee1bea60dc523089e306a658c6a90eca1a8a657c0b9195b04b418f4c618b8a122c26c80810c0a0b042518789119e00cc4828697044603cc09f820518c2311a655c3cd06d532a65c58c3297db2fb45574ca7862e176a652c5050fd1328e5228a41147e027c3b887c90d2e241439384a30f12177c019836b0a9220fc37d813f040a311c630c1c7118e244c6304ca1936626244e3856d193f26bc0f1852d0d1e10d2547c3a50aa6) (ReplayFast.packedGroup 6 0x306a68cc943199e330658f80989a1b30941688c9716e225c457089b31312343401a84fb0b8a09ac2458a5309b2020430282c110e633fc5fd8acb0fd2196460d83bd0d7614145638cc11a320612660c1e3100622bc483884102c61c3a686cc9716e225c457089b3131233fc68687c10d2633042b68c1b03c6200c45789071082058c38786bb197d33064d9867f197a24dc5708971192e33f40c28c1f1a1233045bf8989194606c40f1850d053200244e580f7180d328e33f8185136632f449b8ae112e2325c67e8c1f1a1233045bf8b711082181c14c8009139603dc6034c639646250a686c185183e0e045db8c2505a2128c46789050d2e171424584d9010218141608789192e19fc65e893717f600cc40980f30446330438e82b118820c445ac8d0917f2345468b8ae112e233f45b8897d1a1a204c38f89b316fe318c5ac8bf9131225f448388af1006078c5c986bf027e2cac3d28c1101ba15ec60b845d1946067403f8b3702ca20f423a82b90786028c0fa8d0114562432686c84101fe343410287a51822346a5fdcb7112e226244258bfb192b2104401852f120d346e68d857a998333043e082b1030a31041888c1f1a121b7451b871d16b22cbc33f8bf91a2a345c5708971192e33fc241895d136626244be8c95106a1e94608857b08ba347442581b103c604841d38261196e1d5412180030f2a1d8c0e54d1d830a307c68486dd0e3a25f468a8d1715c225c464b867f19fe120c66087a5182215ec5fc845d192a15041ff82b118820c4451b8b59165e0e0461282d116e226cc4c48841120e22bc40181e317f61afc66a889f0eaa090c00187950ec62b2265bc5410dee0ffc6208311183e2d641c08c2505a22b8444f8221172233545958943164a0d345278ac899ab335465b4cc1856206146208311183e342436e8c2505a20e045db85c509161364040860505821c745ac867f17f2345468b8c9716e225c44be84a30f12233c482869701e6330440188af120e21045c480ff1096081468680331a3615ec60887a49983307c1c08bb7184a0b4425188cf120a171424584d9044631041888b59165e25c457089b31312078c5fd86bf196a04fc59582690b6233043aa89f30486232c63a4d1b8e3e117434d8115113e20f43aa82b904860e8446587030996079267ecb711366262422182c5115e08ac401836d19f931d62e2848b09b2020430282c10f1200cc38f8c749a332e4c35f8d1895972b2c0db4d19983e0e045db8c2505a2128c65b8a94993f120c64f4d1593ba279468a4d1793be279c68accd917f1344e20883a5193f154c3b28a909a231fa45298d11036d2aae38f889e983b2dc44b88ae113662624574894b183a2aac1ea82990c0e143467e4c1d96e226cc4c48c1d115e241c42081b1099e327a688c2a5124e072c45f8d0f8cb2085a686c5c5091603cc08482049a171a5c0794d0983a2209c1038bf909f627841354c6398c61b72683ca9d0945341614c80091395340e3e084a29a0306742f78d0098c70d0c6314d018e2a067267fcb711366262433b852319fb21040d881e299f728f45bf878a99f328fc520866299ef306c1de85050fd133d62ef83cd09460b443e08cc50d2533ce2c78c0899e32e344a14cef8906306c3938873036e01cc35d8cef14d60ebc15287e90aa601042088cea99df0b4446784a319db1f0465f869299d7249c0574ce9893a0662673c45f0db9339656384a299c715041ff863f0f12177c5638c5f98be09aa670c75f19bf152437d8204999f2a2c66782a498ff31fc3f44cdd88f22f7c2bb4c618f4a1b842544c9d81320ebc54485ba994b18cc1de8ca498132d943108c0899b71a0c5a44cb98542012a662ca6d0d520a943f487650cb20e946624c9188221aa43b283a49837120c1148297068a0a92668c3ff19a21502664cbab0a820ffc18685df079a128c16887c1198e1a4a64bcae1037626244b889b3192e1afc0f1850d05321cb466489c51369306625f8c18982f062460b4c15901e3052633cc67003d2a36546856a955f08945574c6998d2091a632cc650b45309e613846c974f0a9438783450d7532862ed831703e9325e0c28c971722328461282d103761f2c4ad895915d2307c1c08cb5120a233c5d389a91132307460d88af0906100c5d5854119060ffc66a4ba7994230941688c97183e0e0465a8905119e30f449b871303761f2c4ad895915d22e9c66a83ff0a8230845d584830f2e306c20b8c9099ab18fc38f8032992f325c66a4a8f89062a3a64bc9c70ada3322658ccb10fa933560dd895b12b22ba466a89a9138a325c14c872d136933560c28cd5194230f449b81bb0f96256c4ac8ae9192a120c60d8417192a120c3cb8c2119212b0645f8927054931060e8853307ce0c4c365873306ee11ec5f68c41052619fc28184fb04d62f6c5d88ac0997732ec4804cd5994230941688c1f07022edc2e2848b09b2020430282c1187a24dc3898cc911862e4c158854119aa0ffc13584fb0cfe2fe45f68311165e2d6465c8ca119922e4c4618c1f07022edc66a826b09f619fc1588bed06222d645978bf9184a0b442a083ff061a0f341b585c50916136461e89370e26336c38e8ca119922e4c4618c1f07022edc66a826b09f619fc1588bed06222d645978bf913be27741038c3d126e1c4c61282d1136606ec4ad895915d2))) (q (q (ReplayFast.packedGroup 6 0x21040b1870e989b0db461ec68f058932ae3ff871f027e00cc41f8c67195531d61348d1512022f966438754952b0ebc5448297068a0a92637cc670c7e0f3462f8c0587fe309c6024c418d760d141524bb787a6111a663c40b174215ea662c483198a27246634c1f8046163c4804cd382d2334a603c651118e19f418c82b90a562cbc1a6802314ca163c5378b6900cd33765bf8a3d08e20fbc66e4cfd82d22b2264ac52104c12fee612809f0ee21f2434b89050946233c1688bfb054a29b44e486a90e4e21cc0db80730fd2010464b8b7112e22b844d9898919fe1d941d28411124e02bc387856d02c632540f14bfb984a128c2ef836b0a921004311809f0ee21f2434b89050e4e233c16886ab10e6325c4b88ae117f604341358a531596331c67f848297f7309404f87710f921a5c48284a3119e0b4453583af0bbe0dac2a484010c461c9c15881850d5631141888bfb10e606dc03987e900820abc6178a6d192e25c457089b3104e1b7460e8cff054a0c143ea86a30eca1aa407b8cfd180d32e60b48cb8986b1fa42828c35077931163f68141143230e46228533041e04345ed826a97f730942518bfb0e3e2e5c04f87710f921a5c48288cf05a2291c0c28c1f07022edc393887312e22b844d989891882309425185df06d6152420086230e3e2e5c355809f0ee21f2434b8905119e0b445248a47030a1c9c4398c9705622dc44b8810d0a6630e46378a95139233145f24a95984a027c3b887c90d2e241425188cf05a2061461c871f172e2924523872710e6325c1588b7112e231bc2418cc717c931061358a53159631044e48a949883309404f87710f921a5c48284a3119e0b4464b897115c2331c67f8482952b331429181e3047e2a525f2cbe5128e31041e1880303ea22bc486890718e92f9651b8be5159531d65c4884098df325c4b88ae119fd2fee612809f0ee21f2434b89050e4e1e240198c9717f531ce1e98c7306212fa651e80330e3a11c45f48c6f006611c45f48478994711c423c4d09866a028a61aca6d1869345659587ff0b6130d661a89c90d520a945d18d17868a08a414b4c418946027c3b887c90d2e241446782d11492291c4a383c303ea194446381c718822e5c38f881312193106570898912e226cc0f18b93013e1dc43e48697120a1c9c25187890bbe233c019836b05a20acc41f8a4b027e34363ff8c4a984b1c74158895d12fa3094686838f13221a340418185183e310468b8d15070234241888bb70dba2d6451b8ca309f609ac4f08a3f1482294c3f48c75158e0a9428287a5077a30441a2857b052e08a45448ba31836061460f8d090dba31041888a3716b22cbc1c08c2505a22b8412d8c3d13921aa43ab8cfb061e24cc15c83c3089a11d44a3879516ee0de459b8745113e08845c88c4c987b1e5c6108185187a24dc1d78a6918f61aa263ac2d10b8a122c26c80810c0a0b041c786dd147a1a343c48c750e4a176c15c83c30a5624cc2bb878b17a23402651c2b10e3a30941688d0d071e1a340c28d171a2a31041888c1f07022edc68486dd0cfe2fe46518a3716b22cbc4be8d1b139234744e382b10e3a34341c7868d030a345c68a8c410622307c68486dd17f2020c4c8895d04b61e5c3298a9d184232d44e38c1f1a121b746208311146e2d645978381184a0b445708b9119aa24cc1e18475128e1e543b189ef166e31341104cd59392307c68486dd147a0e0461282d1136615dc3c58a7d18021aa45918ba319aa08a414b8cd0996b28dc5ac8b2f12fa1e94608857b08ba227c3aa870f048613340018b9904b12a76158871d184a0b44686838f0d1a061468b8d1518820c4460f8381176e342436e8bf9194628dc5ac8b2f1322257454e87950ec62b2268eccf70f4a330c60884110af60e943b286a90eae33ec49983c3128e1e543b18ac89a370ac438e8c2505a234341c7868d030a345c68a8c410622307c1c08bb71a121b7433f8bf9194628dc5ac899112ba2b844be8d1b05621c74686838f0d1a06146208311183e342436e867f17f228f451b8b59165e30f449b80831322325c4ae873904b61e5c68e8c21196a307c68486dd147a251c1e189330aee1e2c53e8c2117562e8c63d86a8996b09643ca8b9916ee1d8c4f78b37196a227c23a83c312661e2c5be8337135213343874d1d85621c7461282d11a1a0e3c34681851a2e34546208311183e0e045db8d090dba2fe46518a3716b22cbc4c8895d153a1e543b18ac89a37120c5d587a50a82304406e83ff0af6305c22e8cc31a36251c00183c3048624cc3aa889f172233545c68a3d0aee1e2c68e8483045210442dd8a8f0aa60ebc2a28099161a22f458f89430c221b5c29786749a3b152c0ce4d1b965e1e543b18ac89a0329f45374c4d99aa2cac6314cc38f821a4c3f482a51986196265acc1f070230941688ae1172233545c68d19196a0adc6268904966f0ffc61381ca98f71c3c4e08c7a996b2e4460f838115c232d42ea8d18953b15041ff825b17f2307c1c08d151a2e30941688ae113120c6400182b904861b243aa8a1d08ba227c1108b9119aa2cac4a18b251539328e4be8ca30b8a122c26c80810c0a0b043c4803310261c7c51e8a3716b22cbc22e8aab08ea1d541e18243126607d400188cb0f161e5451589f3121a0b6c63a4ca38af630443d24cbf8fd214141de8d1904b6) (ReplayFast.packedGroup 6 0x9ac38881410b260c4c36582c718f624da662cc350a820ffc18680bd03d6056c14580250abe29ac1d78a891492291c50d8a19198a10042a4847706d614542ef8cc90946330c2418ac70b76096c1358711102624341ba81f5101a0ae41e1886b0e4211d44a38325164e31645978cfd04b131661888c3908be1b7451e85770bf2026468a889f027e23b458f8459090e250a662ca49148e188c3558c45198a0c42677cbd101061a344c8838f184a027c3b887c90d2e241438e82b112ba2b8416888cf19de2e946378ad919ee00cc1ed879718b22aec36e845f157a2e943d286e109520f4c09780590fd214141de8a9518d207ac0c2897115c225f44a483ef102629c44098a33146228b45d28c21181a11a45c28ccf0786251c2ed83291a39333e5d28c210e1e0fbc3f480ad03ea1c6c23c8a3f043609ac266810d0d56188c200854906d62a7c66787e7013129c6188884708162adc5d08ad107e615ec107880b17b61174135889f021a056423a86ab118e0f0c31181c703ea100423c890d0a9211dc10d8a710a0214545f38459027e333c65f4abd984a027c3b887c90d2e241416888cf19de2e943d287e915b22f441c78abb0dba117c37084a907a604bc02c8ae112ba26443468c590a0a0ef454a8cf70f2e113c63780331842020c0c282b112e226cc5748abd0622211c2058be8998329245238533198a30e41884cc5965e204c4868ce386ea07d415c83c31276251c2ed8d1c985f30d42a083ff0f4a285c6178a1b1432027c3b887c90d2e241439387890c7e338c3e085df0a66209c3498cc306d630e437086dd198a16ec41f83110952096c5978a3707a604bc02c854d19fa0a4c12c8ac500060c7c107824310d62a6c3aa80b91a2a04fc660889f13e2012c411836499832e442ea8cc11285347660f8a8f951e21f467c804b14c2295255ec81314ce2d84597870f138226bc4d28abd0786251c2ed832904b2307c547c169151d2af64e08b2f10261f6451a88f3099a2e6412c8caf12012fa661282d118d207ac6778bd10d1a027c3b887c90d2e24144678c6f0066204c5d287e90a0a0ef454a83ef15c225744c88c590e3a25f44a48ab717422b441f9857b041e202c22e8bdb113e09ac0ac8475021a231c1e186ab038e07d43118479121a100410d8a710a02152423b8be70a2a04fc6678459197f32fc2438098957730941688cef013e1dc43e48697120a233c5d287a50fd22b640a0859306261b2c39983770a0a0ef454a8cf70a462f443468c6f00660e3c0c2871d05621c7c55d8a33146e0c4423d829310262f44346803307de11c438e897112fa25345f4847915662af40fa862f078615ec23a8d1c957711c45b085770c8224cc46383c3082a11d42d88b4719792a3e52a8d01947e29040f24c8f9026337262cc09f0ee21f2434b8905119e31bc0198ba518d207ac5c8843106c232fc62c8c8f180a04341354cbd96c20fbc53387da980f2fb41888b2f04b22ac452d8b36996b0ae449d8a5499df14cc612894905621c740c28bd1010633bc3d286e109520f4c67b8797184232d4612809f0ee21f2434b890505a2233c4a4895d05621c740c28bd1010633bc67b879704b630843468991071e2b844c48c07184a2524158871d030a2f440418cef19ee1e5c3d28c21071e25f44098cbd146e303438786dd104e2fe406e887701861c7c28f89110d3a102c5d0857b08ba227c3aa82430006232c68d8b99099932f65978c2512920ac438e818517a2020c6778cf70f2e1e94610838f12fa32f40c28c2512920ac438e8bd1010633bc67b8797089e3294610868d071e28f4409841112e226cc574894b0e3e33741d78a890aa616ec5d18d0117f615dc53e85f90d5202643878c7b151d32f636e882717f2037443b80c30e3e147c488869d08162e842bd845d113e1d54121800304b22e6438789c10999301e019863f07fe31946678aa917562e8c3548c07146e1b744138cbd18f624da603cc27165e308460381cb02d21fa412c8abb0632251c001829705720f0c1218a890d9224cc3aa83af1a3228f42bb854501321c3c3f389bd0999346636e882717f227744ef8a1d08ba346444f4cb586222abc4888447126e2aa45d58ba318f61aa254ec18314561d6a68ec45d113d301e5978c07069a008c12c4d1997221ffc2ea8d191955346e597887d13e6012a680cb2f12660f0c4a3825917321c3c4e084cc951f27044d784cd134a237c3f3818b136a12141e84cef8a66027c3b887c90d2e241416888cf09461a341c7854107fe18fc0198cff06222fb441386dd0e3e204c651c97d0f4a1b8425483d3025e0164423840b156e2e841f9857b1016117444f883d08ea0ae41e1852b126607d45648a6f07de328a564ca3d072a1d5c0c14cff8d1a00cc67e8b2f071e33fc38f881319fa0c644a38003063e0ae41e1824310d605bc0fa87550172227c480804b15920b6c20d8cd308f224345ca8a2510ba02a267fc25910fa28dc36e882717f21d8c5644c1d82be22a25fdcb7f147a1e2a62bc3170f252b661688c6903d6056c14580250abe1fb456c86ab159e315a554ca69075e2aa41524bd197a22fec6618411184a027c3b887c90d2e241464b8b7112e22b842b681b1183a33fc4208cef151e19b4427821318f52f465fd8ced15c226244b889b303c6148c60d86bb100622bc4838c9716e2)) (q (ReplayFast.packedGroup 6 0x1a5c48288cf05a130ee5c38a4114860a525c2cb79156130364c08985156a03e434e89110a3e030c43b80dd0f492cde01c846502922a841ac88d697c328d438d8be108252b1e2a083ff061a02f40f5815b051600942af87ed0e221aac1358623158e100425185490bbe0daa67bc0e907e61ee44058949150d2eae5d58c2195522eb25d2c4fb040d33fe488869c994712a461bcc370a992ad618088b90d6218bc55a4ccd854a33345634cab937e03b25ffca3d16fe1e2a561c9e117f20612562ca3d16fe21d2549ca1b1432285c508830115262b14417824d15421ac456188d69873016c57c8760952329b45358a8984522a245d18a90985b03746164cfd88520caa55dcbbd0f2933b61ec8b3f10f5330e5bc8cc1965e1e5467acbbd157130be6808bbf15712f661928bd9157131be5c68a45147e311c4868c899912071a677cb7706f12f465e8868d13220e3c0c28c25013e1dc43e48697120a1c9c439871d056225745708cef139231bc5368c350d5215045d183ff04520c3461780330e3e33d43298cc1186a15041ff830d017a07ac0ad828b004a157c15289c914da1aa45d18229052e0d1450b8a49148e286c50c89b3102624341ba81f5101a0ae41e1886b0e4210fc23a85db064a34041358b270e2204343558623080215241b585df09461f046618ced106a16ec35d8abb19fa0c4461c845f0dba28f45ff818316fa0dbc2f7889e99eb33d43b2836b074a152420884011a22188c13586ab021a3302637cbd10d1a2574158871d184a06141c7899119de31bc01982d118d207ac04f87710f9227344d989491956328c6558bd10d1a2574158871d184a06141c78991010633bc637803305a2027c3b887c912e22b845978cff174a308467b83db04b61e5c3298813166e28c45198c0d08d22e1461d83c3128e176c1948c1f151d30ee16887e918763014135810d0d56188c2008549153e0daa59bcba518422cbc63481eb166e2cbc51f8a4103ca02e44358c45063e096259bc26b021a1aac31184010a9211dc1b58515079a0c346328c4504b20c6418f82b910d624ec05c89010096307c134834d14aa04fc6318b21083600141eb845899ff32ac5e8868d12ba0ac438e8c25030a0e3c4c8808319de31bc019809f12fa33fc6108cf70f4a1e5c59b8a37181a1b74387882717f2037443b88130186147c488869d08162e842bd845d113e1d5412180031196346c5cc84cc966f0614597898910262cdc1e1857518821b744138bf913ba277c50e845d113e1d541218003138e09645cc84cd0e1d33fe3b887c90d2e241416888cf19fe128a651c311194630846528cf70f4a194c63d8a31146628bc4098bed180a09ac08686ab0c46100423b8a8b18b20dfa5f6c2d1061a0f341b585490802188c355810d04d6290c68085db0786271c61d4a2f945e2fb44e489b312fa14cc41386e10dba12a41e9812f00b2211c409840b156e2e841f9857b1016117444f8475078624cc0fa8ac90d522e8c11485bb17fe2a7263dc2d11292328c67b86530f4a32946108c6903d627344d98c7b10262af41e185db1a0209ac08686ab0c4610042a4847706d60f341868c5915160dfa55ec9490f4a31ec56c82d118d207ac4e689b312fa310436e845f0dc212a41e9812f00b2211c2058ab717422b441f9857b041e202c22e8bdb113e09ac0ac810d118e1aac0e38623080211dc62c837f160e2c8c55e813e9813209c36e4a8b98ca2c8c5908b1b027e33441a68269151629946048098957b131c5f34abb80960a840e54c59937e1c3a63dcbed139226cc4be8533104e1b8436e84a9147a0f4c0978059108e102c55b8ba107e615ec405845d113e11d41e18933198a15dc3548bff1746301e11485ba99472fb41688ba50a66209c36e881319452a7e4d98c0116422a7a61dc0ad05a227344d9830d079a0dac2a484010c461aac086826b147e1c6c61d8b2306fd31165cc870f137e13325ffc9cd0bf202643878b1b137e0dfa59bcb2f128e176c1948c1f151d31064e68933026e33145374cab97a21a344ae82b10e3a30940c2838f132233bc637871f006531be04f87710f921a5c48282d1119e2b844d9897d129218fc63783ff0a6615046108cf70f4a096c32986e109520f4c09780590fd214141de8cab188228bc59b831117da211c413840b0dba2adc5d083f30af61c3c405845d137e227c41e847505720f0c2958933139a29bc1528757068a060c54585a717fd310629987a50dc212a41e9812f00b227344be894918820ffc6138b2f188a26242ba8933026e29bc6628c0698830c445f68847104e102c36e8ab717420fcc2bd880b08ba227c41e847505720f0c2958933198a29ba5ffcc011636026259bca2d12fa28dc36e882717f2037443b80c30a3e244434e840b174215ec22e889f0eaa090c0018b3719c705a43b1887c980f1b744138bf9180e27744ef8003143a090c22e8755113d32ae5c88cab0ffe318a622c3c3128e09640b481ca998b28f42bb81290f1533be5e880830d1a26441c78185184a1c74158895d15c233bc53583af151230bc019871f186a15041ff830d017a07ac0ad828b004a157c53583af15120a5c4be8a170af62e8420587e90f4a29245238cc5188a28b44098ce3121931161888c45108e1aac02c8623080215241b585df1992128c152848319da2b1c5ff87971882) (ReplayFast.packedGroup 6 0x2de454f4cfb96aa33ea662cb7f19892ac65bc8ab095332dfc54c4c47971a311a676cb9f19d934865ba8bec98032c646004c39973e30e24d4cb8d0f3a2c0425a4b8594722e12544ca8906e1328e51e8b551a3d2d165f08b4519792f865b089e5148628fc5338bd7059227fc1f7823917c212e44d285890965326e09f883f0f9132f64e68a43147e2f5c65e8c9b077131e6214854e95272dfc02a4cbf965632fa55acaa10a062ad41498184954b2dec38a4a87985a19fc3d281d109f614cc5438aa50dc2083c08b84a915260f4c63c8184954b1e9455286e119461c02608c3170d59308e10d82851a212e8e22c87c90cd61a5a65bca0d141e2ae46178647164e0cd43904c5b8c8e24f419a87090f3613bc51a89f9134a12ca67bcb8701f9304e4fc84b297e7167c13d83f317e6253c4a58c1297e72fcc67b4c1d8d961ccc1bb8c1c9523056c668c1eb18d331a405e830d19a20a5c54882d0983330643d24b37861a0f32616c7a5185a2eca56bc605143f020468cc4d915a3122c2e28cd6958f050456ccad9186a2b1a66bc18519ae0e040d288770186147c488869d08162b441078a870f4a30641a8838099af00d433f835119ad2fe65fc867f09f6279c1354ab7830a277c55b4bf9830a277c5fc4cd7958609aa543cbdb04d5255e4ab8cd7150d255e4f2826a976306144ee8ab799ee102c55b4a87830a27745fc4aad955a2a1a606cacb181a140a565cacb1762255c4a58ccc9597254c54488d6999b242c54d4a8995123334066883b0639333666687990ede0332666c00110aa0c72544ca89199a00042ad831c999b1e6417c80cc951303340ab831c980b2e7c12b4aa197b6083c4f389e50be223bc4178aa111ad34466888a1114de14ac15c84d31312301264fc9e119ee2adc20581849a232b0c33f80350b8a122c26c80810c0a284416882c110e634442088c9f0ca6238c3f48a89052e333425188cf120a1a5c3e48771013e0744413878914a62b2c32c8a0b13ce27940198d191726287c50887e9158619fc01a85c509161364040860505a20b044398d1108222a2414b8ccd0946233c48286970f921dc404f81d1193e14cc5ed89e713ca2b5c59b811718b6061256bcb5f142229bc29582b9061e1fa45298ac30cfe00d42e2848b09b2020430282d1058221cc56586591a2210445448297199a128c46789050d2e1f243b8809f0f1200cc56b8d190446282c4f389e511c621fc3298cb7075e154c5d186a9054a0d1435d870f030a308c2cb8c110dde26a451d85e098232e4c2a88028943f1b7458b8a1f1586074441386dd13ce27943d28185182215ec2038bdc943f1aa45d18553075e0a943d283450d761c3c4df81851802304457c857b04fa015264fcc9f074932de5c98b19054a0d1435d870f137e30045918891027d2e9e13e8373134233524d4c9a916aa347a4d4cac3013e074441386dd162e09f420383729a3f2dfc2bb4d19958619fc01a85c509161364040860514220b4416087e915120a5c66687890066128c46789050d2e1f243b8809f044621cc688841114a62b2c32c8a6f0a560ae41a484d31a32347c4d486a89a3f2e8c68f8553075e26fc5d34ad795ae2e4c68c4ad7958619fc01a85c509161364040860514220b4416087e915120a5c4398d1108220e945298a511596196456b8cb7143e2844537852b0572046c32e87fb16ae2b0c33f80350b8a122c26c80810c0a0b4416087e915120a5c66687890066128c46789050d2e1f243b8809f10e634442088a531596196441e8a0b13ce27944e483af054a1e942a9834509061aec43f870f030a30442bd85970aa213740148b91012616c256bc6a917461d942a98653075e2c641528345077a1aec282870f137e3004590834d01e220d40e54cb7958619fc01a85c509161364040860514220b4416087e915120a5c66687890066128c46789050d2e1f243b8809f044621cc6888411074a29bc29582b90692134c5228a3f13521aa45d187650aa6194c1d78b19138e32dc56b4d1f874a291451f8ba30eca154c32983af1632300465bcb07164604fc5968454935307442998d1108222d7c505898917b6279c4f289c9075e1e942a9848310fe061462d8c11022e15ec59b859719aa17844fe8b2903693356377884b00513466561867f006a171424584d90102181450882d105821fa45448297199a1e2401984a3119e241434b87c90ee2027c0e88533044621cc688841114de14ac15c834909a62d7c505898917b6291451f89e713ca173c3a6842d075e04fc2a98c47165a120c5d18b9110fe1aa43d2818518b6304408b857b166e165c48f86ef036a27f42f04be9970e139265fcb8d148a28fc08f8b670e7d2aee5bc8b2f16e22aec3c74d1d8b260c4a667c94d1296181c14c821d130d29c65bd882c95672acc1264ba196ea0882551cb1701ee07ca5f7c9e104d613ec33f8bee9767061450b8a1108162ecc5d08aa2952b0d9c1fc4abd962e0d9c37881f3187b30f41c94c1781ba305a54ecb9f16022bdc48a4c3397161e846194c599312078a545ca47149a1c6a5f6c695167a227a517c9bf0fce133263dc8ef0a7132964578679135d310629084489a371c9c4824c458d2e1f2254fc9a303f1313e62782a4980b2d7c5948a010dd206d2607c09f0d2e303a547ca6d12aa09ac0c28bf90cfe13ec04f87710f92)))) (q (q (q (ReplayFast.packedGroup 6 0x304a753c9890dea3592752c98901de3592751c98907fa35925f6cb7508ba2fb25f1ca3916f22d6c4ff8b2f16e2112c3e38be304b1338e5978b7919c52b265bf8ac893f727342cd89fa97072e0c52086a69d432e6c21c4abf93462de455f4bdd96fe2f7274fcb8309f13a765c181cc9d372df4044497796e625dc1334e99962e2dfc3384e97962e2dfc02a4e95962e2dfc1b94e93962e2dfc0f94e91962e2dfc28d4e8f9736006a5bbcb7701f53a365bb84e29d172dfc51e84a49d132dfc51e88749d0f2df41b74e8596fa19ba741cb7f147a060a740cb6f13ee211273fcb2f16f21e5273ecb2f16f221f273dcb79165e096273ccb79165e09624bdcb79165e12ba5c5cb8b12f6238273bc0530882202c2f88d9095bb25ec56e4aad9216202c44a8aac9a4f26dc09688251a4d2ede4db84290a62349a638c9b70e1219f46934ac78f4a067456385930c91305e3d28c17033934763d28ac71a39364e49b83111b2631c2557c93706222edc5574c77926e364c63b4cff926e2edc67f4c15926e030c60a4c438622310c1bb847a9ceb0c4455780c30a3d32360c28c8d0af5331e6638184983b30740c24e73830a0a4c1804e71830a102c2494e6f849a159c08b4ceb854a33ac3874d179a2e0a925d2c2a5060a0aba59bc34d00661bdc3c44c65869a0b446328b369a170d340198c650c7d30a6614834c986330c41a64a1f85a2116450f88cf00a1319e168803318ce0f32668c2d107fe2cda636cc6d05a12b5e56b82c105a132ce09f820519a232ca68ccd19044604fa645c13f19a2322a548ca910b660812568c2051a162b4260cc26b0dba2e9460c4c5d84d631740864e6d805e15ea658ccb1075d301e603809898d331a428a84589cd719ac22c4d0f8fd2343c0e54a8d8fd21c3c5468504990332043f44e698fd201040394e67906a072a613cc270395399601983ff0c7d2b6601987c10f11339e56c8ce6936b1a3c46a89b4935f1a3c29689ae9cc71a3c1c94e618d1e00fa72fc68f0e692c0e290832f1605397629081fa9cb7148447c4e598a42160a72bc5210135395629082d69ca714840454e518a42080a727c5210f5929be096873d14dd295609684bb14a9336e0968cda946b04b42098a349c9b04b42e84e4b825a2512724c12d0ac1391e21481a114a93916214810314692556214889312a92c9e21486c5164d390e21483b89c830c5c1948a549c7f0c5c2ce89549c7b0c5c05a8b269c770c5c10f4e39862e1b6271bc0c10f662c0a71ac0c1027226ba4c3c0c10ea2261a62cc0c105763162719c0c111b138c606085e49c5f03040f64e2d81821b8a715c8a3103e26ba600c8a308ae3002714c8a30425389e45185e2969312e41058b489c4b12e43838a34943b12e42508a1c9c4712e40bd8b269c4312e44694e1f8972216270ec3350a5629ba70dc335083e042a6b6c33505be35b270cc3350d92287270bc3350dd6255270ac3350365384e19a80d49c230cd430e4e0f866a10fa706c3350899382e19a890e9a57170414f8d2a9c13170439689b49c0f170410e89869c0b17041814e038b822012700c5c10b8537fe2e086ce9bfb17042314dfb8b8213524e5c52f0646272a6fcc52f002a2c0a6fbc52f0a8e261a6fac52f040230026f9c52f100631626f8c52f0dad37be29782549bdb14bc2fb4deb8a5e049263dc8d70bc20d640a44bf391ae178463d8bf29bd31c2440e8a6e9bcf1c240078a549bcb1c244468b489bc71c242778a349bc31c241228a1c9bbf1c242eb8b269bbb1c241f04ddb845e34aa6ecc3ad1a55375e3a08c009bab20846004dd3827a30026e8c67b1801373e3298c009b9b035c4e54dcb832a272a6e4c4b71395371e1e889b49b8b0b2c5814dc383fe26ba6e0c37d135d36fe22789ae9a5b205c6964dbd8e4631626ddc50d18b136e62918c589b6f20e44c34db582aa261a6d9c473130d36c609b8a6e9b5f0b345374dad88a629ba6d5c09d021536a63d38a549b4f1f6451a4da591ee35b26d1c181143936864388a1c9b3f09e44aa4d9d8ae62c9a6cdc1b710e536663b8809e9b2f1eac2544d95876a045a6c9c6cb058d2abe4888aae9b1f11946c74d91905e363e1c68aac9b1b2dc42ed83c30022129a6c5c55d173e0af4256804b14be21ea647cb97191d33765cb8cdc99ab2e5c66a4c6f972e31ba555cb75155533ce4db8a6519e536265cb890c9a2b2dd468a4c63971a318a6c3cb8d000936165cb80569b072e5c1764b87970e0a526c0cb87081935fe5c387029afb2dc42534d7b96e215f26bccb710f1d35de5cc85ae9aeb2c140534d739722150a6b8cb91043135be5c881529adb262c3a74b7b96f61fba6b5cb7b09fd35a65cf847e9acf2e3422a4d6596be06d26b1cb9f0da135865c6873e9abf2e3409d4d5d971a0b3a6adcb970c1535665cb875a9aaf2dd41cc4d5596ea01fa6a9cb9708f135465cb890c9a9f2e3c3e24d4d96ea16c24aac95507e1352e5cf89149a932dec0a34d4797321db26a2cb9f0b09350e5cf80ca9a832e5c48f4d3f972e06fa69ecb9709b934ee5cb833e9a732c1c3be4d37970e0eea69acb970c4d34ce5cb80289a6326dc3c64d2f96e22102696c98b0f0934ae4e7870a9a532e1c35b4d279662019a692cb71030d2a4e58b8a929a4727dc5b7875c9a3f28f468f4aa396fe2a8a562ca3b158931664d98c58953f) (ReplayFast.packedGroup 6 0x3f3464d4fd59ea6058c2668b99184e30a43f38c4f0862204c7e783649fa33c645f88e6f1ea63f4454689c102c613345cc8c270e3e0d9461482bd0fce313c142821b1bd13f464b78ce518c214cc0e88c7f183619dc68e8a8d02c634bc7e88c769fa73f4c68b4b3d99d2359459e8d1e9fa70e542388f7299c33d2428e8d529fa336646728c35159e0dac7e8871319c13f464b78d9919ca30d4567836b18fe306c33b8d1d1f1e29045218d2f1f1a2dbc3898e6d19be04546bf8bcd06ea1c7c6ac4fcf9942354a7e6caa9077e373a7e5cc1b172609dc0728baf1936271c7c24f4d883a3d327e4ce431d453f1661b8e731b2a3d4c7e28ce49f8f0e542388d109f8b327c67f896f186e2a845da8f191416323463f8c1b0cee3d140b18a8c9f872d4c68f4fc199d2347a7dfc5cd18713dae630853303a236646228c6d14d629b47b54f079f6a337c7834fbd91c63dbc57b8e9698433cc46104fbb8ada2aa27dcc5511a8234d42cb85cf1ed53ede7bf8f9e9f6b31b45684fb38256389c2da8d411a6a165c2e78d049f4b350469a85971f493ec657186bf1b713ebe2168cf0989b28447cf4ba792de2ad45d38f45189a3db27bccac319ce30240e88d99188a31b45088f789f5b3e447ce8c609f573e3c4928d951cde39cc5088f9f186d3ea67af8cf89f4f32bc3314fa5975a173c5544fa396263a5a7d0ca171f3f31b46308f9d988a14cc6cc81d09f372e4c2638db915c634627aacd9518c23d527ccca41147e07927c0c8e312da3e0474b4f979726131c6dc8ae319353e566aa8b471a853e4e4c2898313ce27840ed82b11b213e4661a8c6c9f1f347460e4f8d98ee25bc7a24f8b8cca03b27c4cc1b18fe3184672853303a236646228c6d14d629b4689495f92da26044bf89e713c234bc64b895e9f0f0efc7c2cb231b9d3e0e4e38dce9f032bdc6dc4f7f94da29ac7becd171ee73dcc5d74f7b95423ddc5da4f799ef2285c6364f7995422ed46308c371eef32344be8f189eeb32746038f7393922eb27b8c97d1cd93dbe4ba88c31b713db63e68e949ed72eb45d44f6997ba26846994f67938213327b2cf4118fe306c4718e969ec731043978e969e3b270433283f89ec32f1c0f24ba7930a25bc58b8ba7130a260c4b78b17133a267c0e98e9503e204ac1628e2715d23b144d785b51ec12e9e69786070cda241c7178e27010e3a5c5d38af511323c727b0c8991a653d7e6578e789ebb31fc60d8677193e3d1467f4f5b9d7e12b46a14f5999ca21fc4718e95080e268469985cf17553d5e5088c1b18fe31846728c0f8a6631b460781d09eab30dc739495f92be36427a9c9e717b627846c7cc7b129a25444a98d8e9e93204c7a44f519ce6318461b4f4f984e2cda7a6cc2718513d2e5298efa9e93321c6804f4798da34627a2c10f1a5d3d0e2a28d109e832b5c5298e6715b1389671289a5097216246094f3f9d7224f46bc4d0f9b36294c6874bb794ca01945db4f3d898e1d7c6c24f3b942a284c6ef4f39949e30a279bcaa90a813cd616d83911b093c565b1859b106e3afc78a4f339216014c5448e229e63173c6e74f2f941e28345934f2d86863a4a795cce718c13ca65428a7d1b052ade50b8e1c9763327c5d88ab71bbd35c66788d871ae20f5c1708dff171535c66788d8707ae35c2793cba11e4b2b4c7524f23991a2aca66bce71198e282c5594adb95b6335a642cc8517413c865608c809e3f04245684ef996463be269dc5971a753c76762807119493c6e5008eb89b2f2ed46cb8c371e32282c6464f199ce62fc278bc9c11b7d3c562568c049e270fd41c78f119cda2fc2787ccc71ce225f45594f0d9b2a2494736897d1cdd3c2e4a689511e13242c73b4ad79a362b5c6228f079b322a1a782c7e71d693c0e47189c70b9e119c6e78af91d2d3c062b68c009dff2c9475a4d138906344a77ece6718613bee6138e649df3361c63183d717153bde5f58c2a9deb238c2418e331752301c58d8dd69de72c2476c8343025637f46a44d4f8e1a353a778cb291a993bbe5508de69dd730dc62e8eea9ddb280c5028ba093c7301c64e8a6917593b7e76f8c8c97e72fcc4f185e10be205224f1c9df13c62a6a775c53318c13ba65328c5a9dcf102422e8ee59af22b545d04cc3965228e45008ab11986194429d8eb89dc728045af8a0f14a2299462d8d79157227ac29d8b271d453b865a98e7e9dbf39cc5058bf09dbb27fc3078ab89db728dc51d8c7317622adc63d8ccc98eb1ffc63a4cbb965e32ea5e7c98916be2f3a5d3cb7f172e2e9a5e0cb7f147a2f02660ca3916f233026c8c0530882202c46b83591b21363e02984411016178401c8d8e998728e45ac8cc29db32c5c5bf83430a353b5e4d2868f0b02237a698caeb0a4224d46984ed595da148432f85fa98fb273409688b118f93b4e21486d518253b4657680c10ffa17ea767c9a50182062c46f4ecd934a228c43c88de9d9712e443280b09acb262425c82811ac93b2619a879b18253b1e57685c1008a17ea762c9a50b820f5446f4ec395d614bc3218d309d83269429786cd11bd3afe4e68709082a31f269cc7090c6234e275ec7090d7a02c275dc709019e304a75cc9890e121efc6b24eb795d6066c6984eb595d606346984eb395da07742fd4eb1934a094c46f4eaf939a0a7463e4ead939a024463e4eab939a16fc63e4ea987be)) (q (ReplayFast.packedGroup 6 0x290c3898fb50ebe35fc6c087f31d1d3fde5208a3f1026308638f81e49f7b2b5c6878fbd19253fa664f8c4d19fd2f967f889891f563de47a9884b12de26245f286771a5e3fc45088c6d188a36640e885331fd2318461b4be59eae30dc5d34fe994162a845da8c9f191a31840878cfe9f7b3fc45058f7915422ed464f8c1b1f6e238c61b8c8d1eda33fa7accc1b14220e2c4488baf1e8e271c7ac49b19652306c7f88a11148628fc6b2823908321c6c65f89b114ce3d1c5d78f5996463cc27d2cb29056e2f3a7f3cb0f15253d765058aa1176a3fc47db8c37191a26247d58f5312de2ca47ae8f4110261c7c7f0c6e914022f3a7f8cce518fe3fc47f08f73189e3f9c60d879710fe345c5298a51151a27042a88fc515522eb46138c290fce2c7478287bb0de627646994f739a2e169c2a28f729e87169c7a14fe19fce33947f0855115193f867f38ce51fc22f7c5464fdf880e2eb27f8cfe719ca3fc42a88a8c9fe33fc468e8c7719ca31fc7f88fdf189e3e9464f8f5903a214cc6308cfe9fbf3f7c7de8a3b1f4a3fc468e8b571a3e19045e28c7719ca31fc60d8c35159e0dac5508c9f1e323ec465f8c9b1b3207442998c6119fd3ef67f88d1d18ee3e947f88fe719ca31fc60d8aa1193e3c6467f8fbd1e553e967d28d1d1fe231da7d2cfdf1fe23f8451d8a0b1fce339463f8c1b10fe345c5508bb5191a3fa47d24ac384ea34ca7f0cce5193e2a347f08f2b19fd3f7e7f88ce518fe306c33b8d1d151a3f7c63b895f954239cc78c8d9512bd3f7e6728a8d138231fc60d879714a629447ef8ac31fe233945468d1d16ae31dc50589c119ca3f9c63f8d1718361e5c43f8aa1176a290451f8c8d1f4a2e442668b991de22f941b24fdf989e309c61487e709992b0e5058ce5151a3f847f38c7f1a2e30d4567836b183621fc5508bb515863cac0e88c371b3232347ef8fa5189e1f0c7e28c9b13f62eba7f0c9c119ca3f9c63f8d1718361e5c4718fe11d2e03b457c89db18413f7e5008a0b19ca3f9c63f8d17183621fc33b8c35159e0dac5508bb51ce632346ca8fa51ea62e444b78fdf1a5e326c4cf842d1a653d666728c7f18363f9c7e28baf1b3230d4567836b15423c647d889fb19352b0e5058fe719ca31fc60d8aa1176a2b0c2998c0918c230dc7ac8c8c9feb112c6174fe99722112c7f44ff395a63bc27f8cfe719ca2f7c5464fef8a16143a7f6cb631d7d30ee63c8c3a9fbf2cb44488fdf1fd7359420c4fe993fa278465b4bdf99ca31fc60d87971a2e294c5288551138203b42668367184e2eb46148aa91372173c6e74fe393f6326a7f2cbcb1d4d29be3898d2e9fc3339463f8c1b11c63a527cbce6d1b293f162e789c71f893f7e5228a3f165a2d9c6b04d3784ea34da7f3cce518fe306c4718c9f1e963f9c7e98fdf1fae313c7d18f2b19fd3f5e7eb8d169f8b2c6c6e74fdf99ca31fc7a58fe71fa62b0c7ef8c0903a236645468fc5186a2b3c1b58c1b148a28fc4ba8fb117563e5c7f08c9b189e311c142821b14de04127f3cfc51e96339461a8acf06d631fc60d8c9f151a3f9c7f28fb11fc62f7c6728c7f183619846278b45175e2dac65e4bdf993636640e8853318c233fa7f1cce5151a3f1463f8c1b0cee3f8c6728c7f18363f147d88fe71e9630d4567836b03be326a5a2c9c10ada322658d8dce9fcb3f9c6728a8d1e9631fc5d582b7189d3f9e64f8fe71e963f941648ce51f8a262463f8d1718362b0c6448d9903a214cc6308c371ef63eec6048a3b168a2ebc4e48bad084e2f7a7f3cc891b3207442998c6119fd3eee4ba88e31d2e3a5457b80f71b723eec5d64fe599ca2a347e28c7f183619dc6448fe39b3207442998f5512bf3d4c0b1895e9913339463f8c1b1f8a3ec44ba89891e9630d4567836b13ce29144f28a3f19123e5c64d8831188e10640828bc5143a19cc6ad842714de3f765b58c7c97bf2f7c6514c8998fe306c7d88975186a2b3c1b58a45147e3e5c6448c9a9faf0a1410d8f729fc33d2c6728c35159e0dac5618c0903a236640ef8c9a9913354c6448c469f6325d47d84fd592be3d4a7e2cf4b19ca347463f8aa11f8a3f5478c8c371fc23f4c7958fdf18ed3f866728aa11e3230dc63f8d1d1a2e27fc1648c771fc233945508f19186e2fc463f8c1b11c634747c78fd71eda3a5c7368b09161e2b1c7ee8c429fc33cac51d8fe1168a2ebc4e48bad0eae3a240058cfd15713f866728c3513ce27946d18bcb19453f7e6728c7f1836238c68b8fa31d2a313c07b828517592f7e5ef8d589fbb1d1451c8d211fb72b5455c4fd997763a225d5c9c119ca31fc60d879714a629446138c290fce2c7475a84cd0de21e1c1b38dcf17553f5e6728c7f1836238c7d18431189d3f3658f89c1077e373a7eacfc513fa3d2c5218a3f16520b243748eb91aca24f411c871b14662ae27e5cbc11aa53f4638f8c2e9f8b33947a58fc5186a31fc60d87971f1e24945508a4114a628fc5288fd11e963f146728c7f1836238c7e58c23189e3f1c7d18f2a9f97339463f8c35159e0dac7a58fc518c214cc0e88d991f96306c3cb8a4114a628fc5288a8d13823f544e08a0119ca31fc61a8acf06d6318429981d11b323f2c5058c1b11c6345c7c78d951cda2ca475c8ea31aca190472184191f9a290c51f8ca31466204c38d4fcd9e563e8c74b8e95189e2be42038cbf175a) (ReplayFast.packedGroup 6 0x3d127d5cff11fd13dc67c78d951ee23eaa798cc8700153fd657a8af31b7d3e5e7c7897d1f2e3f527c2cc1b1f0a2eba4d8cff11726131c6f98ae31e8d3f7e2138d6c9f7b3ef47f88f7915ae343c5508c9f15823f7c4d88fdf1f7a3fc47bc8aa111c63fd474b8f3115ee3dbc78c8fa1186d26c62418f89186e3c647bd88c3142e26c45c48cff12ea2b5c6878ac11fe2291451f895f088638cc6f98b0115ce2b8c7b48f4717522dac3ff8f99178e35824d8c8c315ae343c5608f890906327c4d88a17118625d47f88a45147e110c7138e331be616d45808ae715c634cc69a8f47172a0a6c5c88a1f05a63da45668ba90b522dac5e28d60936333fc4afc9751d2e3a5457c8af701ee31646dd8d051ed3271c6eb4ff591c63f7c7f88f791fea3dbc57b8e969feb3fc456b8d0f1f7a2a8478c8c371f6e324a7efcad71a1e2b047de8ff11482290c7ef8b891fea306c7c48c7f186e3d047398f7b1b2a285c64987d302c63ed47a988a7022a35fc0b08bc91f1230dc7398d9502c63d4c5c489ff1af93fd67fa8ff11fbe3da40b187d31ef227044718b8915ae343c560895f186e3eb47a089b11d2e3a5478080f71ed526c64718fbd1fe23e3c4928aa11482290c5f88e6f1ea626c450b8fb5114e04546bf8161179227fc6be495f9fe23f7c7b487d31ef219dc5c48fbd15423c647bd895f142e3ed44538fbb1f623fc450b8f471482290c08a83611afe089c6538f989f773d0463f8fbb1a2d3fd67fa8d1d18ed26c67f88f791f1e3db47364f6995ae343c7f88f69186e3edc6494f699fe23ef47bd8be51ed13fd67de8ff1193e3dec5f28cfe9fbf2b5c6878ac11f7a3fc47bc8aa1193e3f7c7fa8ff113623d645f28fbd1ef6347463b4f59936233fc64f4ff59f1230dc78c8cff12ea2b5c6878ac113823ecc7fa812b058a110c73180ed099a0d9c7048d05137215b46fa4ff592ea120c74b8e9515ee03dc6de8c910ada29a45d44f018ada25d457c8af71e0236f27d9cb171c4e38a474b8e9501da2bd43ee8e2a93633f7c7de8ff11ef22a844d88fb31fea3fc45f249b19e8231fc7d68d17186e3eec78c4e99883a3bf25f2ca171f3d3fd67d98a170cee3fc47de8aa1186e3c644af89751f623d1c7cd81df17af0b2450b8a45148628fc6238c6f0fbe28242138e4317ae36c27d9c79711c63fc47bc89c11f7a2c5c7c78aa11eda3a5474b80ed1cda2bd43ee8bf112ea36fa7efcad71a1e3f7c60d8c92997f1afc5718df29fbf3f7c56b8d0f1fe23da47db8c929843290451f8c209ed33fc47bc8fbd154230dc78c8f6915ae343c6498a171fe23ec47a388e3197d3da65468f409eaf2ef473f4cbf942e3fc46368c451b3207442998c9f18562a4c5898b09189e300c3308745197e34846248418981f303c7aa4ba7954239cc78c8d951fa93f7e56b8d0f1f7a3fc47bd8c371f6e324a7cdca4718da3e6a7decff11ef23ef47ef855113823fc44c48fab14162a845da8c9f174e3d4c4fe8f311eae3da461b812b058a32347318fb3099a2e44704841d18e628e47fa4fdf95ae343c7ef8be51fe23de47de8ad71a1e282c74c8c929fbf306c6494e9991c63fc45508bb51a2e313c7db8fc5162630dc5d78e99191a29a47ef4be59fe23ef45f289fd15ae343c649844b1eb226c25f2cbe51f7b3ef47f88f79193e27844b389fd1ffa2e247b28ff11ef23ef47ae89671ffa2b5c6878ac11382282c5508bb518463fa40d88a7b09063d5c7b48c07186e04ac77a8b13191a29a43e68c911c121f9c55e4f659e823d947d68fa3161e17546398a39196d29ee4718e971d2a2be458980f71b9e278a7fecf5d14163fc45508bb51ffa2b5c6878ac11382284461182c90dd229ec2418f69180e04ac1628e631d3613327fecf4118fe3eb460d8c3711c63ff46464a7b93823fc447187971d2e3a540768af91626276c4f18c07175a373c53d83bf1e8e3ffe1b08c6e9f4731fc60d8c4f11c63e8a74dc7e71c11259e7f88f791f7a3d744e089891f562b5c6878f5312de058c4b38483183631fc7a08ac11846301c7fc8b130cda389c74b4f5d9eba2a347a04f5d95ae343c6118c931836313c4718b131d2d3ef67f889891f56282c7bc8ad71a1e327c5608fbd13823d742a88ba71ea63cc42418f571ed204ac1628e63099a2e6470487e7083a301c6398b5d14723a6a7aecff11ef23ef47ae8ad71a1e2b047ff88e314163fc45508bb51ff63d047d68c371ffa32327ffcc1b18fe3d0416486e9090628044e08a111fe2290c51f8b291f4a3a8c5e78c071c86077c5898bd71e8e3a5c77a83bf17513d767f88f791f7a27044c48fab14162c5c5508bb51ea625bc0b18f5d18fe3d047fc86770c0e19b44838f571c4e30dc64689851eda3a5c7628af519493a6e2258fa89ed33fc45058aa1176a3d5c61b8c8d1eda3fa2798c55113822b5c6878ac11fe2238c3cb8e971d2a03b457c89db1e623da47b58c369ed327044718e9715f23cc42a8879701da3a544ed8af510fe2c5c5508bb5191a37344c28f6d1ed23b3c0388dbe974f15444e0898912de259c7ab8c37174d259e58b867711c61e5c6978e971d2a03b44b38af5161226744ed85591b7e3a6c76088429ffb3db47f44ffb965228045218a3f0dd20b2475c8ea3127a390c38d8a3315713fe60b1896f1a5e1ba45008ff114222ca475c8fe909a21a7c5b78a4114a6))) (q (q (ReplayFast.packedGroup 6 0x2d5454689c102c63e4c6398a371f4a3d0c1fa8f791f2231146cc81d10a66318464f8f711f2631cc51b8ffe9f4b3ea45cc84cc948b39b46468c371f5a3d043468bf11f3e30da7f8c65116aa30dc56b8d0f15823e243cb8fad099a2e647f88e7918853e363748a0116523a8c409871f1f1933e67a18aa1176a339468e8cf9148a33e46728c7f186a34747a18f8f15422ed44f389e5151a27040b18fa519f2339461a8c7f1e86279c4f283f51d123cac5e088131fa628043748d64978328741e38ff69d1330dc7bd8a010dd22ca475c82bd1fed3e967368c8d186e3e9450086e916523ae415e8ce518fe306c3cb8a41147e13345cc88130e3e143a7d2cbf11b4625fc4c0838f17963cac7e98b55194628dc62181db17a207c2522cf4b0dde32345468bdf18ed35965cb871f16522f3a67ccce51a3a3d4c6ca8e7319f233947a98d951ce630dc630853303a236647c789251cda25f47378a01165230d4567836b18fe306c5cb86e9151a3a946b28a090472291464d88131f922ebc7e68c4f1fae3e9267ccf4b151a2f7c63b4f4f9226337a7ffcf4307ea3de45aa86ef1ee22e2464f8c7f1f22306c62287971b3207447c9853318c230dc6398f7b1ffe3d3c6514fff801624cc6288ad31cf21d4c7784fbd938a3ad2522ca45147e03940ef8c469fe32b5c5298a511d313d0e7a18ff11f7a3ffc51d8a5313c229445aa89ff185e2ae42ea86470022068c7068ca71c762f2c67c8bff1aee152c6778cc09c8b3914769c9a51da53d0e2258ffe9fd3271477f4ff19fe23fa47a18f7b186e3eb47448f411f6e2b5c6878551192532de6248d149d133fa45c48fbd1ffe28ec38f89ff185d3d0e7ff8fe917123d0a7cfca111f3d3d0e4fe8fbd14762ca45aa8a7315723f1c7a1893d03463ae45e58e4d1d1129ce51d8bd919453fa656b8d0f15823fa47c48c371ef629cc65b844b1ffd32de5cb8fff13fa3ef451d89e116522d5465b8ab90baa24f40d18eb9179639346518e89998a29d43fd4c319872274c3dd4a7395ae343c5608fe91f1230dc7bd8c1b18fe3d0453982c91ffd29ce7de8c7f1e823f1c7ff89fd1476328c0058cfd15713fa67f88ad71a1e2b047f48a731ef630dc7d68fb719263dac68e8c769ed727043cb8ad714a629447da8f6b0b9e373c7338b21186129ce539800b1ffe27f47448fbd147633f455c49b1963236fa539ce891f7a3ffc51d89fd14e53a262258ffe9f93290c51f838b14ce1c6a539cfbd19463ef45218a3f16522d546628d1114e629d47e4871a9fd31e5c0998fbd1ffe28ec56b8d0f15823fc47f48f7b1a3a30dc7d68fb71e8231dc4ff82c91926270477e8e89001633f455c4e89986e3ef456b8a5314a2347c5828b5316962b1c62188611d322a7a77ecad714a629442fc839508e213347ba87e71df93fa67f88fe91d12002c3208cfd1ffe27f47de8a3b16523ae429d8ab89d133ffc4fe89891f7a28ec744879713613a2663f8f4105923f1c3748e891a3e2f047948b3f197a34427a7cad714a629447e98f431e82313c54689c1099a1f9c7a749b19a2e3ef47ff8a3b16aa328c6628fd3175a3d0454689c11f693ffe7f88f711ffe26c44258f529ee336547b88e731f4230da4d8cff11362285c5058c0f1ea63ffc56b8d0f15822a8464f896f174e19dc303866d120e306c7c48e29186e3c644618df3160233fc64989c11f6a3e5a5d3cff113623e844d88a0b186e2e9a7cbcdf51a0926c67f88f711ea63ffc56b8d0f15823ef45508bb5193e290451f89b11fe23dc47a9896f15ae343c5608f971fe23dc47fc8f529f2f3dec7cb8d1d18ed26c62418c1b1f1230dc7bd8c8d1422324c4e089b10c0e19b47178e29010e13345cc8e090fce10746038c7316ae28dc7988ff11722142c69a842d1e8d3cc67a18d1f1e6227045008a111f7a3fc429d8831167a3f2c5a38b2d1d5a3d1c5d4842d1f353cc6798850e9f372c8c60049b192de3fc47a28fe89f973ef475c864119453c1e2ef836b1e0d3fe67f88ff9156a30da7fcc67712de3fc45508bb5191a3d147f44f979fe23dc47a98f8f15423dec61b8f890cee3e5c7a28f109f6b0d9c0764ab594223e7a7ffcff11ffe2ad450b8c0f1f6a3d4a55acff11ee23d4c7ff8ad71a1e058c55a8c931f6e30da55acab51ef53e366438d009fff3ffc56b8d0f15823ef47c68ff91ffd3e3660d8c7f1e823e347d5c39508e2344a7eacb991f513ffe7f88f711ea62a845da896f1ffe2b5c6878ac11f7a2a845da8c9f1faa120c60d8f89186e3dec64689891f8e28043748fab1926181c33689c11c5213344098e090fce10746038c73086228dc7e54fff9e8231fc7d68c1b186e19dc7bd8c8d1e8a3fa27dacb89142e3fc44b7816301fe3ed47ff8ad71a1e26c408a8a0b142e3fc456b8d0f1f3630dc7db8c929363306c6494fff951a3d027cdcff115423c647cd8fb11ffe3d1a7c6cff1142e282c6078f5315423e2461b8f1912da291451f8f8d120e26c465f8f4703be311c0828bc50ce6354c6ad8831084e3f746894f8d94163e2461b8ba69ff33fc47d08a0b0cee30dc5d34ab59fe23dc47a98a0102c62a347a086e91fee2ca475c82bc9f832d4c7e04fd59fe23dc47a98f8f154219dc7ea867715ae343c7f88f711ea626247d58ab5186e3edc7fc8c929fab3dec68e8fd517e23e347364fab9fe23dc47a98fab12de) (ReplayFast.packedGroup 6 0x2a3458789c11b7e2aa42b68b451d263e1462788e70fba34645ae8a9f01da2e645c48c749dc731146cc895717f233645f58c2b1ce22ed47858a9b081227fc6668a0b1f8e2b845e3825b156a2e44554856d1dc631fc5ae8c4f168a2a32771cee7165634640068c629f4b39d45978b5914723e947738d790ec62d043238ee91969405661a8c6d188a36646158a0b1f8e255c80a8ccca03330d46368c451b32255c5fc8cd917d630ac7388bb51e162a6c6068ff915662d7c5948a0120322f045978b591dc630d46368c451b3233645f58c15186a31b46228d9919b240645e08beb1856331c5e3867712ae2fe47388bb51e1633344b98ea7146e30641fa8f4502c62a32753cc3518da31146cc895717f2402466c8beb185639c45da8f0b153640645e08b59165e3fe45598a0116522d7c6638bc711c63a9c01d8e450eaa002c5d090170bde306480d8c169dc72fcc51c8cc31d4e1d8c771803b1c4a36a280ec0ff084234ba80dc3f51db1406661a8c6d188a36648048cd917d630ac7388ff915662ed4606901917d630ac61a8c6d188a36644ab8bf91ce22ed478582b1199940665f98cfb182a31146cc8cd918322fac6158bc7198e2c3c47187cd1d2533ee5948a3b1616405a619cb4f1865405e5aa8cc496172804005864119fa3ae4809c53b1571402661a8c6d188a366466c8beb2012305280acc3518da31146cc8c24a01f2e442ea8cf1163e3dd2804cc3518da31146cc8bf919b22fac6158e71176a3c2c606900914163f1c8078bf3202a28e451d8e7518322c3c8095015a01230d46368c451b3233645f58c2b1ce22ed46068bf91e16255c54d845d14163f1c8078bf3081227fc6668ae11af22ad40088b9115a6405461a8c6d188a36644ab8bf919b22fac6158e71176a3c2c54d9009181a11745058fc7201e2fcc20489ff1af2068c5e5801115a62ad45c88ccd15c22c2c80b8b9115c230d46368b5519f62e8280bcc19202e2f1c4718b4f182e0d0c749501799f62e8280ace7516b22e845958d1918fe1afc0068be31f25404e63f8d1720232f1c4718aa3175933ee5958d1918fe1afc00685d51f252c2e66c8b0b161e305c60c854b19f5403e61a8c6d188a36644ab8c251999402661a8c6d188a36644ab8bf919b22fac6158e71176a3c2c54d8c0d1ff22acc8048bf3201e30d46368c451b3233645f58c2b1ce22ed4606900917e6331c5e388e3202228ec60c87cd161e3a4a808cc3518da31146cc8cd917d630ac7388ff915662ed4606900917e6331c5e388e3202230d46368c451b32255c5fc8beb185639c45da8f0b153628045949006a02330643e68b0f1d25403e5e08b2f16b228e45f7500d96523a8c75c8cfd02b235f4805c9e917412c064488ff2a01330d46368c451b3233645f58c2b1ce2331c5e3895717f22ed47858ccd12e619dc8048bc1160228dc60c83f51e8a058c5464b01986a31b46228d9912ae2fe466c8beb185639c45da8f0b153640245e08b59165e3fe45598bef94022ca45af8f971d4e00ec7128dae9d4f2ca47538eb9195a05645f789ef17413b4e5008b290a7620c47518ed316013e5e5008b5f07163e5c7698ea2a0132fac6158c3518da31146cc895717f239c45da8f0b05623332803cb551d5a3d1c32380111c1e2b4c7438c338bde2e826b3c3f51e89384e49e8bc50c8e384c6b38c331abd40165a98e7aa0032c2c8004b0196be2ca45008b00a0070fbc7f64fe196523f82800c861153d3fee3fd85d50f8e34844f883649d37297c5bd4fa3842209f47914ef587ea0e3c7914a7b8dde1a346fb4c238dde1a347914f5d94da29ac6898f659a362b645608c809ffb0d0c749496794021ba47f9cb291fe63a927acc5df06d631546368a19143633347858fbb18ba14ca785cf0b12a62fda7ddcbb51f7625f46308c6d186e285c6464fbb98da284461f8f18959b283c5068f0b15352e5660f8cb91ddd3b7e76f8bb497eb31b45fa8bb29eaf27fc2258f571a492f1e60d8c7e9ac3112c5a98cc09f33299c3fd4ae79caa1cba7eeca01165a224475c4fcb9f9635e27cdc9ff05922ae2756c9ff1e8e3f2e67e8b55167b002c5ff4f4788962ae250fc7ff04d22402779cef3032e287a798ca650b1e349a6a4c4d713e2012a779c3431d223bcc2218af11be233c26fec811026237f46f88d4915e233c27fcc97d19b232f27cbca010716299c580ca351d4d3af65768ebc9acb280437488131ac93bde77b8fc6974f2fd47e34c0f976a3bdc7384cbd97ea331a5e0cbeb1ce93a264858d909db32c2476c4d5b9ab20ab46ad4fff95b215047338a4f166d3e4e60d825b19e22c7c6274fc79ce22aca7d2cb5915753c2e7858bf6956b2fb456a8d78948b33646068bf3176a2fac6158e7097e73c2c5f94cf999b22faa7c7cf431f1e2a845da8cf91ee23d4c5228cf91ee23d4c7a18f8f15ae343c5508bb5156a33e47b88f531e862b5c68783f51a3a3de47d28f711ea63d0c1fa8f79193e313450086e91f8e2d545948eb90c82347c51b8f9318e53e967bd8c3716aa3edc5608c931f1227040b187971f26204c6218a371f522e642664ab59cda323461b8fb71582324c7c489c102c61e5c55a8bf11a3a25fc4c0838f1ef22d544098bd103e2076c6218a371f522e642664a45948a3dc47a18c9f07ea1bbc7bc8f4118fe3e4460d8c450f2e36640e8853318c2)) (q (ReplayFast.packedGroup 6 0xac45e08b2f146e3e5c6d88ab11cf2320c4f787c700462e840ac82e71d7a34e466d4ba5974a177c1b58c5518ba14cc8178ceb204640bc4be8cc70bbe0dac62a8c5d0a66318467f4ceb9ff236646228fbb1b112e967ac8c451b32255c5fc8ee31b373c2c6664f5d961e3a5a811d02f20463fe46cc8c4518da291c52489ff1eba0b248184f5da04625cc2ef836b18aa31748178ae112fa331c6158beb1ff236646228c6d0a66318461b89891eba230c8038d9a9de728ec51e8ef29b3730247d18df30886257a5ddcbbb17fd40be8178d99188a366c2ef836b18aa31742998c6d1766318467f4e698baa33cc6908da913e215740254d9ba05e366462285df06d6315462e85331f7636248118c6d148e29246cd89ff059240c26cdd02f1b3231146368a111566177c1b58c5518ba14cc6308c37191a346c6cd8e69174a29ac6898a4d1496292452390231f7636245fa8f5d19d6408c8178d99188a31b42ef836b18aa31742998fbb200e3622675cc091f463db409582c51c4e381473185b513fe33ac6948d7d0c8e24f45e68bc51b3234342168ae7205940ce5978a391f2d40c638f8d510a3a111467e8c491afa27a46a74ef393fe3bca803c9ff14762d5451e8a6b200e3ab42258f4714e62d0c59a864703462f247748d091c1e39346d48e8700ba1fec2f7870516f53bce6678cb113d635e2561c0231ddd36266368a19143635267858a9a9327173c7b44ceb9712183c66f8ceb13823e2a658cb53147a2cbc32380111dd22f5465a87631cfd40b68168cde9a532dbc1488cdf09ce09d4573886f0b9e34a40918cb0a05f40bc66c90269bfb26bc74b4f219e422b62817ccd91dee2ca481189fd12ae2fe47718f0b15362a1c6368ed3178225744ad902f147630642258b0f1bfa3bdc7698bc1161e112c4fe8c6d13d20a447928ad113262cfc5a78feb182e34646a48b9315ae25344a58d891ffa139c0958e270b6a381c13e8ac29a932ca47518eb9190e05645a78c17161e2b5c6a4842d1b1137f66be893d00223ae47ee8ad3194e2e4c37482db1a3230cc60b83431a9237f2817d02319b2255c5fc8ee31e162a6c5438c6d1dee3b4c5e0895b12ba2ca44fe8f4f18322c3c2258bef00222b4c6198c17068640ba54bc9c10aa203b2573c4e71585264e4f4844b165227f45d0900d02b20e2c6f44d499a92331c5f58c2a9a932d744308343161e2b5c2418d4904fa264c56c8c811582324460388bd1d262b9c54b4d4990c20d0c5878c6d1d220b1472f8a9f173235246908b9111fa3bcc56d502f965224f475c8b930022329c5698b5f00760b6c4488d191bfa2cec62d4dfd90c22ca45d08ef116e627c45c88663173237f48004f4f96522d542258bef0c8e00440d18e0f15a62f2c6198e8717fd3b4e4fe8b5f165e28e45ac8ed3201a3d1c01d8c5a9b13306c56c8c811582324c64889c10fa619945518c3d01d93c965948d4f0dd23c925f3cb5317cd2fbe4ff8ab8990705945a68e7e999f2d4c5978a3b1dc233045ea88311d52369a811d023199e408c4c0897d0bbe0dac62a8cc718ba14cc6418d99188a3eec6308bef17e5320e7fc9022999f3fe46cc8f5918892fbe1588bd116b231ca65bccb7083140b60848d7e97d304245f44d4f8e3e3482811d0231b3231147ac894b2046366462285df06d6315462e85331f762fcc6368a1117662acc6308c37191a0ac46398cff188a31b468d8d9b1cd2177c1b58c5518ba14cc6308c371f7629ac6898a1112962fcc4b98bf51a9e311463685df06d6315462e853318c230dc7dd8a1112962fcc5fa866d1c4e40b43368e29129631142ef836b18aa31742998fbb17e62d6468d8d9b1cd2286c50c8f0b153629ac6898a49148e28dc5f78ccf2052326c03c851d19061bbc7ae871f19d636244e080ed0cca3d3a641cc451496292452385df190634fc7ae502d98123bd47b64d4f9a9e2d6450d85df06d6315462e85331f7628647858a9b1492291c4a58bf312e628dc66790291e8a14743778f5d0e3e204c6c44d4f98123bd47a2816319d53b2e5ac8b2f181631245a48e7d1aaa1d1c7654d3f90261c7c6a84c839c5e021c2168c831a7e39ac4768d4e9a7f0fb44288d3ea04b1c7c6a84ccf9a36366c734816319d534366cc8d0d19352fbe51b8b5920521d5468a502399b2409c4ab8bf91dc63c2c666894b17e6255c5fc8ee31e16333466c8ef715ae408c5aa8a8712ae2fe47858ccd15360ac45e08b2f146e2fba811cc1905622f045ac90230cda389c66783f51ed9408e80f9023204a25cc7a28cc717d630aa815c84b1a5d40a66288ce31cf6008c7234c839c5e021c5c88c8297cf2ffc720c00b126631446718e7b004639027f5ca01165222447f58be6935f04ac1628ec5135d409e5f58c1496032804580502587ea331c5f58c2aa047212c0b18c1b15b2324c640502199c6314a80fc71f12cd406e3e68ea787ea3a42580cd1915b62c02771ccd9181d36c65ea8db0a01333646074fa59bc63aa64d28ea8a02b2b845c88adb0baa1afc0068f92a03330d46368c451b3233645f58c15203230d46368c451b3233645f58c2b1ce22ed46068bf91e1640545f98957153610244ff8fa5203230d46368c451b32402466c8beb185639c45da8c0d17f23c2c5e3901517e6255c6668a0b1f8e26cc3cb88e3026625cc5748a6916ea31fc7718a3b1832) (q (ReplayFast.packedGroup 6 0x34527fecffd14da31b45474ee393fe112c6be4a8f9ffa2a3c6228d9912ae2fe4771898b178233347858cd9121630346cb897f154e36425e0cffd188a366466c8ad712ae2fe48048f0b153625cc4a58ee3139e29a45e08bf3081225744ad8ead183211747738e41161e33e44ff844b1afa00445e48ad3194e2fb46a78e6917222b6c35f8c9504b63ec46318cf104222c7c4f18f20992b1afc56b8c95042232fc2218a98992b120c7908ba9138e318c5918c951ba933e65058fc719f230aa756cffd0eae3ab2773c409165e28e45ac89ff157635e47738763127a2d047748eee978331146cc8ee3141630947e38cf9185536965698da49c832fac73a4ee3988a366466c90271dc631146cc8ff919b23bdc804894b1c822fcc4ab8bf91e162a6c5e08ee31ffa31146cc8cd92012252c7208bf31ff23bdc67d8c1912b625744e78b0f150e346465e8e930256110c7198dff1f752f067698bc094df2b4c6194fbb9be2373477cc3bf1df13cfe4fe8f3e9c833ff47718c451b323fe466c8ef712ae2fe48048f0b15360ac45e08e4118322d6438e895b12ba25cc80f8fbb204e096c471867714de0fd46638beb185529be65e8bc116b231146cc895717f23c2c54d8a6f1db23a445688f1f182e2be4589847d0bde05946cf8b5915ae212c0d88ad91ae2313c68c8adb0f8e09a465d4d9f9a5e2dbc70b8d9f0632338c5618e7c9f7731146cc8cd912ae2fe48048f0b1536390460c8fbb204e31146cc8cd91ff23bdc4ab8bf920123c2c54d8e411832306c5ac901f15ae25cc7ac8c451b32336465e866d1c4e3a527accad91e8a331c5f58c2a9f770fd46638beb18552b66425816319262b62720cb59146e390480b4ffd9ffa3eec6cc8f5918893eee7dd8a13142a3ff46668f0b19b2303a7fecfbb142e3ff46cc8c6d1889320e5a38ba0a033131c1b0811503ca32846a84b3396d231c27feccd9204e3ff47dd8cd916662fac80c8c831ffa3eec66c8b33142a284c8048f0b15362fd480c90151ffa3eec50a8a1320123c2c54d8a3b13fe10242258f470022068c5698e4d1569405660c845d13fe2b842048ad7089635f40088ad317da353c5c8901515b6003435f8be304b63ec46788211164a3ffa5f1c6bf13fe112c2048d7d00222b4c5f685d508ba353c5878ae115ae25cc5f182111be6110c54c4be389062c3c56c8f211926324460389c1012e03dc55e4c839cea285450990091e162a6c51c8b2f13fe3364570840915ae25cc2258d250022316c5698bd51906305c5f18c1916120d0c7cc845d16b22aaa7cccf9904222d648104f999d22238c2218d131be6230c7904be3881228e44ff844b1a4a068c7268bcb00222f545698b2f18b62f8c5a98ee11a3e27bc6a787fa98b72d845338c5a96872cec5a18ee6956b11745aa8ab514e6353c77385d516863e647544bbb8a962eea56ccc8115b12cce7dd8cd914163f1c5f58c2a9d5327fc51e8c5b1af1291658e8eb69ffb3ff46128a449ffb3eec66c8a0b1f8e2fac6154ef3990e2e525d2c45d022a1d7c38f8d4f02121d546248c87088a079416d8d509f773eec771cf59188a36644ab8bf9199a3b8c7854d1b938a36fa5c6c831029a378a6c4c8e7153d3ab651d8eac977728ec5a58bbb15713fee1c88ffa950f3f740ac8feb167e34527ddcfbb150e177c1b58c5518ba14cc6368bb318c233fa7ddc5df06d6315462e8533150e3eec6c48b8d1a3631b45d98c2b17ea14cc5d288e31de630247fe8b5914722cbc0b28b850ca20c646058bd51a12383c1e38ea89ffb300c5848ffc9d0b246c42b8de69d5300442f789ff1d523a145528d6b1666378c4188a650be634946f389ed14b2198a68dd019174a177c1b58c5518ba2a1c5c685331f7636245fa8cd91b32346c4ff844b20622844636503198da291c5248a4b14d62ecc8188c61200e30dc6398c0915623e8c7b28ad91efe3204686844b0a8200347cb8f750baa33cc59b89c51dfe10746494d0d9936343465b8b2b04d21f7c59f8e131c862fbc5198a8a9563177c1b58c6d176630ac5258a4711c63b645f38c0315622d3c7d88cb69f2f3ffc4e282a31dfd2f9e58787cd1d212e362ef836b18aa31742998a871f76252c5f98bf519b2362468d8973174a096c4718677171a31b45238a49149629ac5d98c61186e0ac46398b59196e00345728bd1156632345f38b75109606c46d88f9697cf3d1477a8c09146e40a45f387550586002c28e82b51d0e328c69f85ef1a4217543fd4ab1956630fc6464db196b228dc8148be70eaa0b0c28e8e871a7e17bc790900f1a4132de6cc8c9b196e34327cbcc0920362be45898d70971b28446364b019e8a34bc6468c97156532c6597844b13fe28f451d8cb11a4a27b44f58ee10632302c5ea83c71d52369c53285f3196a25560b486629e9f0a841b24f8b93823e2a543cc451b3233648138a87188a36644ab8bf91ff240247858a9b19b23bdc5d28f4f1832255465e88e3161e3a4a4aaced3178132f63e68cbc9e9f28ec7a74a87988a366466c9027188a36647fc900912962fcc66c8ef715ae255c5fc8f0b15362e9480c8a8718322ca4471867705622f045ac901f12aa0fd46638beb185525565ac89731db229bc60b8f1f0bde30cc0b2875518a225546718b6f1a5e212c6294a6f81fe29ba543cef716aa2ca45af8c451b322a1c5fc8b01171a) (ReplayFast.packedGroup 6 0x285c5088c3118e6310c6308be30a6625445fb8bf318ba33344b58f611eea40c45c48b5d17a22acc646847d10262a4473284210dde34ba818cd1d1a1e30d47fe8f7f192629b45358ac11ec23dd450d8c3118862f8c4a88a1917ee33345d98c7318c214cc62e8ac317e640c46818ab512ba341c73390151a1e29746878c3514362f8c4a88a1917ee33345ae895d1582340c2a08b4716ca30a47338d0d078e31246a64a5d986a285c5088a1b17c6254450c8bf7199a2d745e88ab3191a25744b58a9b1582340c55a86770a8229345248a471a0e399c1508d0d01721c946438e4b179a14746b18a5d170e2a4404684211a5e1bbc6a88e649ec330d47fe8f611a0d32264df8c889ec334746878a1b1862310c5f1895114322fdc6668f7f156a0c9c7828c929a1b286c5f1895114322fdc54d82a1156a40540254c31a06230c46878c3515862f247fe8f7f156a1e5c6498d0d1382058c2664eff963a0a8c1938eb498632b0c61882b117e53a467488d429863343c61a8be3186e31842998c5d129a2b0c7fe8f7f1a062ad44a98a1b1432324c6868c31056225744e08d071cce31ec77f8a9b19160a841348f60986330d47fe8ab50f2e15045c48c311ffa340c61a8a4f1ccd30c661489bd09993d9e55a87970c263d9a5fac7050aba33b2818cd0f14da29ac56090310baa3dd25e4c953143628644858f979b1e3332818cd1d172230d47fe8ab50636286c50c903117223ff455a825b186a15047cb8c610a66317438f8e651f5e1ffc6455031999a3c2c5f18c371886318458a853318ba1ffc6458b1f1ad20a8c6834b0192d62ad433b8a1714222c027cbcc351ffa2ecc6398f971a0d2b0e6878f7f1586324a7cbcb15156a0c6c58e82a31ad12b0e6878ffd186a15045618e6514363e5c61b8be312a228645fb8ccd20622b046838ab514da29ac1938f0508623dd2561cac31ffa154455a8797186a13344de8d0695873e5c61a8ffd0a822b0c6878a6d14d630d47fe8ac11f463dd415b9030958739946878c351582340c55a87970a822ecc5368a6b19fe27042a88ac31f6a30a45d689b917922ea2686c41d1a0d2f262e78dce9f471f9c6834f97986a3ff46838d0f186a31842998c5d08963e5c6458ffd1efe324c8188b911582340c55a825b0a8229b453589bd164a399c49c8f051d6a40547ba841d086239947d1900712153e8e68e8a1b1432377c54d86511e163e8c5f14f97986a3ff481885411f2e343c5e48c351ffa3dfc649903117222b0455a831b0f2e15045368a6b14362864686811f206134367ba8d0d1c7a02b45fa8a650aa23f146148ba90fce30c45d64f9786c23992686cd0f1efe324c55a890b1a1a0c9c7824d0d986a341c7fe4bc99a1e30d47fe8f7f192640c45608ab50a8229b45358b8100ca30a4782811f1ee9401e1938ae5085a2c946784f6580222f5473c4fff96b239e27d7cae5001a2c7c3e18faea06330d47fe8d071a1e347461a8ffd1a06399c7bf8c93137a40c47ff8ab5143628642ae8f65186a3ff46818e67089640c42ae90070a3a3e646879031186a3ff46818e670aba112c150804b078e302c558872501722f2409683fa97932f244858f7f1926401c15a864f13fe3ffc2a08a6d14d639946868c351ffa340c73389bd156a1e5c5d9840f1f2e096c62a8c8b18d22c940cf8ae510a210b46784f9798ba14cc6308c73083a15442664d0d99da197451d8d25052227ac70d8b9b0c793d966ef8a9b0ca23c2c5f18c3718c214cc62e8c8b164a24e475a841d1f47310c51c8b5b1cf12ac65ad8ce2a00f286c50c8c87164e0a8402550319a1e29b45358c351ffa2b047ba8f7f19263ffc55a8a1b143240c46878a6d14d630d47fe8ac11eea3dfc6498d0712162ad41938f04a0632a6c7858be3186e31842998c5d1916341c49c8f04a0430d9c3784a59980a29646a14f999492291c1648d5097eb293452389ff0e353ffe2258a4b148e286c50c8fff04d22fd27ffcb270fbe09a46234be3976a285c5088f76956b343c5368a6b1a262b02782c9bd163a3c1280acd0f1efe29b45358b990aba3dd46498b1d137a3ad25facffd1a0630d47b082a11ccd3e2e3e98f8a9ec3292c5238f61188d389e5ab85f91a3d2ede5b28661176e28263278d429c7338e45048ca9188d2fce5658bf29eb32ed47698c2b1ce13d567aa8f529587293c61a8e6695b3334463f85409ff33fe466c8ef69b3f255c5fc8a9b1e1633646074d619e963d047d68c371ee22e2478f8f7b171235847a981631519358652989e1146e27fc6b08bbb95722eec3238e0d19dd3c7e51b8b53165e282c7c789fd1572068c5e58cc518b63442640ca3716a63ae43208cc49a1f2b5c6878ffd1902340a4a9ca17183a28447864e77924a307668e8c1c92a325444a6890b12a639da568c95717f2366a748cc7109593f9672580b89f4f0a8477081691f4d2fee7f28bfa9dd726044c28eeb1dbd3b4e5f58c5d18113eee1b2882300953bbe7328a990a8210745464a999a16399465fca4f184d3c865108d20992b109c6ad4b4196822e82812ca49148e4092788c27d04223c427c3c9c71f0d2b6e15b8d5299f3301c58f8ba9077e3da2756cb231ed125ee5dc897a954f27fc7a34d6193fe3582796cb091e5936464b7884b0d1a34ba6cbc8f31bc530365898e969783075c6544a8f946e2d547708c510eaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36640e8853318c13a665368d1d17ca2c3c4d18b1714a6294461b8fad15823a647c481330f2e2a7c63b89c11aee2b047c488e311ce3a4a6bbcdbf0f7a13324f2ce6d17e134765368ce5151a39bc6218b7f1a3a3d2c5208a3f13fe27945cc86631f1a1c7c6bb49e599ca327c5368a8d1cde31cc630853303a22dfc68e8f4b14a629444f28c27185127966cc8ce5178e2b3c1b589e713ca3fa438f8c9b1a023e342638bd71c321c92737cce518fe345c5e3879714a629445878f4d189a2aa44df84cd184e06c46148b211b9d3d365298a511e9931365e388e31d261e5c5d689db189938ee4b489651b7d3bfe4e28efe94db29b47378e3a94db2a346728f79147638ea737cc9f146228ec7bc8ce71cde33946308f4b18fe30dc67f8bab189e0adc6108f8d1aef0f1c6c68f7b1e4331247904e3b9482294c51f8a5113fe3d1c6178011194e38ec33184371aed39be64f8f7919ce33946308a8d17be33fa68ecc9f18e6310c7958ad79e862e5455049b18aa227042664ad99efe40940f84f7d942e3df456c4cd1942e334456c8f371362306a60eca1715b13c3660e8f0c9d333a6456b4c5398a62b5a7f8cd1d1fe1319e50b827d18cd343e50b8c6698cb285c6324b37966e2b5a649cc931a1d287650b8a1c9b43285c6d04e19942e3862736cc1d1cd9310e68e8c429b5b285c6d64daf942e36ba70eca171c3937a650b8de89b47285c6d14e779cee39ba6f0ca171bc1284650b8cd09b2734746c94c779a3a31da560cac11a1d31b650b8c6c959f285c5675025954225fc4c18ede9eff2a844c089851dbd2e56108827d1dbd30d66878c931ee6313a626c9c10de12f9668e8c9f18e6310c5f28c4d1ef5285e6878a17171230d45ca8f7f192615447a0902519423fda50bcd0f1efe285c6494fe992723fa250bcd1d15ae2e545298a51186a285c5088f7b14da310c55a879713823a642664a6d9a1e29b45ca8c351efe324c7b58f411a1e270450b8b951f1e28e461a8ac119ca2ad43cb8a49148e3c447bc8efd1f82360a7b5cd0f1a3a30d45ca8f7f1926285c5088f7b186e2b046728ab51ed631da536ca17172a112c7c74f11983a2e5461a8aa11e86284450b8f111e822dfc7c78a3914da29ac5248a4713fe112c5ac8ab90022068c67e8bd51c9a147473c8f991b06179c2844b95972a14cc6308c37142e284450d8be312a228645fb8ccd15862fcc6168c3118123bd45d98953160233fa4a9cd0f172a14cc6308c3715862f8c5f98f7f02c6324a618cd0f18622e542998c61186e2f8c51b8ac317e630d47fe8f7f0a82254c6878b950a66318461b8be315862fcc7bf81631925254e4a98c231cca324c7d1800b18a23ffc5cc8cb892a7286c5ca853318c230dc5f1895114322fdc6668ac317e62ecc5808cfe9f47343c6188a37186a3ff45608a6d14d6389c7ba8fa319712f262c78c70972b2e5461a8c311ffa340c0b48e66972b34745ca8c3115862f245ac8a1b12a628644a68c7b15362fcc5f18c37156a238c7898d0f14da29ac7fe8ac114963dd42ea8b9515862f2460583c71436254c50c894d18f62a6c6818c47186a0a847334f139cfa3ffc0b28a3718ee2b1c795834316123a4a525cb9515862f2461a8ffd156a096c62e8a4b1916302c1e38a1b12a628644a68c7b1536340c2a08faf1cca1c7c62382a11ccd311e1b283910095292e3288bc51496291c3ff8269188d28266288a089a6f028469b4b9598ba2e547898e3d1a3a3ff461a85411cca184c61b8c31156a1e5c471867712de2a5c7b38a3718ee3cac2338e950ab234ba7b3cd0f186a3ff468185411cca29ac5368ac11ece2ad43cb8a971cce2e6c4b78fa31eea2e646188ff50c26315443f8677149a292450d8a191cf2194418c8c511816377c5e6875500160ad448582a10ec6252c4a68bd11c36103c6348be9078e3ff461a85411cca30c45368a6b08ce3cac7e18ffb1cd12fa66978b6f17d22a4480e87af009a261c69985cf1b9938f66878f7f19253fd655a88e3160a2d4c79584671d2d3c4e6878f131efe29245238a1b1432324c7fa8e3d1216204c4ae8c1f0e3e36127facd0f186a07d47fe8f7f19263c4c5608a6d14d629245238163102636142188f751f4632e2683c6511cf13c4e68e8b9518ee343c61a8ffd1efe324c7898b95186e2b0455a879711c629b45358d071f463dd42fc8f2b1d2e3a5407b8bad175226fc4b781631fea1f740764d079a1e3dfc649816319713c4e60e8d0f172a30dc6188c351ffa2b047bf8a6d14d6286c50c8a1714223c4c6878813186a3ff45608f7f156a29b45358a49148e324c4ae8c1f1aa210c46838f749e27242c6668ddf1e1619047898f2b146e389c7ba8c931f46058c65ccab50f2e27042664c1f9a1e30d47fe8ac1156a29b45358c1f08623dd4683cf051a0d307e50c8a1b0a3a2c9c64386731862307c65c8de69f833f042224c23942e28446114b959a1e3dfc6498b951ffa30d42a08a1714223d844098be31436254450c8bf7153630c438f90250a3a3bcc3394b9582c6343c50d8be312a228645fb8ccd12d62a6c61a8c5d18623ff45608ab510fe19dc2a08a6d14d629345248a17142234bc5b78c97156632342108a91021211f46bf869f044e329c5ca8b910e3e3ee47324f6198463992618cd1d1a1e2b0c61a8ffd15822ad433b8541176629b45358a1b1432) (ReplayFast.packedGroup 6 0x3c7c5d58c4f1fae31f45d789c9175a29443e9901119be1f1c5544a5198fe345c6b08c9f1f0a33fc78f8bab189e3f5c63e8baf13922eb45368bc7202229445cc8a95148228fc28e8c87056e143a54aca950dd23dec21382b71ab52a5615b8d5294a327043cb8acf06d6294c52883f9152a19945d68c2718523fa466f8c9b0fe6131c3308c6e98fb299c5b183ef18fa203456d4aa98fe62aa428e81f518f2315c7b28a7f086233b2554c2b71ab540465508c0f1b3207448088c089ecb29045218f649e3f35845368c7f1ef23f4c8084f658fe62e1a6b0cc9f1f0a33fc53689c1178e1e5c68e8bdf1ef228dc5a98d611a0215444ff84cd17323d9455c4d6194da327c7c28cff17be3de468e8d611a3a2d4c51b8c9f1f0a33fc73989c118fe345c5e3879715423c7c5f88fa917321f1c54a8c4f175a2d145544bdf97be3d2a7c2ca6d13822f1c3cb8d1d1aee3cac51b8b531f0a3d2c2a88fd509993e1663f8fd32023347451b8fc319d23c7c66e8f7a94db347464f8a6d18fe345c4e08bc70f2e096c567836b1f16404463f8d17162e27045e3879711c60d9c5d68aa91f0a2f1c3cb8f8b1a3a2e6476e8c7f1a2e2f1c1b38bad15523e1c5298c270f2e3e2c4e08acf06d629447d68c6117562f7c6148533189e3d2c4dc81d11b9e36645c98cdf1936244c21887f318dd3b7661b8ad71d3228e45ac8e7917aa00447cd8edd1e963c1a7c2c4cd0f7a06c46e78af915fe3a4c3ee8dbea02303b454b86f1171206c44978b9920222f1c4718c7f1a3a2b3c1b58a6915523e146e78af9160e2c6c7498c4f06862d6c67a8c371f5a31845638f4b0a6604047eb81d11a8a36647258cdf193610c44068f7ea0232eb480889c915f22c1457b8b1116262ebc67a8d71189e30dc7d68c611e9614cc7eb81d11fc63662536cc7719fe2b5c74c8a6d1aee28e44ff8fd11e953dfe3f98f3c99eb347474c8a3913fe33d473c49659542294c528896912ca3dfc61b8ac11f123e7c5e98b171a36309c6144bd393022f4c5058e77185e3d4c5508f7f186e3e7c6728a8d130a253c4a58d1d16f23d0c31a8c7717be1dfc4788e4f0fe9346e5758d1a985f112c7bf8c3715423e7c6728c7f1a2e2b047c48c2f13ca313c7df8bad15521c7c7e28f4a9f7f2b3c1b58f7f186e2a847cf8ce518c214cc0e88d991f7e337c63f8c2f13ca313c68e8b9114722cbc4e48baf17c23dfc61b8aa11f3e33945608f8906361e5c68e8fc91f522e6461c8a8d13a63f6a5f0cbe11e953f6e2dc87ba9f932d6468e4fbf9efe30dc5508f9f19ca31fc6178acf18c214cc0e889e5189e34745c88a3917a636646228d1715823e2418d8a41148628fc4538d7b0c8e00445e68ca71afe198c45b82ab17322eb47df8e6a985f27fc6174bd3954226144c08f8f1cda2fc45e98fc913fa347451c8b591fb63bc27e4c44b1f1d30be68e8a39185d2f4e7c78d1d159e0dac7bf8c3715423e7c6728c610a66074463f85d5189e26044c28e6d17e227f451c8d9915823e242258f47127a2f4c7ee8fc919362ebc7e68a8c977f2efc33149e59a3a2d6c51c87c708963ea27cfc98513023e7c7d089e49f3b31846368f9c9a3b34747c88ce51ee23d4c5f28f8f03b60ac456c8fa1186d3e4668e8f8f14162a847c88a211e962cdc4d88a8c9f233dc45f28f911f423d4c6228c371b323c6461281db15b126c65e387971361288659b8bc70f2e34745108e6f151a3d544e08f48944331fc68b8b37178e1e5c68e8f8f159e0dac64f8a21166e2f1c567836b14a629446108c610a6607446cc8ce106c2326c7f48c271851338668e8ce0944331cc6218c611ce63a642998d951e5607447a98b551442366454689c102c62a541fc8bad173619942138ac919be002c4898c3a9e93058c2664ce19f1e204c6708f4907de147464a8dac9843347461b8e731b2a30847a94b37966e347464f8bdb1b3207442998f5518c230dc63982b115b12f6e59b8d1d193e2f6c6228c6d1a3a339c5aa8c4518da2cdc68e8f8f14162a845468f4d188639cc78c8ad91b2a2f447a94ce799ce3a646218f4d15192f6e7aa8c61186e31cc1588ad89cdf31fc68e8fd319ce2a3474c8e6f1885279e7c78a0b1e86279c5ed89e108ce08446264b37973231fc68e8f8f193e290451f8b3718e6310c5f28c611a023a647a58ce716aa3f4c38f8365078e31246748d2114463a0a510cd93193d2cde68e89e717b627840ed8d8f1ee23d345464c4d9cee363a74ccf8f14163d0c5508e731e3236541c78f5299bb11145aa88130e3e337474c4c2183b60ac456c4f2195a63c82680cf8f14163d0c5508e731e3236546804f218e8a3482680c68d1ea53a6664a8dae9f1b290451f83649a3b112c68e4a6d95ae35dc1648f4a9a3b34745368f8d14da34744ff8e9915ae34047bd8f2102662f1c6108f409e433a645368d1d1a023dec56b89ff1e422f1c68e8be514da3a646808f7b15ae27fc5208a53147e294463f8c4d1732107404b8663189e309c1e38b5d166e31245558a211b1931365368d1d17ca238c58789a3162e3d0c74c8aa11a023c6463f8d171d26263c6bb8c9f153e313455489bf1b7e239c67f4f2198423d027c6cc93151a3edc61b8ad71e8227fc6108f8d1ef53086610871f1b1a3c841e34d0195422b5c5f28b0f1e86294c4c48edf132e3e346298bc711c63a4a6bbcc6d188a)) (q (ReplayFast.packedGroup 6 0x3ab41b08e5f102a010c6b78269171e16f46a58b99176e30a45328b6d1a4e16340828cca976f04cc60d87e719253ab60998c1b1cbe20547188d691b8e1f9c6494e39994e38e420d850e97cf34040998c1b183a0dac62a8c5d0a6631845f38bb519fe39c25f3cd010266306c60e836b18aa31742998c6117ce25cc67f8a8c97cf2f9c5ae8eac95ff2be46eb4ead9ffa270c6cc81331836204468289c718823f447588ac1192239ac60e836b1c6204c458b8ca51d5a2bfc5758c9b172a30a4732891b050a2eda5f3c951155d2a364858d9b159a3c3a4e1cd0119b2409a629c98318a52e564e38e310b9e375a4a8cc410e5e2c3c74b813318362b044a88133172a26447188dc71582120c72f8a691752270c5908dd292a332446498e311b8e2c3c620806f0e5e26f420e8e9313b61bc25cacb9502663f444a88b0f18821cbc4088e07132e3a4a5cacd011ffa04cc60d8c1d06d6315462e853318c230dc5878e6b172a34045da8133183638c46e38c7f183a0dac62a8c5d0a66318461b8a8d12162c3c5608e5f102a3104397848317ce25f46468f3b095a3d8c4e78d131d32301c7498b1d0546275c6a54f639a0204cc60d8c1d06d6315462e853318c230dc5f38e311b8e397c4088d0513862c847b189911ba53d8e5878c410e5e3a5a5cace65172a3d8a74cc21b16c62d7415b8a5897bf306c5278c7e97cf34040998c1b176a39c460e836b18aa31043978edf18ba14cc6308be7161e310439789971d252f9e5f38cfe9fa3340460d8c1d06d631547758aca9b3728545098d9a98a73b7c4a84a8d951a252c4d181331836310458b8eb112e6370c4e08c929e7339ac79c8c7e951b04cc5468e6709062b045d48e311b8e2c844e1894d12962c3c620872f1cbe3a4c6ea87cd0ada36d2733ca6919222b02546cc410e5e2c3c5514e1d9a0228045438c9b0896366460c8a3b19f629cc5aa8ab9201a191c53a8e1c96873f1460d8c1c955b313c60e4fef84d23fba632ca4f18c93c2e5f98f0b0562076c556501984d211f480c4abd96fe2af27d3c763146e3e9a7f0cb971fc13ba65988ee8945b28b45a1497996b228e473c4e8995123a2275dc9a51d753b564bc8ed49d8f25e47634d039a062a347334c7f9a0631fc7334ad7951a1502735cc7f0a8134667358d1898eb2dd463a4bcf972e2f3a78aca671e292aee51c8aba99e7112c6794f3f96523cfa792ca011e493d5e51c8f56a03b25bc80e500d93fa40327e5ca3b1f953d1e4ff8f4694a728ec68f4f01938e3c027c0c38f1f0140ce4df8dce9d5b0efc7564fc3946e3f0a770ca371dc1344651b8ee09e132b2c7844acd95962b327bdc68d1b713dde7bb8bb49e372ca41c58f1a997f284465f8c64999f28442a08baf18fd3de62418cc89e8333947e38c6118e533964be8c6118e6331a7dbc36b1935340e6818ffd9a023ff268ec93318ae350a536cb13154534066808a6d1a3a2a347db8ce5186e3d047bc8ccf1ef62ca467d90331a213d067db8c3714da2a347a08d0113fe347451c8a5315ae3f446294f419a0229b41648a8d1f6e33947a08c3715ae3de46678f7b165214ec5ef4d0194da34745978a531f6e30dc6808e9916b23e3c7bc8a3d146e31b40a688311c4a39140058fc3198a36bc2388a8d18a531b67db8c371f1e31b46228e991ef234045368a8d19263d047e990109f1f29b45468ce49f6f29b45468c9319ca3eda536ca6d19ca3e3c7ce8f7b186e31b46228d9903a214cc6304f9d94da3e747a08e0d0e4a3fda764c9a51d9138365e68e0d138229b47ce8f4119ca3dc45608d1d1482290c5508a39146e3d4c7bc81631d3230dc63b8f890f2e2e6c68e8b5914da3e747a08b7914a628fc4f08b9910261c7c7c68cbb078e33bc624874515552e6e1fc8b9b0cca2e1c7834aa194da33947c78aa11f3a3d048128fa11ee240947a9898b12ca34747a18e631b6a0e3c7bc8e6d1f8633a466e4fa19f422e644098fa89f4329b46728f711ea6058c4e084cc970f1d7c08a8b869cdb11c41ca8ab6a04b27fc1648fd09f5334745ac8fa895432a844bf8983204a2fc47368fa1186d3e765608f9d1a0230dc7c487971a3a29b467289e71ef22d4c51b8a3d1e863dc47a982e913823fc42668d1d165e2e647d48fff029a20c45ea8fa49f3b3e3c5368ce51f3a30dc7bd8ad7199e3de259ec28d1a79333e51e8d1d16b228e459789ff199e20c459e8ea8999f28f468e8ccf1472294c4f08bba967b39145138b3c9f3b29b46728f9c9f1f34745058f8f14722b3c5368a4114a628fc5d58c530aa2360c5cc844b177e3d1a6c1ca6d19ca294c5d58c5314163e3c5608d830f2e27042664d839f1230dc56b8b291ef22f7c1c58cfb1a212f7e68e8a0b1f1e2b3c64090331a212eae3748d1d14163e3c51c8acf16523ae449e8f9a9f5b2c4c7494acf941627f47c74a6d98fe34745978a6d159e30dc63b8fad1e562eac5ef8a3d146e3f4c7e18c4f001619041878bcb101a360c68e8a6d159e30dc7958a3718ee3eb45ef8c7f1fa63f0c5e5880d1756313c418803b0862354a6c1ce4513fe0d6c0a68f8f1fda360c2138ab6959f2b3c4098acf106205345c48a6d138231fc68b8bc70f2e34745978c9f1f0a2b3c6bb8f4b089634027c2ccff17be3de451e8a3716a639140058cc51f6a2eb2567ca6d18fe345c68e8acf06d6327c7c28cff1ac2) (ReplayFast.packedGroup 6 0x329457d8d30948330ac6e18c0c9ee334041b389c11fb20dac62a8c5d0a66318461b8e731b2a3f44378889700de310455f8bdf163a3b0c4ae890b14563a227fbca671d7d38365f58c2b19ad3eae7d58ac09f3b157463f501188622d744b34c3d96262e3c7498c3d0de13cfe5da8f3f17e52bfe07b8afe9667299c2c78b32988b3ff460d8e671fb20dac7358e25160e2c7c58e8c9b1852221c5318c709c4b37e46a588bd1d8d31b610d8fec9f1f11746a749d79b863c3a5fecb3117f93d8e56085a70a8a344a5e4ca6516ca2f22665cc1b10ae31fa5fec64117fa37965018a071bc9349e4de8b1d0de2352c72e806e976f3f641b58ac109062c745928c07023e326a4b6cd0113a23f641b58c5518ba14cc6308c371c5e38cc6978f6d12da32325c7c7e717bd3ab620e8bde9fc334047ec836b18aa31742998c61186e39cc6ca8fd10562076c7444e2b9a023f641b58c5518ba14cc6308c371ce636547e887f71c552bfe4de8abc9b7b34046de4c0d9ce23c3c5da8acc93a334047ec836b18aa31742998c61186e0fd44e1c38f1919388e68089811fb20dac62a8c5d0a66318461b8bf31eee303c5078e229357306c72fc16918fd35162748d129c6334047ec836b18aa31742998c61186e39cc6ca8bf31eee303c5f3ca151b1e2a6a6edc27d1ed936ce761867492a334044ab8bf9201235224d6c4cd137a2f7a6deca0f141a388a4c0cd01142a284c71149698d1a1bbc66b4f6f95c208447b74f399e723ff25efcffd18362f7c7358c289c5723047444fd9983630726ddcc731ce22ed46dd8acd1f8d35ee08a8d5894531c7c0638a3b14e6328c51489f50c8224cc6f08ad3140a3482515c97f1306323262fcf41183a317c2994a2994762bd46ac8a2914563f646bd4af58a3a19cc67e8a30979f27f413b8bcf1aa62d1c28e86731d7e33f45198ab89463340479d84091afa28c45f74efb9df63ff2549cd0118b93dde7bb8bf29be7309c5084afd95ae2842607ca13141a30fe61f8f7695a3340466c8c0f15a13de64e78fe79a262b024e4ce951a02276c20389c9162e3f9c47182c50886306c7e88f791cc6324c1b589c101da31540d887bd18ba26bc2998ae915fa31846f98c371b353f9e7fe89db080e272458b8fe715262be457a8af7162638ac4b489811ede25d46de8db919261bcc44c8dbf15ae3b3c7328f230a6626b463089c9175e313c4a8891b155d26b66148eb717322ebc4a88c4e92d31e5c4b489ad12e61ef40768d9b186e3184791853292d325a44e08dbf1c763b346d9894d18ee366a4b4cffd15ae3c8c6818533149e31846148c371a36366c4b48ecd129a36ca715cd0115ea272460d8fd11ef2324c1b589c118aa31742998c61186e36f462989871b6a36cc29e8ed701da1ef47154bf1929a252c13e82111b6536ee6398ce51ce228545098bb51a91323676f8acd156632346e1ca1514263522791cd0115ae28441b58c5518b9366e4858edf1b362b347914dbd93822bdc4ba8dbd1d8a16846e18dba9b7b25d44e08af715ea38ac71a8dbd0a7a370e0d880ec9d633ac46e14d05962e04cc0988c4118361cbc7e88d0517e23ac46ed8c9313823a5c74a8af5080e32944ba8be69bb704cc60d8ddb1732324c62081331fa22fc4758806f1c6204c458b89c1099a1ef46a24ddb9bb625d40998c1b192631040998fd117e23ac47188131162e27046a2cdc715d632926edcffd0266120c60d8ac11a0a273c6898e6b1bb639944a88c07162631043978be7132e3a4a6edc27d04222f9a4a8cb5d16c6299c10d83ef1fda12b415b8d4297e304cc2418c1b15823414620872f14da301c07b806f15463a545828bf11a023ff468280f718821cbc74a8aa3160a04cc60d8ac1139e344c2418a6d180e2d8c60e836b18aa31742998c6112a239ac0378e3112fa262c13e899907ea399410d8c9306ce376c5ce8d4517321bc44de8dc697e32fc45cc8c9306ce27043784bf19a023ff40998c1b158234144e78d131cd62f9c1088e6504360e3c5b18c1d06d6315462e853318c230dc4a88a091a02284c50a82b71a86193c0038b27189211746904a09931233947bb8bf3056e28244bc4d45986e39cc6a2864f000e314462482b71de22fc47a0897917e534160998c1b192620446828e5f13563ff44e18c410e5e04cc60d88111a0a397c79689d112a230741b58c55181a2d745608c911cd601bc4be898b0f9a3db45ee83f51cca34041428b9318ba14cc15b8aff173213345c48c7f10ae3f847a049ab8ada2f9a57fcaff17e62e547e389fd1fe52e566308c2b18e6300c4bc810118a2193c6764aff98c230dc5da8f191ce230ac601810119da001c6248ef09cbf270c0998c1b10223414620872f1cbe2bfc5f387cd19f2324c4df8dd295ff04cc60d88111a0a2bfc4d58b9495ff324c620872f1c6226fc57f8e96972b310439788111a0a33e47188f6899f32be474949ab931a270c4088d051c622c5c17583431d8e26ac5908dc6935738c44d58130981b270c09988111a0a2b04620872f090638c40988b17180e3cb45898b1b181a3b1c749899717ce26344c889ab9bf226ac6eb4be79a0204cc60d8c1d06d6315462e853318c230dc7e8881118a6381a4e1cb75026620446828ac11cce120c71889c317ce301c67c8b1316362e547b48b931ffa04cc60d8c1d06d6366464d8e6b1cca))) (q (q (ReplayFast.packedGroup 6 0x173c64c84689da339945ca8f9d0886306c7358ed113161f346ed8f6d07ea3a4c7328b0f1fb20dac62a8c5d0a66318461b8d651e823ddc51c8979177a3d1a768c8971836324c7ec836b18aa30e466b8c2b17d6336462e853318c230dc6468f8b1b32337c08484431e5a300c7b485d51da12e5656082850436344a6a2cc1b1a8a31fa768cc1b08fa012c63f80b91c962fd27b4cfd906d6315462e853318c230dc61c8c5308862c5c5608fd10906301c6d28b1314da3cb43e68e671b3636dc5d48ae91daa2c6c4ad8b029b4b2b042418fad180d351615b8ac11d3235146764c39931225fc44b8443162e306c7ec836b18aa31742998c61186e39ac56084831e5a3dc47328f01071e26444c68c391d262a8c5be8e6719222ea46d28c39131a26444bf8b171582120c6e18c0716363da47688e3715d62f7a6d2cf0f1eee36944bf8b1b1ed23b4471b8aeb17bd36966038285056e36947ec836b18aa31742998b7919962e526d2cce513462cf45908bde967b3da47688e369b87109c1c78fd906d6315462e85331b8630ac59e8c029b8739c45da82b717e6370c22e8da4967b0a14213838f1312040415b8745167a38c47ce8f8f1c4a33b259ecda51e7605646904da5881236945f64c39871e26244be8fd906d6315462e85331582120c5828b13161e301c61c848318362b045898c07161e2c141c78fd906d6315462e853318c230dc7338b630436324c4e08f8b06ce1bc40768b991712282456f8c2b17d633646cc8cdf167a04546a18ca91ab130e66898c391ce2331c5da8427056e2fcc6e1840917da3b9c22e883d1cea35b44848c0298730a147ec836b18aa31742998c61186e30ac6398c031996040461c864f18a2349c4bc8f7698730adc6764d279212284c50a864f000e2c9c70f8165069e35aa654ce4b10192b7e2418ac11626301c5828e71176a0adc6e18d4317da389662480069e032b042418e971d2a3c0407b8e6717513dc6461821112bd29067ec836b18aa2bc47ac8a40957b2dac3da8ebe988b306c733848315822a346038c451cd62d8473289c1157a3dc47128e6709062b045468c0716c227041b386f100de397472d88970b422b7c6548d2717bd2b7e733848315822a3460389c106ce1bc444b8f711fb20dac62a8c5d0a66318456f8e671fa227041b3848315822a3460386f10b423f641b58c5518ba14cc6308c3718a6381c4528b61112e2af44d58c39117a25ec5a98b4d153925ee4c58c1b1cd639947ec836b18aa317429988bd17be31fc58e8ec3064e242c6068c2b15e2300c7d58a37090225ec68f4adf9b76242c4ea8bde9c4b366466c89511832305c7208fab169628dc814800b1f8532a64d98ca90b9a2f7c58e8ec31ad2389449c8adf1add275658e8d2b864e3b0a622c367117a349c5ef4a9d9812305a61ccc1b1cce2704378806f1cba32a473188970b423f641b58e6b1a4e30e46a58a9d1bb230a45c88afb163e0e143428c4519362e8c66f82bd110e13dc1b24b619382306c733836709062b045468c070de201bc72e88970b423dc45b08fd906d6315462e853318c230dc7e88d2b0aa2399c2418ac1151a301c4e083670de201bc72e8ca91cc60a3444b85a11366230c4ea8e25163a2f7a695cc531c0e22942cb8d2b117a17347638bdf18fe2c747618d6917020c9c49c8b9112162b446dd8d9916b226ac5d18c9b08362dac595836516920f1a4eaca9d131a27546994ca995d62f7a6aecccb1f8e335c56688a50b2e2a646958b9d1ac52ec67e880eb17612ede7ec836b18aa2d5c5ad8af11ce92ec60368e069c432d6c7ec836b18aa306c3278007095a31446748e21153226045d88c2b15e228dc7708e8b1d0e120463f4a998c9e314460d8ab118fd3d3e3278c51146e39e259ec9c11fb20dac60d8e6b172210c428585fd1cca326c5d185511f6a10b40708e6316793e7660d8f9c951b306c7ce8f71151a299c5ae8b630baa350c3278c8718a212b475f8c1b18fe0b6c7ec836b18aa31742998c611e9e39f453083649e9f3d3c6dd4abd81ee2af2775cd011dd53fe66808ff89b3f34046cf4ffd95323ff2777ceef1ff93d666808f5895e334047694e859a023a12804cd01201132c66808cb0a05334048144f3b9a023cea799cd011e653cbe6808f2e9a17342c7fe4e659cca3ff262ecd0118b936a66808da8996b340465a4de79a02379a723cd011c8d29566808a549b3b34046ce4c2998523ff2593cd01164d377e6808dde99b3340466c4c199a023062546cd011ee2399c1b389c11fb20dac62a8f6314ea1bc4037853d1c662a8c60c8ed31eb236646158e75151a2d8c5b0895d19962d7460d8fd906d62f7c63f8d3115e22c945db8c9b16562d244428419000e35746b1840f19512d265978b49140e3b2a7b8cffd1a02270460d8e671fb20dac62a8c5d1cd62b042418f71180e2d8c55085a1112e01bc7318dff1be231041469001157e2f7c63f8aff1ea62d8c10d83ef1fee12b474c4f539cca15445ae8f531ec629d460c8c091eb2366460b8f090e0a257469885d50aba2c946b18bc319353d4e6808b5d16c6399c7ec836b1ea62e4c16d859b1f123f645c880471a7a03845c58d19127226a27c4ca590c9e001c6438f3312ba34c45928c9b1b3225442ae82a10a76143a7a9cb5d16c63fdc25685d514b12a86733836713821bc2521c97312ba) (ReplayFast.packedGroup 6 0x37ee6cc8cd912a22a6472049a78aa23f44629899f118637dc4e085cf13963ed429e8e2f06ce16844d38dfb18a63f4453d8f449bf7262c2418ac1175210b45c98f691fb20dac6fd8d9919362dac77b848318362b044cf85cf175229a44e58fd118a6230c6fb85970aa227047da8e6306ce22946ec8b9d085a3f641b58c9b16d63da45208b550ffe3884622898b181a30ac62a8c5d0a6631845478f6313f52a3e60388bd162a31fc6018dbb09022a3a6fdc5510b9e272c7e88c53118637dc1b389c11f6a168403789a70a7a38bc7278dfb114a262c2418ac117522e4c7b48cd915a230648048ff917d625246158e7112d22fcc24b8a3b1d5a3cfc6228b6f10920bd2710cf6914823f641b58c5518ba14cc6308ac109062e647568b8f1b76301c7b18e211ac53bde7ec836b18aa31742998c61186e3bdc7f58f769def3f641b58c5518ba3bdc4ef89dd12c237845aa81591a293bde6048e1d1ded258651d8b2d13fa3ae449e8f4692d325a47a249a79bf622946298fd906d6315462e853318c230dc7398d951fa2269c4b98e89054e25840dc499f8aa227046298fd1133e272c7da83670b4237ec62c8bb1134e25d46fb88a5132a186a5d8cc531fa2316453d89c1133e2f7c2418ac117523da47ec836b1762311457c8b051d862e04193893912162b445208d9919362dac3ff8b2b1c622f7c5d889c109062b044cf8ba9188a2be476189391fb20dac1938ad11b32326c7b4890b148215444e58fb51cc60a341b388a51a6a165c6ec88ab180e3d8c4fd4e319bee26247188a3b1a9a05641738bc51796357c53a8ca29763314c7e88c5914f615444e0899f13963ed42d08bb117be398c146806f1c9e38147008dfb06ce37b46f58f691582120c7568b8f1376301c2348c990dce34f469b89891772252424b4d379bee229469b89991bb214a44b18e9c98b32f7c2a889c1133e272c7da8e63051a14f42418ac1175237b46f58c531fa234cc2cb86e71bee32644ba846918b226ec57b8c44933f27046fa8b2117bd2ee67ec836b18aa31742998c61121629046dd8e311ec6332c7e18bb912f126866358d729333266469989a1133e0bd24ccc995132e0bd269acd35133234f2712ca3b1a3d3da660d8f691c4a3dc41628e331cc6324c4e085511f6a13344e58bdf1372264a7b8ce251ed2314c7e88ddb1ee237da712cc1b1cd639947128c929be331244c0845d1a4137be6f78df11fb20dac560848316ce2d8c64d8ba9001a2b9477c4c539fb20dac62a8c5d0a66318461b897f18a5361e6f78df119e2121c5c58d869c4b3da47ec836b18aa31742998c61186e2b047e884831382389429e8e631c6636946828fd906d6315462e853318c230dc7398d951fa22ef45158bbd1c4a14f47198f2d13823da458b8fd906d6315462e853318c22ba44b98ca51e0234145878ead1b123a4a780cdbb18e639d47808e71180625f45598b51056e259a780ce250a7a38cc4a68f011fa23da46fb8ae115d22c5c5de85a11e5a3b1c6fc8fd1129a37dc4c88b9513823f641b58c5518ba14cc560848315f22c3c6fa8ce517522d8c15b8bed1da205626fccaa31bf2272c5908bde9457242c5158dbb1f663a226d2cc071b4a29b43e689cb1636374c2b68c531bed3c067b48fd11e012ef6712853d1c663da47e88bbd121625347808e250a7a2ef44858c3d15d225346658b5b16f238cc79689c11ed23f4464889df13ba332c5ad8b9513160adc6a2800718923bc450e4c919bee2b846488fd906d6315462e853318c230dc485894d1fa237dc4c88ccb16b62de45ca8ac109062be46fa8ba916c6282456f8c2b1806059473e8ed10ca132465ca85a10a7a38cc7968ec71ed22c5c7ec836b18aa31742998c61186e2b047498aa31bf22df46488b071b862822780cf6d1e0237da768c3ef1fed30f67b48ae913822c5c4b98ca5129a3f440b18c3d071e0fd46fb4c3d9c6638bc61e8d2e977b389429e8e3313823da458b8bbd15d225cc6528ed102c6274461e896c977b332c5ca8bbd1c4530f62788e949da3332c5ca8e239a8a193c0038c5112f2388a712c9c11ed23f641b58c5518ba14cc6308c371ce636545608fd1090638947c589c118363f641b58c5518ba14cc6308ac109063b447bc80f706ce30f437880ed180e2e647568b8902c62e545b18c3918e639d47388beb176a33645f98d9919be10c45e78f0f1af6340457a8c5e9da325747b489cb1f163b4460d8ac1139632444e08bdf18fe26e46fa8b93077e120c5608b8f180e13a47568b9919422e547ec836b0862204c67684ad1c962a646ee8bc5101a25446258bc11b0932865ca8fd906d6315462e853318c236ec7208cd91b32337c64d843110260a843f98f3d19423fba712c90b15a228ac6cc8e89177a38946dd8d6513823da45c789ad20422f7c4e58b211bea1e1c7684d659356301c6b28c389c4b34147d9cb0f1d5a2afa5decfd11fb20dac62a8c5d0a66318461b8e731b2a242c5158e8912de058c4e884fd177a27047d94bbd8cda34ba6b2cfd906d62b042418b0716ce2d8c64d8ba9077e37d261ccb5b172a10c46a1864f000e2a646288e23147239e2768c9c11ed22f7c5908ec29ed3306c7358f691da2225c60d8c931f1627047ec836b18aa31742998c61186e30e462984431fa2376c2a88fb51b36261c2668dcd17be25cc32b85dd1376)) (q (ReplayFast.packedGroup 6 0x35324fbccfd164e27d64fa89f71af13d3e6018af1071e3b627fbc2db1fed3cd64cf88e31a2e313c5368bac98db343c5568c6d199d3fbe62e8532a01f29a45d74f1d933e1e5c78e4ca9995233b2560d00f15813dd67ba8ac0993b32745604ba997522b024f1c9e31581301e6038ac09d572d8c53383ef1d5535265898e969a77165c69d874d1a813e0e2b68b1b1f053d1e51d8f469f6f343c6b88fb697f30b2455c502b92de40aa4abc95717f240246a44bb798160f1c4804c7180ca31c2689c7631cf9265e4cb8e969f3b2d7408f8d42932f265c7494dd198f62a6a5cece71176a275e56689d699573c2c0ed82b1151129ce2258a72964725bc377902aa00713a41428cec990b17bc0b28c851a212a665978a3b147a3444660865117aa20c475d8da6a0172ca44fe8a3b1a3e002c4998cfd15a6402c6bc4f69984e2842546ca1514262c9a4fcc9f913ea378a6d0c9dd13be36827cbc90b142a284c7cb4dd98aba37ca4bacc61133e04cc6158c732002300a76cc99f11c63b62753cb0903863a9a4cfcc1b19262b0424189c1133e225c4ba8e671bb225d47338367133e225c4e08a8d0de137666038b8f20412a364ba8a8d16c6306c7338367133e225c7358a971cca37645ca89751ed2400c54c4975933e225c4e08f6918a6306c7ec836b18aa31742998c61186e39cc6ca8e6b15823f442418ba912ea0efc5918cab171e2e72655cc071956267c0988f69172a37444098fd906d631547ce84311b322e545608d13133e225c4e08f6918ba14cc5db8f9d08622e5460d8ac11a263fbc60d8ac11a261fcc7ce8431172a193c7258c87101a3cd463f87e50a1d3fbe67684e918fd2ede66f87d30cca0fe47568bb71fde001c7258a9919d220345648f4f1e821ba47948e829ba3336460c8b571ba224cc5698ec31d5a400460b82b71e423bc47fc4ec396ae2e547ce8ec29ba333645f5900918a6294c5f98fc31fc239d2655ce650aa232ac3328b9d1ba230045ef8c7f17323ab46ff8e0306be220c4dd8bb719323be42348ae512de242c5688a411b76366476d8cdf0baa11f47af8cd29fdf2e5460d8df519d925d62418ac117522e744cf88971f16120c60d8ac11752344c20189c11ed2314c7ec836b1cd63f445cc8b8f180e25d4756848315822e3c6038bb71fb20dac2188fef09062b045c78c07172a3ab45cc8fd906d63b0c6cc8c9b19be2d9c3f98dd91c96203479e4fef98322a646cc8dd916ce326a4bace650aa2173c5ef8c7f164226ec2748dd11802380c1af8c9908d225d44b98e0712162b4469a8a411b322e442d38c9b19be11f467687e51fde193a6fac4e918fd2e764cf8897138213345ef8b211be237544978d309fdf321c7f74ec399b23b0a4cfcf69183639ac5608483133e39945ce8df517322e3c6038ee11f563512770cd1309062b045c78c071d5a2e647d58ee09beb120c60d8ac11bea2ea47158c071cd6267c7328b9d1f5637da761ce41146e39ec628800b1f8537de8018df69beb37d45908bde9beb27046fa8bdf0de63b0a715c9c11c56306c735899f1cca2e747d58a3d13823f641b58ac1090614f47198e5d183639ac4cf8e65173a3eac7ec836b18aa31742998c611582120c5c98c45163627045ef86f31d8531165d48c4515f22c1458a8b0d1a9e2e4c7d589c11fb20dac60d8e6b146e3f0c005864112a2299c75f8abd16d2326c614826d1d85353e6dd8e75180617bc6a7871f189211144098d529cbb39745d48c4515f22c1457b89cb146e3f0c005864112a2299c55e8c9b1b0e24e40068c2912162ff24e5cfab1fb20dac62a8c5d0a66318457c8b05162a2c346fa8dbb1cea272c60185ef1a9e1c7c1738bcb1d06152c6808e7514da3b4c5aa89671e8138ae266902117be272c5908ec30f0e39725fecb6917f9397658d8df492a336648148950973b267c4e08f6918a63f641b58c551582120c5788b9d180e2e3c72e848315822e746038b8f1ed2290448589c11c562c146228ba9163634ac5ef4e2b9ed23f641b58c550906306c5608b9d180e2e3c5208c5d181239ac4cf8e65138238ac4d58b0d182e17bc0b28e7d18a21d545554e2b988a2ea44858c1b1cd62c6c7158a4f1a5630a2715cc1b18fd397673a8b15188a2ea458d8df5077e37c40378e5b1cba38ac6a58d690b7a35ba6f8c9c1036213326f7c1651cf92e765608b9d1bde001c6248a8d183639ac4cf8e651ed23f641b58c5515e230ac2188df0973b344c5ce8c1b1ed23f641b58c5515e230ac735899f1cca001c2188b5d189237c25cecc1b1cd6267c7328b9508623e7467684e918fd2a667568a989be337c47788f0e9bdf2a3460d8f691482242c60c8d991bde39ac4cf8e65172a10c47ce8d429bb32e545cc84311a852a367b48b05176e3ab45464d45a00635126fbcf9d1a89400e00384ad19d2389c519ca3320053b865db8c1b18fe13a47ec836b18aa31742998c610862204c676864f000e392c6288c8719d2203454c8ee11026306c63f82a100953b866dd8ee1146e2984745850f150a3cd254ccfd906d631545208af1153239d24cfc551133e173c4e58fd118a6230c6fb836713823ed42d085971cc622946ec8b9d051a120c5608ba9085a3da47ec836b18aa269c0758d41172201dc48c8c0716c61f8c5b08b991d5a2edc6b18dfb19362e8c78a8f6315e23d646158d5d1ce9) (ReplayFast.packedGroup 6 0x1cac7434d1195ae399259ccc1917d630ac66b8ea7182e30cc0ac8eb90dd22ce2716ce2d183228dc6888ebb1d7200ec6f14d1196b23442716cb8f1416351c6cf8cd912e6359c6638beb185534460ac8651174227bc6884b7196e240246554c259b3e33646128fc717d630aa5fcc2c9165e28e45ac8bf91982191c49e87631bc6299465a4d4799b2409a78bcbdf162e3c5a59ccad71cc938364a482111c192cfe7ec8f2c99072cfc6414b4196722d02522ca451cd53826704861f1a8d25267ec8e929c1b1f347064b119fb23a526cfc90b1b3d37f66278e6a98cb267c6318cf1163e278a7b4cbdf1ed23c146324f7b97be25ac4618ae11ef53f467ec84671a913b163f38cbe9c6b2a1c6454cc998362ca44c48cd71efa0e2c5008a0b173a27346648bad1ce22ed45aa8bef1d722fcc0ac872b0c823bc45c88c331c6a11c468786ef1a7538d67438e829beb37d43208f1b1bd137d65aa8df516522e746198a0b17fe3a1c3958f1b1bd137d60ac8f1b1bd12fbe5ce8b55165228045058cfb14762c2e5858bff1fce2fbc6bc8f278a7627a47934fe78c8e00447078ad318663a1a7c9cae51f253cc65b286211e61291668b89b3a01e2eb25d3c9b3174d332e5078a0d1bbd2ac65b1821b1a852e563cb8bde983721fc5ef499f84b62f7a7ecc8e317bd27560998bde971f19dc5efcbdf09062e3c60389d51fb20dac62a8c5d0a6631844cf8c1b08622e546288c7f156233fc5ce4b9589062e3c6038bdf172a27546658c1b0c9e29146768df51fcd2f7e60d8e6b1cca3f641b58c5518ba14cc630899f17be242c67f8b9c9407280c5028d5497bf3f641b58c5518ba267c574897317be1c7471a8ec51836324c4e0899f1fa22c5c0a58b111bf93b16604902697bf2f7c762895d12e6252460d8c930aa227545bc8483171e301c4e08fd104fa1bbc24b81a707d213047168e031c5237b46eb8dcd01da2ea40268a67193211a45c98e4f1ec63fb47a04e4f9fb20dac62a8c5d133e30248134bdf97be3b144b98ae9129227545bc8c1b192627044cf8fd113661a347588e4f092d38d64ea8fd906d6315462e853318c2267c71a8cff196138d67ec836b18aa31742998c61133e33fc5ce4bdf9fb20dac62a8c5d0a6631844cf8cff19ad3b164ad897315d2252460d8c930aa2120c5c78c0713aa2d6c5bc89c1133e3f447628bdf137238d460d8c930aa2120c5c78c0713aa332c5ad8fd906d6315462e899f18a63f4458b89b316322ea45338e671b6e120c58c8ba91cce267c5338af315de2c5c4ae89731292306c6498551171e301c4ea8ccb16b62de44e08fd906d6315462e8e4f1ca2394c72a8e571cb2396c29083a89cb7396c24b8b7713b2120c58c8ba91cce299c4d98b171836324c2a88b8f180e27546658b5b1382314c7e88e2f130e40ac80e899b1d3e274c2418b191752399c4cf8a67162e306c6498551171e301c4ea8ccb16b63f641b58c5518ba398c1468f5b1ec6290a4e9c0ed13a6335407a828d1c06398464c8469172629c47b18a371fda341a538cfd906d6315462e899f1812409a4ecc53d010e03b402689db13a6276474f8a711a6635042168d7315ba31ac4bb8f5b1ec6290a6dbc6fd1b6e3d6c7b18c09204d38d671a8eb1135e14f404384ab0aaa196c1188dd71b9a393c07689c9092e01344e989d917a23a7c6998d411c0e33542168d73032e2c0c29082351ae92c0e76a8b0299ab165c5c78d3b13423352521cc09204d3b165748c1b192615444e0899f1fa213342d0889700de3b145218f3893ab306c64989c11fb20dac62a8c5d0a66318461b8e731b2a39ac4cf8c531fa227544d18ead18823f641b58c5518ba14cc630899f1636120c5c78c07172a27547ec836b18aa31742998c61186e314c7e88ea115f626cc58c8ba914ce0fbc7f686731d6e261c4c58fe116ba0adc4b38d5305923dda75bcc1b19263ab44e0853d099a24bc75b8bde9d43306c64989d51d5a270471a853d099a1bc449787d30792120c5c78c07172a306c64989d51d5a27044cf8bdf18fe3a8475b8f79160e299c1f78eaf18ae3a6258dc90b19fe2e72620ce650aa213342d0889700de14f47628c4116362bcc55f8e8914863ce258dcfd906d6315462e853318c2267c71a890b19fe2e724d0c0d115ba26826e0c7d313b63a824eacfd906d6315462e853318c2267c5574dd79836324c4e085cf1bae2c845ef4fcf84d2204c2638fcf120129162418b8f180e2e547554b8f9836324c5c789c11fb20dac62a8c5d0a6631844cf8a45112e2f7c4ea890b19fe2e72522ca451b822bcc57d8b1b1836324c5c789c1099a1bc449789d317be36cc6a54a459836324c5c789c10a7a13344978a4517bd37064cf8fd906d6315462e853318c238d44858cff17392c6e2418e6717522c6c7ec836b18aa31742998c61133e2c6471a890b19fe2e7258dc4831cce2ea458d8c1b19262e3c4e0853d1bae06c42664e3592e62ba460d8c931382267c7e88ecf1c6932c67388bb519622fca7adcb630b2e34ec6998b9117263d6a703c97315d2267c6298fd11c0e36d476b8dc097b32d5c2a28d1e94a728ec52989ff05922f627f2cfe512013b0e4f681e493af39c45da89d71e532d547788d2108ba3c3a712cb551c493d264e08f48995732ac5f94ea594023a927a0c6411f85270e5898d49132e270a4fbc9f71406)))) (q (q (q (ReplayFast.packedGroup 6 0x325c485895d0ffe17545c88b9d12163e4c77f8aad1bfa0dac732900719353e4e3ff85d51722282c7e38b9d12163ff44618cbf1e720dac7c94e759cea2bc45ce890b12ba2e445058fc715c23dbc687836b0ffe326c35f8cf1164a3ff2720cb910baa1ffc7c94ad58aa2270466c4971973a409c4b88bed88122fb456a8ee292e331747388bb517e625c46048cab1c813e4e7c98c9a992f2e748138c5d192e302472088131ce22ed47c7875502b233f45188caa992f409c7388bb512e22fcc5ce84091dc600445698f8e92e32e74485902714163f1c5708971071e325c6dc81b11a5d3b0e6498c4f1dfe3b0c61450279ce22ed48138c5d2022331c7388bb5204e2fcc6a4810f16462e74485895d162225ac5ba8f0f18ba406c6b38af9160a2bdc4ab8b890362407c6f88d990eaa321c50f5011981232ac7204d49a04e31742998c611a922aba588ce71176a331c8138bf31a9239d462e853315e23f646018b4f1e1e2c447388bb5204e2fcc7878cc7173a277c2ae90111df63c2c3778e7515e22dcc5914b11a03e2c447328a351bf935267388bb5195528d67388bb517e628d41fa8d48962339c45da902717e6331c5ce89df1e161bbc73a8af1162226745914b73933a3a526f8ccc71ce22ed48138bf3021e2e747878b2913be407c5d08ef11be22dcc47685d5174637f47328f0b0dde0fb473a8d2d0f9a2bc251acc0919563902598cb3114ca28d2813d0271e1e2e744fe8b291216318c5ae8a8713d20dac5568afd1f162cd46598d7d127a3c6c75c8ccf17262f7a4f4ca8713fa242c64d800d13d2112c4fe8b291e363ae437483f705b628547c58cdf02120a446be864700222f3470a8ca71b0235fc3318a5715023a3a4f4c93d02b23b8c6be89e919be3c946908f8b17222b5c6498e65085a3e4a59ac00d1e0a32fa6bec60f052235f27fccc291d87293c6814c639e1e318c7878b9d1652112c2ea900d1a9a0b6c7614c63973a2ca4485844b150e40345c9838b05b637445c88a1306d6326c572800d18c633c458f8c9c942728445568ccf17be2b5a78ec7d31e3937462258d4d1d871d5467e8c871d863b8a813cc5d198e14cc6309027155e30245878996942b2b5c6498e65189e3f145d74957962a2c4c4ab4d359652280432089331d722b4c5c986e91de2343c5c88d349833306450a8a131ba130667bb8a0f141a3742809c9ff20252c2e4ef89dd16aa2ab47b98e25201619045168de098273da457e4c6395ca318a800c53318c230da631c3bf18c53226628864f18162ac46d790031be537c66f88afc9bab212c58b84671a363a542788d2e9be332fc6878613137a3ed466c89b9142240cc5224d1d8a8a34745ec50338b9e40ca7dbc2a11f75267e1938fbc9a771bbc7a24b9582d237ca5d3cb1718122e9a593c92f19b12a26485805315122c9a755cdf31d5613a47be4ea79dbe2fca563cf2b1e5a2b1a7eccfd91d4d3d265ca8f4893873f644e14c1b983634ea69acc1b1a6935267ec8d489b3336644cf8fb6932f3f644cb4d31972a2c844e083271a6237c46ea4d67971e359a7d6cfd91f5940865ca90209e5b3f647964ba39746366267ccfd919f12f7e6448bde94db3f6453649c99fb227226edcfd91bb53dbe7b78bde9a37346c5ef4e3b9c762f7a7c3cf8717bd3be64cf8ef8a00f267c8034faf933e3eba7decfbd17bd3bfe77f8bde9fd33fa45ef4f059e0a2f7a54bcb95152d27564ea90009ebb3f647ae4f8b972a3e2a560c99f1581406e7ec901a92bf3f644af4fb5972a3ed25a2cb4517bd35c64cf8d709edb3f647b64f45971e3d127e2cfc517bd3e067c08bde9f633ec45ef49a5934a04b412f8c129d6b3ad45ef4f039e062f7a819d03317bd36e66dc8bde996732cc6cc4c9b99363662551cfd9154534b66968bde99bf337c6cc4dc59b8a2f7a6e7cdcf17bd36fe6df8bde945f2e545174a9f93aa2a7a631c99f18c52afe4ea8abe97bb3f645ee4a17942e057274bcfd91d2d3a567ec8e949d273f647494cf1933e33c26a0cc1b1a812dc65ca80ec99b32e542665009972a1bc2697cb8f1a5d3406680875899532e5407686f117122e646548d5294b31d543278d4d168e2962807c41d197d3e0e5ef8b9f1e6a3e0c8074d979d76365a5e4c6211791255e6048e409a8f15743108a5496472e3c5914d999b32351c4ab900919b22dc45f989ff161630647fc8fd91616306466c8d47161e2cd465e8e929ff3390451c8ff90c8e00447648ad317aa2e143b1816513de305c5a08b0917f2383259acd471616306466c8b3517be367c4ab845d20122dc45f984091316351c5858c1913fe336471f89b71e722fac6158cd71ede3ff41648d7d0c8e00445698bed056e3cd44848fde966b2cfc60b4e3f92ae40245b88bf30812117471f8ee29c1b3f6477d8e0d1d2d38fe5a786470022342465a8ad300ba30cc71f8b351d353fe64ab900916e22fcc4ff8ab91af214ec418840913d23fe45af8b291d723a8c0ac8e4516762e82585c95720122dc45f989ff14762d545168ff9165233ec5854a2d947627fc2048a2d1f9635e43ab864718b62ada54cca3b13fe2d4c54c876313d635e43238ee919692dc666c8b711c822cbc6128a0116be255c5948e2d1fb2255c66c8b711c8230945948a011312212c0b18b3916b22ca46428d11146e2d645948a0114161ba46408eb917f6) (ReplayFast.packedGroup 6 0x30dc7958b551b2a39cc4af8c371e563c3c60e8d1714d22eb46478a3715fa310c63b89c106ce403c8044ac9983a3f4c5ab8dd908622b247be8b631562347451984ac95932d5c564893319d2315c6a1900316ca36a24afc95f18aa0dac60e8f0f13123c346a88baf1efa15b421388130e3e2a347c78c49088a35647eb8a12951b257c62a836b183a35445d78f0f0e3e204c4c48f0d1efa109c2b68a8d0a3a2bf46ac8bdf1fae2ab26a8cf0f13123c346a889891e1a3c3c4af8c5506d6307468b8a69175a0fbc53389cd1b2a39cc5cb8f8f02b231b45368c769aa32a343aa851d07de204c38f8d51144a34824afcd9512be30dc739495f98c231742994e7598ba14cc6308c371ce53c3e6ca8f0f1ce639d41b58d0f0422230c4af8c769ceb36547398c3718c214cc62a8c5c9e1f36547878e751e5631842998f0b18c214cc62e8c5506d6343c630853318ba31541b58df3142230744c48f0d14162d5462a836b1be6307448582a112fa2ab42ea8dd91ee63eec6438a5894172a345058aad168629147da8f229e1732fc1b58c5518b93c3e61b8e7294172d542ea8f7314b125f61938c5506d63c1457e4e759b2a31dc7394fef9fde30da5dacc3f17e535565018d9d1b4627c45948d54976f20c42f98bb69ce33ffc657ccaf1f752ede5db8e78985730ac5cecb9d1ce2277c5da8e7512fa282c7878bf31e163f1c51b8ad714223c0c1b58aaf18aa3fba7e3ce7516aa2e744858a0b1ce22ed47878bf317a23f1c5948cd712fa405c4eb8ba1172223b44258d4107da2bf45d14fef9fde31826a0ce7516aa2e744858a0b1ce22ed47878bf317a2335c3778d40a02f39d45aa8b9d1216282c7388bb51e1e2fcc5e88fc714022ca44be815905ce2f2c68f9017186a3c6c7ee8eb91efa2e4c1b58c9b15ca2c7c3e1895d19e13c3e73a8b9d1e1e2ffc5ce8e7514762d5459489fd1af23c9c55c4f0f945a3c3a5ffcb9d1cea28ec5aa81a31796405c5ff8df51e1e2ca47f34df59cea28b45ce4a0b92fa282c6fa8ad71cc937d65ce8e7516aa37d48058a2d1e1d282e7388bb517e6282c7878e7516aa25f480f8ad71cc9282e5ce890b1cea2d545058bd11f8d37d64be8e75198b3f4c649497d973a242c7388bb512fa2fcc6628e7512ba2d5480f8df51e0639946638e71176a25f45f98df51e062e744858cc51dc60dac4ae8e7516aa407c5948a011e363ae45c982db0a763ca43aa82e7190e37a473289cf1cd62c2c7208d4712013ca66628e71176a25f45f98b9d121625745948a011d722e4c78d8df51e063b8c1b58a87193639d45aa901f12b63ca46a6894b1581331e0ac8d4d1a16293c6134df5998a39c45da897d173a39d45aa89df1e163b8c1b58c5518ba14cc6308aaf146e37d4814800b202d33167388bb512fa2fcc5ce890b1cea3f1c5aa8bd097df37f464e84711cc925f673a897d17de3f1a685ce651a163c146fe4bd996ae2f646628de892fb39d45ce897d145a331a4b5c471072a37a24a5c9cf161739946fe8bdf14893b8e73a8b9d183a3b8c5858ec51216409c65f4ee39cea39c45aa8ee314222ed45ce890b15d2252c4ef8bf312d625744ad8f0b17a2335c7e38d35146e27040b18f4519922abc79b8cd118c23b3c29984ab18ba3be471a4d359cea39c45aa8b9d12162ed45f98bd11f8e335c0b18d35202e3322771cb9d121625747388bb51dc62fcc73a8b55173a242c5088bd119ae3f1c3778d0f12ce0adc7b48dfc9dc7307473a8b9d12162c2c7629027197d3ed64e085511f6939d673a8e71176a3b8c7738bf29d4b1ba47524ee7973a31541b58df3054232fc5088ee71bfa15742ea8f7b18aa0dac65f8a111be63b9c6fe8c1d1fae3e6a7bdcf7b1f8e3eec1e38c491a993e6e2ea8b5d0aba2e741508fbb190e2962773cb9d12160c9c62a836b14223c1456b4dd18aba17540254ee39cea31541b58ee3197d40364e28b210b9e373a771cee3173a31541b58a1112160c9c594844b15ae3c146fe8b5d0baa403416d8dd09dc72e7478784091dc62fb4008871f15a63b9a6a6cb2916ba17546a64ee7973a31541b58d0f1e1e2844485845d1a421ffc2ea8c8b1f5e37f27bdcd0f1ef6242a813cb1d133d39d673a90271ce22ed45ce8ee71ce22ed48138f9b17e62d6480f89711e1d3b9e7328ee7198e3c3c6618bf31e061bbc60a8af11646267474a4e75a04e39c45da8b9d121639d45ac8f9b17e6407c5e88fc69f372e745ac82c9147227fc7cd8cc10c8e00444f78ec915a62d045fc4f03973a242c4b98f7b109634ec66b4e759cea409c7738f0f198e2e74485897318ba14cc7388bb51e06409c7738f0f19862e72781cbf30dde212c7a28c1515e23c0c5948c97148a2e4460d4f57889628e45978f5713da27ac73f86510632302c75d83c71bc629942f9895519693d5e2258a391a4a3d5c0d18ee90ec62952661ca3914022d645948cc313de27ac7724ee7973a242c7388bb514163f1c7bd8ee717e539d68138e751e1e28045ce890b1a1e0dac4ae8b591652256c5438c9b1f2619446288eb91e361d545c98ef1172217546324f9399c63bea632cac1139e319273ace71176a2e747738e71176a2fcc5ce890b14163f1c5ac8bd092e32e744858a0b1f8e2d645e84c97973a2d647ec8c030bde05946aa875518a239f45cc8f4915ad409e8138c9712e239d45ce902712e2)) (q (ReplayFast.packedGroup 6 0x389a73acc551ce93c6662a8fef1e3130664c18c18985730ac62a8f4e973b25d45ce4a9398aa2a4a758cacb1d613d6662a8f5895e331545788c2a9daf2b2c76b4ecf95963b3a760cacb1d81326e57e8c9a98f7260c63d4c5d98aa3172639cc731739337e57e8cde9d132b2c4c18e889807300c6154eb393063aca67fccff173936d656589831b693a063f28e80939b31545ce8c5d0a6631846394bef9bfa2fbc73289cd072a3dd2735ce6b1cc9391e723800a9c4f1f1c5978b57147a3ffc2ea865118a232b473887550016355471389f914ce2ebc5328b591bce05a45db4baf8ca23ffc0b487c71df631fc5d78fc5189d3c3e7878f4715d633b45cc8b63136e10742ea8fb716ae39ea7dbcd03057a3eda5b1cb5716c62d5c5e485d51cf52d8e15e84ad0baa350c5b28d0105423eea676cc4f153210746494dd198aa2e7462e85331ba139ee6f38e7b0c9e350c6768b6309d237a273dcbc91bce0a846438fba95d730d420e8aea9f3b2d9c7ce4aeb95323dcc79c4f4798aa2e7462e85331e8e2bf47878b99147a2bac5978a3716a639ec3288c5118163b141e38c351f16337c6cb8aa69e8f318467f4aa7821211f43314d978be6365a787cc55173a31742998f0f154e3d1c6308cfe954f31545ce8c5d0a66374462a8f0f18ba14cc5538afd1e1e242c6ec8c3518e23e2c4e08cdf20120d9c7e990191a62169c2a28a16954f30fc6554f4798aa31742998f4715fa28ec553893d03462f2c5628c351f162f6480c8cde958b2e745bc8ac50a9625d27a3cda119fa3d1a6e8cc6119fd376662a8b9d16f231742998b5512ea152c741854b1bb22bf40058c870c823c7466f847d021240645e48dd11c8d37666ec834f12663044320800b1792343c7234dd9989e324a80ccafd021237f454c8ad51fd2399480c8c9a9a1f1c1402e8d6a948b27046df4cd99e322fca54ccc4f1e713c3e51e8f0f15323362787cb9d18aa2bf44858c5d0a662bac7878c3518c23d244e08c3719fe3ddc7c58cdf18e240241b381091fa63fa46988c9b148a40647324f0f96a628dc7e1800b0c8231448028e85189e296c63f4cd9973a315462e853318c231ca7e9cf391fa63ff2762c00b1f852ab66cb865095d731545ce8c5d0a663184639498398aa260a565cacb18ab315457ec36b15fa27045758aad1d8a3c3c66c49bd962a05d454f4aeb95d626f46878dd91e562bf45ce8bdf18e6403c6384dd98baa37645ab8c1d137a343c7be864f095a321c65f8afd2066333c5338b631fda3fdc29d8900937b2e745758bdf056e26f46398f2b183a2d5c6ec8f7d0c9e392c643880d1026240416d8d52937b204c6ec89bd056e2e5c5cf8df3197e304c4ae8afd201e3ef45838b211b1631b405c8c871c963aaa636c9010be60b6c63649bd997e304c15b8dd910262bf44de8f331512001c755ceab19d926f66ec900f137a2afc57c8b051d6a3df45c08fe495d72bac57e4f0d87ea3c32575cdd9197e2e746f98bdf15d62c3c6398c610a66364c7c58c5d15221f9423e8b051c7628442ea900d1efa343c3278e4b190e203428782db1aa535f64ff8d7c95d72c5c7498aeb0f7a154468d8d0f13b631842998c5d173a10c44098b7f17be27046f98e3b1f9e403c0bf8c731b262b1c3828bf51952193c16d8c8712013f3e71d8fe91f9e322a4edcb9d17be31cc67f900f11ce2a7a575cb9d15d627045ef8cd916e2403c4dc89db1b261f745088f17148a01c46e74c5798ae00426e0c9c1201233646e08e92972b32b46d14f0d871e32325efcafd17be2ab47628cbf1e1a24bc7824bdf9c762f7c4098b9516b610c46448f7d1be6193c6438e7d14c2012a644cb9517be2d6c6444bdf95fa2f7c6d38f2b1a1e2fc473c8cbf206631dc8068a1098ef31dc5088a451392319c10884671d4d369e5ce8d0f19fe40345084bf197e2369c57e4e799cf225e26d3c5511b4d39e65ca8e791c1e2bf45ad8da69c1f39e457e89c11c1e38ec628864f0baa3df26d3c9c11c1f2ab47628cd89cf3154457e4bdf983a28dc5a98bdf18a2002c68f500d9f6a40325efcbdf17e22d4c51b8e78a01b29148068cbe9a133cec3208d1ea0672c848194de5999627e46f28de097e3215c6f94bdf972a32fc5568b1d15fa3b144cf890b1e0a2e045ef8a6714d237cc5a98a37183a28f45978bf10ca20c646288c0b17aa3aec4fc8f3b1bbe3424707800b078e369c5028a071d160534743848116f6297c3314bf19be62d4c51b8a5a97bf2bf465f8aad1e0a1bcc5ef8cce991310c46444f7d9be633b46a184e916c63df2697c4fd1a5d2f761088fb09c7732fc6098e3b1a1d304e609821b050a3df260ecc131ee6307271dcb9d15fa40342a889c118262dc471d8c1d14223dcc5228f2b06ce33fa71dcafd0aa227045b8900d15d62c5c71d8bdd12e63c5c5088a4506ce27247668bf097bb2bf42a889c116e22844522836713b627245ee821118ee366a5f5cbeb1855260e4c18c5d0a65260e4c18c61186d260e4c1894d12fe366a73bcc8f1ced2b2e7758aca98272ab457e89c11d8a304c4978cd89e1f24bc7828cbe98e327042a88cd896db2db46384f0d938233624dfc9bf2011296e73c8a5b1cfd368e4ee89df1b45323e6ca8c8f06d6315473a4c8f991e30745d789891e1a3c3c4af8d951ce630dc7958ac9155a2d1457e4c8f9e1e1c7c6ca8e7312be) (ReplayFast.packedGroup 6 0x3b546e54eb1938a346c7588ed71ca6373c58184e113722afc7468a9e96fb31742998c6116fa33fa581cdcf131a13845814b7d98ba389c5d38e9112b22c3c7498b21121625cc68d853316fa268c79688e718062a7c5a8895b173226e46e285d515da17bc690875505ce321c7248fbb13e62a92590cc5d0a66318467f8a9918ba14cc4ac8b3f1d222c3c6308c37132e3d745908e9112b231747138ba7121625cc5878b3f15463a4c4e38e09161e3a4c4d18f171e721f747eb8a971ff9271e5878a9f1b92271c45989be964332341088ffd1fae3ce24acce2715e129164d1897314892cfe4fb8e7718ba3a447138beb18122c3c59f8c4f12b22c8420e8c9296432afc5908e8892b32a6459fce7718ba14cc6308c371c4e2cfc5f58c091d222e9c4ac8b5d15a6262a4acce7718ba3a447138b3f17d63024587895918ba14cc6308c371d22389c59f8beb18122e9c5ae8fd916ba2c3c22589d517322a8c63a8dc893ab268c4b98b0f13aa2a7c4ad8dc701ee239c52289c692b33a2455f81db187e2d742258b99154631d46e44ad395a631742998c61186e25644dc89bb1732112c7f287cd191a3e7464d8bdd15c61afc6b84fe5961e3a4a7cec5d51f3a09a47f24959961e2afc74489591292346a4c5ce77187e3f640ed8e889fb330fc4c58fd89b8f26d46e38eb319f238da59fcc5d0a66318467f8e9112162cfc4fd90091d22242c59f89731e1a31747138ba71a3625245cc85d516ba277c4ee8bed1b42368c6f08c871c9605647dd8d4313e22d1c6ab49fb989e2c8420e8c9296433fa44cf8c9b164227ec64e4b3f953240247488f0d0baa2cfc56b8cf31851271e4d189731c12372454f89c711ce36fa59fcb0f18ba14cc5518dc91e723e1c68b8b3f1f16326c5d68c0319be2d9c285810116a235f462b8c0492932c3c54f88e71291262e4c582b11eed37264da8dc8a0133c348048f0d1d222c3c7498b7d18ba14cc7ae89971216389c5d3897316ca3c347488b0f1d262df462e85331e5a343c6014b659d822d944e28d1b1dae343c60184e11b9e36d25b2cb6515ae30a2804cdd1189e31742998e9118c230dc8048c929b9f26446e48b211b9d31d663a8f8719353b0658789a31e2e3b0476780bb1b8e10746e04d0f8bde2d442ea8b651a4205641738e491a1e379a804cb0f1d26242c4b989a313823c5c7c587dd19be402454b82b11dde2e947bb4f0d9c4e2bc2748ce271d2227347868c5d17d6302474b8b5b14722f543e38ffe9d2f313c65689f69e1b39dc62e8e271d222fac6048c3f18ba14cc6308c3713ee3c3474b8b051eda359c64681b11f0132b662e853314723cb46018b4d17aa296c63f4bd598a22f546568755002227d2748ce911832389c7768af118ba14cc6308c4f13be277467f8f2d180605942f78d790ca20c646f08e17192535ae53b8a7d1ad535e65ac8e5f1cf93bb662e853316b62bc46308eed147233fc7968c0302ca35e473f4eed95e2242c4b98c5d0a66318467f8f2d180605942f78eed18ba14cc7968c0302ca2d6c3e38e7d0632385c77a4eed9dda19446498fd715ae39947b78f1917e637545e48c289ddb2d6c73e88571a05385e7c58cdf0d36042470b4c1998ba14cc6308c729d233a444e68c191dda1f1c5ad8a3912f231445ea8cad0eaa00444fa4eed989e397c4e68a3916b225e46288bd5195a1d5400889f593ea3bb46ce4c1998ba14cc60c8c61189e389c74889cd13ee30dc73b8d2f169a30aa60cce91139a30644fb4c3f9cee31742998bf3187e303c5f34c199c4e1f1c5ad8e7718ba2fac604853318c230dc60c8c2b1ace058c4258b5b1a062b5c2408e6508622fd43278c511cf925be73b8c5d0a6625cc4b78f97176934be73b8c5d17d6302461b8c191ace058c6494d6792de359c6468bd1071e34bc7444fd997a23232615cc5d17d630242998c19180630ac7ec8c8c9af328e44ff89df13ba19445ea8de1002210246bc4e9198ba14cc7488c4f18c231cc54c8c7f12160c9c4db8b5902d2344c6498b910e3e1ffc685900719353bd662e853318c230dc6d08f771dea314476c8def18053a467488b5b1e621f1c5ad8b650baa344c7ca4f319b42368c6288f3119c629527cacde702b212b47ca4d139a260a846574e259f16337a7cac45d1f293a4662e853318c231ca7cacb5d0baa1f1c7ca4b6594ca2d945ae85d50c423a42713ce271c4a3c3c61a8aeb15aa2fba787ce25189e389c78789f716f22e7420e8c92973b389454c4b7996f231742998b9d169639c4539c9ff14e538967138e25186a2bac2fc8f7318e12b4e4608ad29c4b3c3c7128f0f1c4e17544fb8fb5173231742998b57187e32aa712ca3b1c492d5e5ab89811e76001c0ac86411a863a0c5118c829f6b2d5c7384e918b1e3a42738cb7918ba14cc5ce8e71187e32aa738cf3b0a96190474149f798ba14cc6308cfe95a71fdc7444e2596ae38942ea800b12662b4c4fb4e2798ba14cc7138c6119fe39c461a8bef1f6a278c8198a989ce327347388b99146e3ffc628800b1f8539c67138f0f139a2d4c51b8d09189e2cbc51e8a991fd231fc64d816914b61ffc3288c51195a39c45db89f90eaa3552692c9ff165e112c52d86510632302c5ea8d971c160f1c00886631d023492713cf0f139a389c2d3854518aa26046d74e2796ae28dc6848e2698e331c47354c55946e))) (q (q (ReplayFast.packedGroup 5 0x27fc4e18fd114c62c4c4fb49ff9fa2270c5318c5d0a6627fc5a68c6119fd270e53189c31fa2267c5318e2718ba14cc4858d03163a267a681cad71a06318461b90271ede2e647328b590e3e344a4e1c9c3187d3f4662e853318c231ca4cfca63133e27da7b7ce271ede3f4466c4b139c4e2c4c62e8533132e318461b8c8d1f0632b25a6ca3918ba14cc7968c03169a059455d8e7f08122e524cfce271626265c4da49c39c4e317429989c318c230da4dace27136a3ce47c18db494c7298c4fb4b1d9c4e2c743f3899f1e92242c61f4a6394c627345788e27147a28dc5a98ec513fe27147ab8d0314b6293c79d86509d8b3b145a98e271cee3174299896f138a33144db8c3f109634ec6308c37191a2f446c884fd1d1136465c78d90936f28dc51e8b2f1216409c7d78b991936401413486511d7626dc5c68fa6936f26dc6f349c5938a1f9c5938f049d8b389c5a98a37147a3b146848d1714a6293c77d8d030fce2b5268bcb53146e345c7628c3f1c4e27143f38f0502c640847f48f1d15aa2e0451789b31936337c7358fc318fe397c3ff847d098e38e44994d179a2e31440058fc29a2f296c6814ec5946e389c4858ec5204e31445cc9004998b331456b8e64936726cc68b4a6393ee31745318af118ba14cc6308c7320522d4c51b8b2f147a389c5cf8d01146e008c2c790050ca2302c4b58b33078e28545538e249a0330a456b8f8b19be11f46808fa719c617cc5565029946e40a2531cbeb139a30245318c2914e628f45a98a37184e05a452d86511e763492539ca63185229cc61f89c115ad298e5398a3d16a628dc5978a63127a05645d389f5134a27fc5984ba7804631742998c61186e29cc51b8c3f12de29944e08cc5174e39944258d3b1ffe3234328868d1f622db2531ca3d1c4e3cec4b58a631bd2273c7fe8fc51b912db65b68c9a9383389c4e0816316e20d9c7e98fc51b9129ce5398c2916a628dc7e1800b18a2296c6134a4f82d23492539ca730b1e29940118a4f146e2d4c6848a3d165e3ffc328831918a2302c75d8b3313f2382c7088bcd0eaa002c1e38de31bd2377c6918e8b04fe05345018a851506198c47e8cf71705298e5318b691bc92e9e5278c26a0532d4c8148ec49c4f31742998e27174e3a444ac8f5d18c230dc59089a312162df46278973131e3a445908c5d1c4e2e9c59f89590a663d745878e9318c230dc4d1890b16fa313c63f82a112e6346c6038f2d1546239c6018bad153e2d3c2f7805d14f229dc6b58b991c3e36aa4c7cec11925268e5878e93132e268c646898f131a26447588b0f1d26268c7968aa31a36239c54f89b91b8a3b544c18b3c9dab) (ReplayFast.packedGroup 4 0x3d645848c3318053d664cb8af09bb72bc46ed8e6a962f2c5c578ce2715e23cbc6658f59127a2ca45008ea31b7a28ec8094dbd9b7a39d46ca4dbd941e28345788a9b1b7a363c74482b11b793a260ed8e8895e336f45788e27150e326c5aa901f12163ff47138a010baa35347f9875505ce14ec16d8c871a8e24027fecffd1dfe3fa46fe841d1d853ff67fe8faf153136f67138a0d141e36f46ce8b5f15e1367662e853318c231ca6decccb1b7a367432889cd1eb22d4c51b89a514b62cc27acce271eb22b325afce2716be2d4c51b8b2f1402299467186511d76365c6f188311f4d29965328b53146e242c6138e4718520c9c63f8f05136e331468f4c7f946e31fc6f387c70ca2401263fcc4f18fd2cc67138b5f140228dc5988da894cb389c5af8a01165e28dc5328023200a194475d8de2931326247134a0d941a389a5afcb5f1c4d283e5078e2793ee389c4ff8c3f162a39dc5f58e89157e0a8c4cb89b5187d2fae4fb89ff187e389c58a8eff132e26d261fcc5d187e2fac60489f71c4e27fc73b8dd1137a3a2477f8ff915aa3ff47e98a289ba327fc713809705463fe261fcc3f13fe389c4858dd11dfe3fe462e853313fe389c6308c3712163bfc04b82b11f162b547bb8cdf174a3ff261fcc3f13fe39dc0ed82b11d113fe656b8ff893ff)) (q (ReplayFast.packedGroup 3 0x283c51c90131d45283e5078af118c227dc80087cd153628341fa8e9498c331742998c611c4e330c5744c6198c231ca574caf113122ba462e853318c233fc61b8b591e5a300c0b28ea51dbe2bc462e85331e5a300c0b28b590f9a3d647d6875502b2313c6288e851cf93b7e76f8bf31e2e1d546288e7d17323d2479a8e8502b13cd65788f3514d2285278bce27165230ca574c98915e2242c4b98ae918ba14cc6308cff186e324c78b8f2d18063a947358ddb152e3b7c3ee8bf308ce3a52752ce27165229bc7525001931231748008c8c941b28345498c7b0a663d446ca4ea59c4e2ca47524f599c4e2bc45948c5d0a66) (q (ReplayFast.packedGroup 2 0x2bc44c48b1718c2242c4cb8db51dae2c3c7138af118ba14cc6498f2d1546300c4d98f8719362cb47ee815918653b5e76b8973148a346c7fc4c9398c22bc44858c931d822bc458b8b0f18c2242c7498c93148a239c79c841d153d3b064b98ec0961f31845878af098c3389c6308ccb127a27347978a011652) (ReplayFast.packedGroup 0 0x15e226248004af195e22c3c4cb4989961e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002200040040050200010100040440040021040401000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002200040040050200010100040440040021040401000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22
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
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b36 : plus l z d 36 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b45 : plus l z d 45 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 45 = true ↔ _s 44 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 44 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j20.mp) (eq.mp a))
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j22.mp) (eq.mp a))
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j21.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  exact peel_all [9,34,48,58,66,72,77,90,102,106,114,128,136,153,160,162,174,186,201,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b24,b29,b33,b36,b38,b45,b51,b53,b57,b64,b68,b76,b80,b81,b87,b93,b100,b102,b117,b120,b121]) rfl
