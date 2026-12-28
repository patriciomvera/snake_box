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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4596271)) (.fork (leaf 140204578660475) (leaf 43433863553039))) (.fork (.fork (leaf 51809779796) (leaf 1158778375661147563935220793428)) (.fork (leaf 35736342732817) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 55794309) (leaf 70927023808625)) (.fork (leaf 112711552868493) (leaf 50064736314))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4555189)) (.fork (leaf 35737953542169) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4227357)) (.fork (leaf 4456905) (leaf 123709085573325))) (.fork (.fork (leaf 450892194535) (leaf 4260175)) (.fork (leaf 1247920940039705215139034103928) (leaf 112707257475149)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4227441)) (.fork (leaf 473846227747) (leaf 140202833862863))) (.fork (.fork (leaf 4210971) (leaf 4407707)) (.fork (leaf 469282267927) (leaf 33538661785629))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 671)) (.fork (leaf 443643552467) (leaf 58384687))) (.fork (.fork (leaf 476933612333) (leaf 54483429)) (.fork (leaf 53778831) (leaf 4522395)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 57731139264581)) (.fork (leaf 4243835) (leaf 35738356146207))) (.fork (.fork (leaf 7194383321030331514884) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912724066449) (leaf 51129505521691))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4268551)) (.fork (leaf 121509793800269) (leaf 39058595863))) (.fork (.fork (leaf 134702591025205) (leaf 64328208916533)) (.fork (leaf 70926620958785) (leaf 643)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 66524279119913)) (.fork (leaf 86322065793051) (leaf 4440571))) (.fork (.fork (leaf 575) (leaf 4407687)) (.fork (leaf 4456927) (leaf 4473257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(endC h 22 true (by decide))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 112713566560333)) (.fork (leaf 112713566101581) (leaf 4424137))) (.fork (.fork (leaf 57285435) (leaf 141303956119745)) (.fork (leaf 4407759) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 4538825) (leaf 136905641074869)) (.fork (leaf 48856629288) (leaf 35736342749209))) (.fork (.fork (leaf 123709622493337) (leaf 1010224359954776731096469012504)) (.fork (leaf 136904835801289) (leaf 118207768879239))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4522465)) (.fork (leaf 58384693) (leaf 16084238292916330507))) (.fork (.fork (leaf 4292987) (leaf 4243813)) (.fork (leaf 139103322218701) (leaf 443777786579)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 460288582399)) (.fork (leaf 123710025162959) (leaf 46574649350))) (.fork (.fork (leaf 4334095) (leaf 4473299)) (.fork (leaf 58383297) (leaf 49259331630))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 25839664226311)) (.fork (leaf 641) (leaf 53385567))) (.fork (.fork (leaf 25841275035655) (leaf 4227433)) (.fork (leaf 4587977) (leaf 72018481422339)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 742796666782183246296282071052)) (.fork (leaf 57039645) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 42334217707533) (leaf 66528440148023)) (.fork (leaf 87421443301511) (leaf 4407695))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 141304224751809)) (.fork (leaf 11545476112387) (leaf 4473337))) (.fork (.fork (leaf 70926889525313) (leaf 4342033)) (.fork (leaf 4555181) (leaf 120406926254107)))) (.fork (.fork (.fork (leaf 4563499) (leaf 56711925)) (.fork (leaf 72019286728707) (leaf 105014032031887))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 54155709)) (leaf 1109271653573455062324326301760)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 103915996749877)) (.fork (leaf 1079557465668652625655670014100) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 53401953)) (.fork (leaf 1010224360840251973481320841240) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 4555191)) (.fork (leaf 583) (leaf 40266702889))) (.fork (.fork (leaf 140202833862871) (leaf 53328528777233)) (.fork (leaf 53332555767885) (leaf 34637770743847))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 463241732871)) (.fork (leaf 4325697) (leaf 140204578824415))) (.fork (.fork (leaf 58384741) (leaf 39192829977)) (.fork (leaf 124808194449539) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 698225385127853240133640929290)) (.fork (leaf 100615985488007) (leaf 107212249784323))) (.fork (.fork (leaf 70927023349823) (leaf 1247918824308831417896466317432)) (.fork (leaf 1188499817268446144018875940960) (leaf 585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4440493)) (.fork (leaf 4489725) (leaf 135805324288227))) (.fork (.fork (leaf 43756789853) (leaf 140204578693311)) (.fork (leaf 4407731) (leaf 4325715)))) (.fork (.fork (.fork (leaf 4391291) (leaf 4309291)) (.fork (leaf 4506001) (leaf 62127843434573))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 43354087511)) (.fork (leaf 4522491) (leaf 4260113))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 435857973953)) (.fork (leaf 76425118900227) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 112706183635021) (leaf 1129071441200555326253214793800)) (.fork (leaf 443509318355) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 56679153) (leaf 136903761928345)) (.fork (leaf 80814775779332) (leaf 42334217674757))) (.fork (.fork (leaf 99515801968661) (leaf 467671458581)) (leaf 103915996995637)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 70926889394241)) (.fork (leaf 4407767) (leaf 127008962797667))) (.fork (.fork (leaf 54352341) (leaf 56498907)) (.fork (leaf 127008023044231) (leaf 577)))) (.fork (.fork (.fork (leaf 54860307) (leaf 4538755)) (.fork (leaf 4424105) (leaf 70926621089889))) (.fork (.fork (leaf 130307497500845) (leaf 54319569)) (.fork (leaf 46843117578) (leaf 57432909))))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 72018749874179)) (.fork (leaf 52212482138) (leaf 43891023967))) (.fork (.fork (leaf 49796268086) (leaf 139105066262651)) (.fork (leaf 121509793849421) (leaf 4268551)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4522493)) (.fork (leaf 123709622493385) (leaf 123709085556937))) (.fork (.fork (leaf 4587981) (leaf 116008879808643)) (.fork (leaf 85214231765019) (leaf 95115071037483))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4260129)) (.fork (leaf 53332555767837) (leaf 140200686117023))) (.fork (.fork (leaf 4538779) (leaf 44025258081)) (.fork (leaf 4391267) (leaf 121510330736797)))) (.fork (.fork (.fork (leaf 52828443) (leaf 5021748)) (.fork (leaf 85214231748619) (leaf 53286355050))) (.fork (.fork (leaf 105014032031895) (leaf 51132995575837)) (.fork (leaf 436126442177) (leaf 70926889590881))))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 54335955)) (.fork (leaf 85214097530891) (leaf 4407723))) (.fork (.fork (leaf 44964896879) (leaf 4243757)) (.fork (leaf 127008023060679) (leaf 47380054034)))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4358465)) (.fork (leaf 615) (leaf 461630923525))) (.fork (.fork (leaf 58384725) (leaf 4571565)) (leaf 4456953)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4571537)) (.fork (leaf 50601672770) (leaf 42951385169))) (.fork (.fork (leaf 42334217805837) (leaf 128108608643239)) (.fork (leaf 141304358772929) (leaf 140204578889967)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 136904835915977)) (.fork (leaf 473577759523) (leaf 85222151577731))) (.fork (.fork (leaf 55614063) (leaf 767577834835439091427274178582)) (.fork (leaf 4530727) (leaf 58384705))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 139104127393965)) (.fork (leaf 464449839883) (leaf 478275953455))) (.fork (.fork (leaf 4342099) (leaf 57826173)) (.fork (leaf 4489643) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 54139323) (leaf 8246941245443)) (.fork (leaf 4424149) (leaf 97318390276241))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4243755)) (.fork (leaf 4473241) (leaf 473711993635))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 473980461859)) (.fork (leaf 58022805) (leaf 4555259))) (.fork (.fork (leaf 128108608430249) (leaf 478410187567)) (.fork (leaf 4506061) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 4440491) (leaf 990414902064898750246649135120)) (.fork (leaf 55530505150469) (leaf 727958917284696616160911966214))) (.fork (.fork (leaf 54663675) (leaf 55810695)) (.fork (leaf 58384685) (leaf 87421711769627))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 24740957888517)) (.fork (leaf 4407711) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 138003407790235) (leaf 4276531)) (.fork (leaf 4260193) (leaf 4440525)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 471966950177)) (.fork (leaf 4309265) (leaf 4555237))) (.fork (.fork (leaf 4440475) (leaf 53328528793617)) (leaf 53942691)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 17 7 (by decide))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4424093)) (.fork (leaf 57105189) (leaf 4456895))) (.fork (.fork (leaf 4456857) (leaf 80823165411331)) (.fork (leaf 58186665) (leaf 827006209981051255601953849414)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 68725718491165)) (.fork (leaf 935920755438411884356153589818) (leaf 57072417))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 5014111)) (.fork (leaf 45631544647683) (leaf 112713163448397))))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4301323)) (.fork (leaf 1158785629363652716749034520660) (leaf 4260111))) (.fork (.fork (leaf 4571585) (leaf 4424081)) (.fork (leaf 52822711) (leaf 140204310323383)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4210983)) (.fork (leaf 121509793341517) (leaf 447939044063))) (.fork (.fork (leaf 647) (leaf 50467438656)) (.fork (leaf 140204578889919) (leaf 4407779))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 123710025162911)) (.fork (leaf 57613155) (leaf 128107668971721))) (.fork (.fork (leaf 57793401) (leaf 55990941)) (.fork (leaf 464718308107) (leaf 4440501)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 117110136316053)) (.fork (leaf 1163737994057491022556762914902) (leaf 127007486189767))) (.fork (.fork (leaf 53205321) (leaf 472235418401)) (.fork (leaf 629) (leaf 123709085573321))))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 56351433)) (.fork (leaf 747768376060085868192602570766) (leaf 58384753))) (.fork (.fork (leaf 136901614280873) (leaf 4456929)) (.fork (leaf 61026049810447) (leaf 29139004465157)))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276579)) (.fork (leaf 55401045) (leaf 16084304263614980227))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 136905775440055)) (leaf 55056939)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 7 (by decide)),(monoC true 18 7 (by decide))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 123709890928845)) (.fork (leaf 53008689) (leaf 123709622395033))) (.fork (.fork (leaf 114912723574861) (leaf 66528306044981)) (.fork (leaf 5014110) (leaf 649)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 85221614641283)) (.fork (leaf 56908557) (leaf 109411541508227))) (.fork (.fork (leaf 22541129293831) (leaf 87421577519247)) (.fork (leaf 955748349207967563039883952259) (leaf 70927023824991))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 46440415236)) (.fork (leaf 123709085556881) (leaf 85214097530899))) (.fork (.fork (leaf 4571561) (leaf 466194883345)) (.fork (leaf 134702322458677) (leaf 46173003905)))) (.fork (.fork (.fork (leaf 4506029) (leaf 1208304440598833875863278518376)) (.fork (leaf 635) (leaf 4211019))) (.fork (.fork (leaf 4489679) (leaf 4506027)) (.fork (leaf 114912858317001) (leaf 56924943))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4473301)) (.fork (leaf 66527500738601) (leaf 100617327796375))) (.fork (.fork (leaf 94018647187587) (leaf 70926889590897)) (.fork (leaf 99509627953173) (leaf 1049843277800703140339202981928)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 172)) (.fork (leaf 138003407855771) (leaf 76424849481731))) (.fork (.fork (leaf 4473317) (leaf 29140078338053)) (.fork (leaf 51944013910) (leaf 1105924))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 122606218076311)) (.fork (leaf 1188499817268455153417153937504) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 817101480593356630685620125706)) (.fork (leaf 70926621139049) (leaf 4465183)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 18144022454295)) (.fork (leaf 54532587) (leaf 53221707))) (.fork (.fork (leaf 48051224604) (leaf 62129722662957)) (leaf 4571547)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(monoC true 3 3 (by decide))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 56138415)) (.fork (leaf 45636067449) (leaf 4309289))) (.fork (.fork (leaf 62127843418129) (leaf 133)) (.fork (leaf 668530540958600925356459376646) (leaf 34636696870927)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 56859399)) (.fork (leaf 4555177) (leaf 56154801))) (.fork (.fork (leaf 56548065) (leaf 125906229502117)) (.fork (leaf 4588001) (leaf 99517815234611))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4407803)) (.fork (leaf 631) (leaf 441898509007))) (.fork (.fork (leaf 4538769) (leaf 4456873)) (.fork (leaf 4522397) (leaf 4260167)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 55777923)) (.fork (leaf 1129071441495703231432567619656) (leaf 72019286745091))) (.fork (.fork (leaf 57662313) (leaf 134702322327605)) (.fork (leaf 101717107974313) (leaf 841863304062557166928214392852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 106114751766697)) (.fork (leaf 4432411) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 48453926946) (leaf 112711552966797)) (.fork (leaf 4210987) (leaf 53025075)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4473223)) (.fork (leaf 665) (leaf 55630449))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 99513654517813)) (.fork (leaf 822024830477183337389646970892) (leaf 106115288703129))))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 476799378221)) (.fork (leaf 16079734143533146123) (leaf 119311441764563))) (.fork (.fork (leaf 4440533) (leaf 55417431)) (.fork (leaf 43432789811215) (leaf 125909316690019)))) (.fork (.fork (.fork (leaf 4374829) (leaf 58384695)) (.fork (leaf 139103053652125) (leaf 2163392811492445440261135065858036871672676356))) (.fork (.fork (leaf 4555179) (leaf 53689057392)) (leaf 1054795642494563965795006758954)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555235)) (.fork (leaf 117111747322053) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 55450203) (leaf 70927023825007)) (.fork (leaf 114912724033613) (leaf 58219437)))) (.fork (.fork (.fork (leaf 4407735) (leaf 15976151900248694787)) (.fork (leaf 53959077) (leaf 4588003))) (.fork (.fork (leaf 135805190037703) (leaf 41743278143)) (.fork (leaf 140202833862815) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1129071441495734758279361364040)) (.fork (leaf 120406926319643) (leaf 127004935774343))) (.fork (.fork (leaf 4374827) (leaf 4440565)) (.fork (leaf 98) (leaf 57219891)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 467805692693)) (.fork (leaf 1059748007188411278803332268172) (leaf 22541666164743))) (.fork (.fork (leaf 4473321) (leaf 54893079)) (.fork (leaf 141304224555201) (leaf 53975463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 140204444672231)) (.fork (leaf 1143928535577249675705230868558) (leaf 72019286777859))) (.fork (.fork (leaf 70927023808577) (leaf 114912858316945)) (.fork (leaf 29140078370853) (leaf 56875785)))) (.fork (.fork (.fork (leaf 154) (leaf 48185458718)) (.fork (leaf 4555201) (leaf 443375084243))) (.fork (.fork (leaf 4489697) (leaf 54628696190)) (.fork (leaf 4407719) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 55433817)) (.fork (leaf 68727597867061) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 40132468775) (leaf 470624609051)) (.fork (leaf 56171187) (leaf 53762445)))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 53746059)) (.fork (leaf 56531679) (leaf 114912724066501))) (.fork (.fork (leaf 4530727) (leaf 432904823479)) (leaf 111610833232003)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(monoC true 6 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4456943)) (.fork (leaf 4571549) (leaf 56695539))) (.fork (.fork (leaf 16079800114231795843) (leaf 757673105447744466510940487698)) (.fork (leaf 99517413531813) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 56728311) (leaf 472369652513)) (.fork (leaf 55073325) (leaf 4440477))) (.fork (.fork (leaf 107211712913411) (leaf 56335047)) (.fork (leaf 120407194820635) (leaf 437468783299))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 54680061)) (.fork (leaf 4588027) (leaf 55974555))) (.fork (.fork (leaf 47832447049751) (leaf 1193447346517305449837751713954)) (.fork (leaf 965653078595662189055595044870) (leaf 123710025113807)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 681)) (.fork (leaf 437603017411) (leaf 4538849))) (.fork (.fork (leaf 4473239) (leaf 124808731320451)) (.fork (leaf 66526426882133) (leaf 55531042086981))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1084509830362490931463398277174)) (.fork (leaf 123709890896077) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 139104664330421) (leaf 136904835899593)) (.fork (leaf 1015176725534081272640691126410) (leaf 117110136348821)))) (.fork (.fork (.fork (leaf 601) (leaf 125907840344261)) (.fork (leaf 4432411) (leaf 4522453))) (.fork (.fork (leaf 623) (leaf 139104933028021)) (.fork (leaf 454248047345) (leaf 54499815))))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4243739)) (.fork (leaf 140204578824383) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 18143082831881) (leaf 1104319288916514748262167855166)) (.fork (leaf 4440573) (leaf 464584073995)))) (.fork (.fork (.fork (leaf 54696447) (leaf 4555199)) (.fork (leaf 4227373) (leaf 469148033815))) (.fork (.fork (leaf 4292907) (leaf 1143923699357457876775989264462)) (leaf 990414901474535384244131266576)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 599)) (.fork (leaf 4456839) (leaf 13745036271621))) (.fork (.fork (leaf 435992208065) (leaf 130305886822477)) (.fork (leaf 139100905971885) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 43488321625)) (.fork (leaf 101716972740661) (leaf 4374837))) (.fork (.fork (leaf 53565813) (leaf 4334095)) (.fork (leaf 136904298930377) (leaf 1158785629363652716749034913876))))) (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 125909315919971)) (.fork (leaf 448207512287) (leaf 70927023743041))) (.fork (.fork (leaf 122) (leaf 134702322065461)) (.fork (leaf 55253571) (leaf 4366867)))) (.fork (.fork (.fork (leaf 475054334761) (leaf 62129722466349)) (.fork (leaf 455456154355) (leaf 4243741))) (.fork (.fork (leaf 444985893593) (leaf 226)) (.fork (leaf 445254361817) (leaf 138003542139035))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 34637770743823)) (.fork (leaf 127007083520135) (leaf 100615985504407))) (.fork (.fork (leaf 4407775) (leaf 135804653068439)) (.fork (leaf 68725718556749) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4276563)) (.fork (leaf 101716973494325) (leaf 57990033))) (.fork (.fork (leaf 51407077454) (leaf 440556167885)) (.fork (leaf 1158785629363639204299945443412) (leaf 140200551833759))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 121510062301261)) (.fork (leaf 4538777) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4407791) (leaf 62129856700463)) (.fork (leaf 1143928535060736335292688089166) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4440451)) (.fork (leaf 4424161) (leaf 625))) (.fork (.fork (leaf 64328477483107) (leaf 70926084087873)) (leaf 4596271)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 119309428007063)) (.fork (leaf 56187573) (leaf 54712833))) (.fork (.fork (leaf 4587983) (leaf 4227345)) (.fork (leaf 54494462076) (leaf 4563499)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 4489627)) (.fork (leaf 130) (leaf 136904835670185))) (.fork (.fork (leaf 120407060602907) (leaf 4456911)) (.fork (leaf 4260161) (leaf 4276569))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 97318390243373)) (.fork (leaf 118208171548823) (leaf 95118293082253))) (.fork (.fork (leaf 4506083) (leaf 4522489)) (.fork (leaf 911196408632676376074215096368) (leaf 4555261)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4235779)) (.fork (leaf 80823433846787) (leaf 58384671))) (.fork (.fork (leaf 136905641205941) (leaf 452637237995)) (.fork (leaf 55958169) (leaf 140204577906811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 470758843163)) (.fork (leaf 136904298930329) (leaf 2698708711537573147103288501221146424141955106))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 35738221977645)) (.fork (leaf 54876693) (leaf 4505991)))) (.fork (.fork (.fork (leaf 4489629) (leaf 139103053717709)) (.fork (leaf 101716973658265) (leaf 127008828350631))) (.fork (.fork (leaf 469013799703) (leaf 38521659407)) (.fork (leaf 53330676293649) (leaf 136904835899561))))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4506063)) (.fork (leaf 70926621089897) (leaf 139105067032699))) (.fork (.fork (leaf 35738356211743) (leaf 4440549)) (.fork (leaf 62129454227497) (leaf 4374849)))) (.fork (.fork (.fork (leaf 4489723) (leaf 4506023)) (.fork (leaf 767577834835439090877182820374) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 44) (leaf 4465183)) (leaf 250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 452368769771)) (.fork (leaf 99516339658901) (leaf 66524816023605))) (.fork (.fork (leaf 42145980485) (leaf 100615582834823)) (.fork (leaf 68726792233005) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 55827081)) (.fork (leaf 99517816021045) (leaf 55237185))) (.fork (.fork (leaf 31339772813353) (leaf 53188935)) (.fork (leaf 106114751766673) (leaf 141304224768237))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 87421577486363)) (.fork (leaf 4522431) (leaf 7147429601283))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 134702322573365)) (.fork (leaf 70926889607285) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 141304358969537)) (.fork (leaf 52883652708) (leaf 119311307448473))) (.fork (.fork (leaf 461496689413) (leaf 4211027)) (.fork (leaf 461765157637) (leaf 103916265447477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 74225826193411)) (.fork (leaf 4235779) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 106115288719541) (leaf 37933755179011)) (.fork (leaf 57645927) (leaf 55040553)))) (.fork (.fork (.fork (leaf 4407763) (leaf 55024167)) (.fork (leaf 4473315) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4473271)) (.fork (leaf 130304007577645) (leaf 56515293))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 41877512257)) (.fork (leaf 4227417) (leaf 466060649233))) (.fork (.fork (leaf 109411004637315) (leaf 136904298930389)) (.fork (leaf 87420906365063) (leaf 57629541)))) (.fork (.fork (.fork (leaf 4292893) (leaf 99513654485043)) (.fork (leaf 1104319288879598739917588643902) (leaf 454113813233))) (.fork (.fork (leaf 464852542219) (leaf 4538781)) (leaf 134705544077493)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4210991)) (.fork (leaf 141304358969569) (leaf 4211043))) (.fork (.fork (leaf 56367819) (leaf 4571545)) (.fork (leaf 4301323) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 4399639) (leaf 38655893521)) (.fork (leaf 4497955) (leaf 66526963769429))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 113810124955783)) (.fork (leaf 4407743) (leaf 66528305913909))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 58384669)) (.fork (leaf 70927023825015) (leaf 101717107974297))) (.fork (.fork (leaf 4391269) (leaf 451160662759)) (.fork (leaf 35736342749201) (leaf 58039191)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 475322802985)) (.fork (leaf 68727329169461) (leaf 4227369))) (.fork (.fork (leaf 55528894341157) (leaf 128108474425541)) (.fork (leaf 70927023743073) (leaf 4456849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 53582199)) (.fork (leaf 22541129293829) (leaf 4522393))) (.fork (.fork (leaf 4571523) (leaf 106115288703145)) (.fork (leaf 46732801122309) (leaf 5021876)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 452771472107)) (.fork (leaf 70926889525345) (leaf 66528037642341))) (.fork (.fork (leaf 53330676293661) (leaf 4440499)) (.fork (leaf 4210999) (leaf 7129))))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 106115691372703)) (.fork (leaf 70927023611969) (leaf 26))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 58384657)) (.fork (leaf 4587989) (leaf 4309347)))) (.fork (.fork (.fork (leaf 58384681) (leaf 47245819920)) (.fork (leaf 24740152582149) (leaf 4424089))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 475188568873)) (leaf 4391251)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 91819355463811)) (.fork (leaf 53330676293663) (leaf 4407683))) (.fork (.fork (leaf 122606218076303) (leaf 470356140827)) (.fork (leaf 54303183) (leaf 141304358772959)))) (.fork (.fork (.fork (leaf 4473219) (leaf 440690401997)) (.fork (leaf 4424129) (leaf 52642485))) (.fork (.fork (leaf 4325683) (leaf 57252663)) (.fork (leaf 4325661) (leaf 135805726941411))))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 792339655980340863884071403552)) (.fork (leaf 136905641238745) (leaf 891386950410734484999266664520))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4456897)) (.fork (leaf 53332690001951) (leaf 113810124972175)))) (.fork (.fork (.fork (leaf 4538837) (leaf 1010224360840251973481186525208)) (.fork (leaf 35737953558581) (leaf 87421577420827))) (.fork (.fork (leaf 58203051) (leaf 4243797)) (.fork (leaf 127005875314855) (leaf 4489665))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 455590388467)) (.fork (leaf 53823291506) (leaf 42280214599))) (.fork (.fork (leaf 53926305) (leaf 4407751)) (.fork (leaf 4497955) (leaf 58384737)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4571563)) (.fork (leaf 91818818592899) (leaf 4489645))) (.fork (.fork (leaf 453979579121) (leaf 4538829)) (.fork (leaf 131407277777123) (leaf 1188490447982663666200514658400))))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 57269049)) (.fork (leaf 58399683) (leaf 451026428647))) (.fork (.fork (leaf 57056031) (leaf 463107498759)) (.fork (leaf 58006419) (leaf 4506057)))) (.fork (.fork (.fork (leaf 4227393) (leaf 4473289)) (.fork (leaf 1044890913106887354177939357734) (leaf 130306155323469))) (.fork (.fork (leaf 127008828317795) (leaf 460154348287)) (leaf 56892171)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 136901614280857)) (.fork (leaf 113809185431687) (leaf 137997233135739))) (.fork (.fork (leaf 100616656707719) (leaf 1188499817268455153417690808416)) (.fork (leaf 645) (leaf 112706183602251)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1109271653573446052925511303232)) (.fork (leaf 140204713140347) (leaf 44531361898505))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 476665144109)) (.fork (leaf 448073278175) (leaf 119311441666201))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4309293)) (.fork (leaf 437334549187) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 55220799) (leaf 70925010083873)) (.fork (leaf 57088803) (leaf 119311441272983)))) (.fork (.fork (.fork (leaf 53598585) (leaf 43085619283)) (.fork (leaf 69826572574767) (leaf 103915728511021))) (.fork (.fork (leaf 68725718556701) (leaf 123709890863261)) (.fork (leaf 653) (leaf 4555257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4358451)) (.fork (leaf 4374813) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 442032743119)) (.fork (leaf 48934106603603) (leaf 4260209)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 53002939)) (.fork (leaf 35738356211759) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 141304224751841) (leaf 4505987)) (.fork (leaf 122608365592731) (leaf 657))))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 141304358985919)) (.fork (leaf 655) (leaf 124807791796355))) (.fork (.fork (leaf 53017886822) (leaf 24740957921293)) (.fork (leaf 639) (leaf 54843921)))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 141304224768245)) (.fork (leaf 434515632827) (leaf 445120127705))) (.fork (.fork (leaf 4276565) (leaf 455858856691)) (leaf 4325755)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a4e3c0b30d112716205816293871f242a449c1851219824dfc719092d26f60f085ba93770f9c47f49b9826623fa4dbc71711fd26d624888fe9367076c47f49b18b6623fa4d7c8ff061612b24d6c8ff00e212b2455c8ab11fd26ae20f88fe935305d447f49a7857623fa4d2c02511fd268e3de88fe934314dc47f499f8cae23fa4cec3dd11fd266e09388fe9333082447f499791fe1774480499591fe0d34480499391fe02c4480499191fe1024480498f91fe0584480498d91fe0aac480498b91fe004c480498991fe1f1c480498791fe151c480498591fe0a1c480498391fe0fa4480498191fe1674256497f91fe0c4c256497d8e6623fa4bdc4b511fd25e610388fe92ef14741c6829a92eb1584480497385ae24024b8c03d120125be3cb890092db1434480496b84c624024b4c901005207ea415c82b1201259e480853b03f52596270890092c7181c4804961870224024afc0db120125760c3890092b70b3c480495991fe152c480495791fe0a2c48049558cc624024a9c9010b7a23fa4a8c8ff065a24024a7c90109ce23fa4a6c9010f3a23fa4a5c90103ae07ea4a4c9010b5a07ea411c8231201251e48081e911fd251619b89009287025448049418eea240249fc76109be027a49ec4dd07b610740e386c70201243e48780de927717fc1024939802224de14b83c491ef23dc212822e924f0a0c42c885710a624942d58779086e1fb448c8509124e0e6249ac91712360f9432e8763011210dc3c988fc92671ae447b88c104b20cd4117828d084a0d7c0ee80e1078205fa496c695118224b2498c1bb02fd24be34a892d8de605fa495c763125310dc3c949278dda0bfa3fdc7fb034d249648d8283011216ac29f843709461e4c44281b51205248e237843b064e0b0411749218e32125c0f849038e7a240c3f187e50da20e640308354920723c434780b90bc6018436887e90731247e48b891b123e0f943b184370cba022447e8793036a01844818399101a21fc0f6490389c60f943b1843701121974481491f9236245c32e83e50112204440a891d83da21ec251491789c6246e0c58631036a1cf448c891b0fca1fa448b491b923608342c3863104be06d43bc806110aa0e6248dc0b906aa1a3c47887e30da2213c42883990ef212fc12f858692331f9c3f589178f5a23c436889158bc61a3a489c22505820c9a488c8f7066a0a3448380e103ba1094117490f86420a0c06285990f66114c04c8727015e1a02486c321110e220448649058d2a11bc37985e9120924363e1802b091e242e251880d03d9242617f8398920f04441af84c30782241616388bd02fd240e25188fd110a1e4c1cc81b500c123fe39b88fe920312e447fc595061923f647e880d102607b443e877891fb128c43d888303da203c3bc48fb863620f42d148f98636235c2d148f78eae23d638188f38f6e09ba478c51d089923be29483fa91db09cc1fd48eb8c920fea474c3d507f5239e38283fa91cb11fc1fd48e3805a0fea470c78707f5237e27f83fa91bb06a41fd48db87f608040a548d987f619ec0a548d787f60a7c0a548d5888a12b2469c1990959234635d85ca919f060c2e548cd8f1e172a465c5050b95232631485ca918f0ebc2e548c58bae172a461c5530b9523062e581ef068522fe2e5877d068522f62e58619068522ee1fd8165014522e61fd82ad014522de1fd8015014522d61fd87cb014522ce2e585d3053522c62e58349053522be2e580ab053522b62e5867f053522ae3a484ac91530e1c25648a78d8a12b2452c43d0959228e16184ac914312b41d381fa913f12b407c81fa913b12b436f81fa913712b422d81fa91330efc0514897821e028a44ac6f10145224e23680a2912306e4051488f8b1a028a446c3330145222e05187710ced222605182430ced221e05183930ced221605186cf0ced220e05184470ced2206051819b0ced21fe05182e10ced21f605180490ced21ee05187a50ced21e605185d9053521de05180ad053521d60518685053521ce29e84ac90e30a04256486f8cb612b2436c29b07c6028a435c29b025a028a434c29b0e22028a433c29b091a028a432c0b70535218e346829a90c3103c14d485f82ce0a6a42ec2af0535216e00b829a90b30a6c364800090af0a6c0c9800090ab0a6c16d800090a70a6c021800090a30a6c28a8000909f0a6c1348000909b00bc0a5484b8f1a052a424c5030295211e12b814a908b0d1c0a5484382961f6c1fd4841829615641fd483f852a052a41ec14b0c3e0fea41dc30703f520e603481fa906f132c0fd48358bda07ea419c4a1068520c60f58342905f0d0c22585ca905b067c1a1482b8f8207ea414c4b103f5209e0fd87d9095920960fd809b0959208e19181fa90431c7433b481f89da19da40ec7a10ced206e33b80670145206633b87450145205e2648676902b19dc15c80a2902719dc00f80a2902319dc13c80a2901f19dc32680a2901b19dc1ec80a2901719dc1ca8000901319dc0758000900f04140fd48058dd207ea401c46503f520060d881fa8fff15fc0fd47fd85ee07ea3fdc06500011fe626280008fef149c00047f584e200023f9c64700011fc600086ad05351fbe000842705351fb6000862305351fae00086dd05351fa6000845905351f9e00082f105351f96000805705351f8e00087310535) (q (ReplayFast.packedGroup 6 0x1a0257ecab515f52996415881914c92bee57d893d05952bee1028853148e15f449e803295f30f1c2f74a6588ae0e945324af78b462bd6322859e95e70244578c0f105392aa626e83db083a01b428c824507de199c3b980310f4e164c0e380c1020206ac5548a8e95df0cd41714aed93b229ea51dca3b122d2bae14b84ee95d322cc45788ad0102194c34e85930f4e184c1f7866709e200c417184750df217bc08081ab151e2aa60be876d0f6a2aa2573c82b103220ec24a8829032a117c2c5838e91f30dbc18a847d0c8a23e2572ca1b05892b8e0f184d894a726045294ae193a615b256fc82b103211041798a6495bb27ec1174adb93f608ba56cc5b50bf92b5e1e3810095ab088429f4a7d94fa08ba569c3c706c52b462fd8574947b28f448b4acf83c61dba553c9dd154d2b2e04086530d3a164c3d38773051a153419a803105c61be45658100959b0204329869d0b261e9c30983ef0cce13c401882e30df22a4c080817d0eda0904565c203157d2b262b1858e958f0c9c21d4a6d9112222c536813c947328e43934ac5935e1ac251ec909147a0a42484c97f12112ae64ea8047157129ae47b849314d52b0e11080f31583014c23c4abf8db2065a55ec0f31577014c37f49019392240255cc84b0e292ade3b6832f06e60f143588997099d2ad63b987a691ff22cc45788ad10b2215c26e83db083a01b428c83ef153229b412c82450ee6199c3d38031038e0404547817d0eda1b645544a9987de13c417188b3115e22b40408a930ca605f434e876d0b2609043d381970c261b6454c490185f6161448080e311fd2ace3e68ab1842a2abe0888a6f94de23dc0ee4aad92b6113a553c827154e0d7c23786b9124610ec11288f5092623cc2fe831b06b626bc46a8aab8d6e27b403f89b10d620dcc3b683f913560282554c241032d2a9e04086530d3a164c3d38773051a153419a803105c61b640228611048208f43b680a702fa29ec549c0810ca62a4c34e4aa588ea03541b18aa38a6a1692543ca8708f12a8604086530d3a164c3d38773051a153419a803105c61be416c8100953f14d41718a9d88ea0d8a54dc92f1533199c0184a97858223d403f4a958ee615340184a938df204041018a8e95230fac28b4a8f8f16265c2804a8d910e24ac3408221096e0f2c14982ed1517170c30d4a898ec60f941b486ff150f014c34080f3150b176c541c3f506752a06406888709461a044f885db06d20fd437f8a7f867603cc0294a7d91b20c6c489c6b911e6244c21d4a3b9476072a53dc879116622e40a74a79817a1c8a53bc80d110e128c34089f1015e0da453ac72714e7166404c84530f6529c62f483ee94df038435c4a6d901a221c2518a5b0d01294e02e87a314a615ea535c43b0d7129a653184070d01299e41588190d9615e4532c1950e8220a2531c4a714c31dfc0d28a5f8a420c3c48b4a5d8f5a1b4252dc9f106d216643d9845301321c9c057857d030a10bc231834b0bb60a4c1fa85c30676186c07982ed00a6046423c8751044200ac29f83210ec6037c21b88fd0dda24643bc8793036a28a41024a598d3a194a52bc8370bf929561f5814c94a717ec1204a5192fe051a527c8c102fd293634081590bb619ba523ca470fc61b441aa891f06d216643d9845301321c9c0578680949713c41f786950b1e158c3b387c506de292c2d189f313f611f4237831b06be2364146833504b1292e46b88db063609644798335044a0a34160835f064e10ec23749259236249429f87791106128a524c82b12821dac0ca4a4791e21a3c05c891f06d216643d9845301321c9c0578680948b28043bc4a438b321a043d980af08a61c9c04c4a41909e0e6251fc4370b5607b251ec1cb14771ecc22980990e4e28e605786809417282c3f04a3793c20bf41a881ed006220ac4a08589032928d64ed82030d8e25ec07f4a33852225fc4d0812503ed28c63b6854f093d28be38d85ae945b0acc14c4a2b854603c43694909934e19ca48cc7ed1212246247ec2830a120b4c21b87630b5614fc47e4a2990a6215c4814a278e360572512c87111aa0d441268608942f285c3044a2381ba17ca510c2970fc1287e4d783010b12175424f83c3006128760b686930eda15d41e44a1b85660c4250cc71b0545285e3b285fb0fad28561f5840494270904508c5fb02f9283e2ba86d30eda1c6c34982a302da263424f4a0d89de282e14b801094130aa41c2800a924f216442b87790fda204c48c8399124e0bfc47e86ed0a7e28142844a07806615f4165820510a6215c481813d036a24d41b485990f66114c04c8727015e1a02495c80d101e128c3bc853f125528163b184369407246c1f28369027928063c981b4922f04f4351812f122d27fe18d822f11e6089416049fd93e6168a4fdc1cf044a0b04193843b0d7127e61b789f788fa0c6a4fac1850102194c34e85930f4e1dcc1f7846f125a0d7c146833505c611d41b185350b4a035410249f38f6e1492479c8f3024123d647a807693e3197448b491b8112246a4f7c51d0df927b6039874c93d7134c10e49e9884205e24f3c2bd004d27963df853893c709fc32c49e187be04a24efc70d091527760ea85a893b70c7c04249d98ec2137a4ebc2310c0927561bf80d893a70b3401a49d184ba18ba4e7c3b5020d27363758466939706cc2c149c985f2) (ReplayFast.packedGroup 6 0x25fc4d384dd07b6107406086d9038e06ac3d380d10ee60fbc2f482c711a612cc010819714a61dbc048899703c61c6c31b829d00d621843964a99935e23544dc86b1146a08a4581c29708592b2e4d388a5099e19cc58cc637162b0e140014aa987de1dcc3d3859314d2291c51d82f50522281c26e89a712f60f6c06086d9040606ac0688aa9032e2764308876f047a078c053863714f61e44035493f88de17a41638a3b00b626ec14889a712f603fc0be876d022a133a4fdca5f0daa0264393815f05ea281c488857d155710bc102813d150724b447f491194be1b5404c8727015e1a02573c82b103205cc3fa87f70fe62b9c4ef891113b616e40ca844101ce089c18b861703fe1f744ba882c92232b9c4ef81730d3e1fd43f989491222209c41d874114ce2b7c5328759044e0f441b28009107e212c5418adb04b211bc1af8aa092232b9c4e9876b092a2ac454182590102194c34e860d0062006c19a82e30df21b1c080484b93ca212c0bb4a838102194c34e8a7d08de0d7c30680310a9a13c417186f90d8e0402570c1230ba92b5e2d2853506c60b6456b4ae782e62b9c2dc89d310721fd440c87f31056065422082270c2e20b24e9c7f502e620643f9882b032a0e3c0e8803f08be110411386cd067a1a7c3fb89490fca20a41de88250f02274c300856c95cf2b9c30081730d3e2b840b987f50fe62524541882710722b7c113861710592a0e5738601105620640b9869f0fea1fcc4a48ab915062b6c1e8845714ca06541ba89e112222b6c1e8867514d61ae4117843b064e0b0411288f511e60c6c4d788d50bfa0d6c4f38aaa922329f412c8a6b0102194c3f3837512222ac455780810ca61a742c987a70ee629ac00d854d066a130c17182c708ea1be446985ef020208bc0d5805b137627ec1e885fd0cea0f341ad89e714a52446018882d0d72185c3bb8911044e074417184c10e5211d449f85ef162a06aa541c46f06be0a3457386010102194c34e85930f4e05cc11b89bd0fea1fcc4a48a8316320204329869d08de0d7c541828d0b261e9c4de837515960204329869d08de0d7c54188b911b62c0c1f78a99159a13c417184750bde2c12565c2590ee60cd41f7854d05c624b4497803108ea17bc0d586410d6a2b2c3088241047a1db43078311014e08640be8a9310f227640a789dd05a217cc353886d119a25dc3c882b4963329941e88b190102194c34e846f06be2a0c1468093033a164c3d386130e4605bc5818b0b15d2199c0dd8205006205fc572813c963309643b9833507de0b8c34a892f08ea1be42c785ef02021ae411781ab0ac61d9c3e286b506de2b2c23e824106361db44d788d513720dcc4f686b095c320ac40c87f50fee1fcc3f2883b092a2b840ca4b178d6a011258ac0810ca61a7437c8101040619042fe835b13ce27b43d18611048213bc11e876d065e029c0be81a3152601441688a7a962723cc1128b11845e2c3e35c89f785822b1a586c9b7135e26041ad89e713da017435881ad052e08a255cc8190fee1fcc3f28a490ed62b86220838f044e0744366803f15c20ef2581c8b90102194c34e846f06be2a0c1468093033a24b4497813d040a2b94018854d09e20b8c23a86f9152617bc080817d03561db41208203079a1ad40cb4ae58d02221c445888915ca14d42d280d508c61b6454085db05220fd44bf8125067603cc0298479044224ac0da89030456190c02289a716030cc452a872c95cb22ec45c88b7022e0d8c26883c70356040432082030d6a2a3c57285f295070a342c987a7116a09643b983350a9a0b8c01886f9081a0402582c6b503552a6645d88b9116e0204329869d0b261e9c30983ef0cce13c401882e308ea2a4c2f782c5035608f4320831102d600640634ae782e61fd43f9894915ce209c41c8adf044e185c4164ae78fa205cc3fa87f312922b9c3e8882b103220340b9869f046e26f43fa87f30fca1f8c4128781067a17140f984a9044e1d6418b81d10882130432a875d0a8212ac27a83ff032a292418e89e1092a1c7c3f3893f107e2a6453e8259105a29ac47b87e316092a6654c813d0102194c34e85930f4e2a0c1f786950de6163c237835f0a9a00c4416817f154e23dc117846f06be0a34049819d022e086c01180810ca61a743f18b0104b227d419a846305c61be408086d916060c6c4798225058216d455c85fc95cf29941e88add0fea05cc40c87f310562524414845f03a20e3c0ca89e114922a64237835f051a1fd40b988190fe620ac4a4882908be07441c7819513c2292457380810ca61a742c987a714ca0f4411b8b0d161609643b989f5066a0fbc2a6846305c624bc01886f902021ae411785630ece1f1436c836f160627da586c58f0d2a04f41f78a829617236418d822f0d7211f42b18b0986de2c1e3e28766950b2a143d94aa585c62a9254cc205125a2a62582cab90bf92a9e2b186b895072034278877305c6096423a888706c6128c340853513e216941b480d50b32118c3d985db15060e7a55cc04706b62ae44f389d1154e0602581c917040626e434085db07ea0cec1cf87b303960a4409287a304821db40be8a349603121c2ff8103101a221c444888b09461a044f884b706d20a4c2e1824b00a611e437f8221052224ac4bf81b51206190c09289a704561b6457fc72d15e60112542c39f150a))) (q (ReplayFast.packedGroup 6 0x274c41c882c94c7101c5314a618282298252fc6d514bd2ac6558801a91ef23dc24949178396245a559cab303cd2abe55784c294df29bc1e04ae7845e17f416085b4937713bc14b81a295072a0c09e89bb13be2b9c536825902e61a7c3fa87f3129229a417a8afb0f4e1dcc54288270e82299c56f8a650eb2089c1e8836500122b7441f846f10960d7c4834a8594de2ac45738a6d04b2182c4dd8a6905ea2bec3d38773140e13741ed823715120a444d3897f150a1f443008b0d020220340b9869f137a1f8c4e98ab913c2241c1af846f07822b744f9817f11821ae41028923085e089447a857d035e23cc523831b109e214432188d711aa168c3408a5b09460ec451689af134e08ec4f68a3100fe265c57081c5139a22941358a19093d28b6018801b066a0b8c37c80c1035601ec09283530e5a28b42f04a31935e269c11d89ed00fe1ac45708373139a229451849078a9a18340184b0d827a26ec4ef8ae714da09640b9869f0fea1fcc4a48a6905ea2bec3d38773161a209c3a08a6715be29943ac822707a20d940048add107e212c4834b0d955e2b9c0728191150a1f4430081730d3e1fd43fb87f31292274c55c89e1120e29ac56e83d1029229941ba80310a9a0d7c2618b0d105e1ae449188f500fe25b433586b70bf92c3656e83d10cea29ac16388d300b61ae4117843b064e0b0411288f306362c342fe490788de0d7c2a68191006126ee4dd8a83907612544e94af795ee1aaa4ddc1730fea1fcc4a489bb104e20e456f82270c2e20b24ddc13d156229bc4dd882f13a61dac4f08ae714da09643058237137a29a454282f50fa2281c30084dd07b610745418907150629a417a8a0715ce2a143e88601137620bc4e989e114da182c11b89bd14462b9c4f0818508c6182c11b87e7127e08142178b12944704045118205085e15f40d78a4714760a444d3897f15b6214442789f3101a08bc436822511ea23cc18d88d7135e23544f685a30d02296c25183b10e8e1bdc08a823d0eda1f541b988c30d62190c4cb89b115962bfa436c2c1064e10ec35c49078062006c19a82e3120e29b40c284630fce1f8c49f8205085e15f45238a3b052225ec4d38851109e2034117886d044a23cc18d89b90d02296c25183b100d61bdc08a823d0eda178405387d502fa230c12a864313b22c140a7486d85820c9c21d86b8920f04040e386f90f4e03043b981ab0a9a0d7c1e083cd02fe230435a8205085e15f45238a3b052225fc4d38906924f1d9c3e2822e95130614231834b0526170c30d82ed079628ec54482210afa10dc2178205145228044934b0196021e8a57fcae100fd2a0e5738a6d04b229a417a8a0709ba0f6c20e806d0a32091454287d10c02274c3b589e1046e11bc541835f040a10bc2be8a4714760a444bf89a715fe2b9c4e989e10ed629a417a8a0715060814217857d046e28ec14889a712fe291c536825908de0d7c146833505c613741ed841d150a1f44300886d0c162b9c4e989e10ed629a417a8a0715060814217857d046e28ec14889a712fe291c428884f035e2a143e88601137620bc5368259105605cc3fa87f70fe625244bd8aab15520c6c34a892f11e6163c32186b9045e2b2c2b185d50ece1f141b784d708fa0f443c2814914ca10ac22789ed12a6258c335807f13ce26d44fd872c90db040437c81c701821e9c0d587730c820fbc49780d1120d2bfe01886670a9a24bc3b986430f4e164c06081ab00f60f340928afe920f04940228643160127ee0508003070a156a4ddc9d30ed62784573860b046e26ec3b589e113f6241c09e89e10ed627ec0c284630fce2c4c217820510ae216451487790d7208bc0da843b0f260c9c21b82c11512089414888f3134e2aac18d4907820204f45358a6d101a26f453482f5140e2b6c4f98a850fa218045118205085e15f45238a3b109e214414889a7120e089447a88f30636235c4d788d50b461a0452d84a307621d1c08a876d06e627b435889b10bfa120403f49078d7210ec19382c1045d26ee018813d14de29b412c89bd14d22a1417a87d1140e180426e83db083a26ec08081c70f4e1dcc483854c93bb081443cc42f0af926ee53482f5140e29b412c818508c620343f387e3137624fc102842f0afa291c51d884f10a20a444bf89a712f621e411288f3063626bc4dc868114b6128c1d8806b0dee045411e876d0bc20ca405387d50e6a05f44cc80ff04aa253402d89d9011a230c0a783cf160921e611782c1064e10ec35c4b0586320d4a49fc859115a22cc5148779151e06d40be87930eda10dc08a8a89052225ec4d384ce937713741ed841d00da1464122866708de24b41af85e9040a1534163842f0ee6234c02d89bb0afa1e9c51d8593052203040d583cd0042294a55bc575156e068a511c4dd07b6203442b8859115a22bc458893305c61be406081ab0c82065c3088681047a296c1888a2309452a160c28463122215f42178205145206d449a8369150a1662589c57d148e28ec42788510522269c5558b1306352aae3b589e1101a26e43408acd14b6128a566c97b099e1bdc08a83c5047a1db419780a702fa068c07f82550606276453d84350f5d27ee53689fb0fa218045668aab00652b3623782590afa2b342be8259127e2aa409e4acd820204f41af828d066a0b8c37c8a69148e28ec17a8291140e) (q (ReplayFast.packedGroup 6 0x22bc46086b9157e24b421d8681064e296c2518a8503f204f45348b230baa22ac5448291114a269c4bf89ed093e0a3c3e7823d065e0e8c1e287e10ce627141778aad0c56241c3a34abf84b213741ed841d00da146412283010baa22ac2c48667157e1844277823d065e11743e7849f0cd2287c57d4acb846e182c5368259164e0c042c4813d16662cc4544829114d20bd45038b230baa15f45238acb114a269c54a82370c162c9c1808589027a2a241488a69164617542be8a47115622944d3897f103a1fdc0fc8905163629a459185d511561f8419787cf13da127a58dc6730c86218455689070e8e0f1419787cf13da127a482c2370c1629b412c8b270602162409e8b3316622a241488a6905ea281c59185d5148e2b2c45289a712fe20743fb89050ce6190c4974a9587a22b7454a87e1065e1f3c45589ed093d2a564bf86730c8624ba57dc8e511b92c1e34a858f0d7208bc5838562920f29a417a8a6d04b225044ef890713b62cd457d823b152a1e9a556c35f14de05fa57dc9df14d20bd44a08afb09d22cd2482c46f06be07e45238a6905ea2cc45998a6d04b2250440c8299000608f40f185c10c6e22341d88747038a277c483897b0fba25d44824acb901a2b2c26e83db083a01b428c82450cce00c436c860d115622944d3897f07622cb41e28637065e078c3e781a300061dbc3348673113221943d78261157d2b2e2518a5b0d012a9e35c843b064e2cd40fc8a84966b1f745878ae992de01fa593ca6d04b22a0c4df8803128220ac40c8b27006610bc26e820507b6230420e806d0a3209143918ae5149224c435c8563150a0c9c2da843b125a2ba459a813c95d3065436587590f521bec08e85fc964f2a0c4df8803128220ac40c8ae5164e1a542c78ae9092a2a140ca86cb0eb21ea437d811d0bfa16d45534ae9905615f448887d11282200c5418ae9027a29a45918acb139a2ab411b8a890522291c40c87e30d0202bc5308159023e2c6c0b481950882089c26a8417001220fc06188490d4a09d258dc57d027a291c11b8a89052220ac48887d11282200c5418ae914d22c8c56589cd155a1a040578a6102b2047c4df87e30df6146c11384d5082e002441f80c310921a9413a4acd92e61f72593c13d14d20bd45038a6d04b20fbc3b987a70b2613741ed841d00da14641228667150615f448887d1149200c436c80c1038e2b2c305823715120a444d38b23148e2cc4599894110062ba44df880d164e1b64306882b139a2ab44d38a47103220343d487590d9606544f085b9020225ec3408a5b015e128c53083b1159a05640358987023e1bdc1e2823d065e020c0d18b1b11321eba593c6fb01922c9c0d5868114b62cda524c9bf100620643808a4915b71bec36584610f512cde59b84a295972b2c34a8237027a2a241488a6916461754452860b134e25fc2be8a4716622ccc4a0880315062b941e887f7105620644068adb0de61a0452d84a307622ce43808169032a039c18b81ff15fa18dc0f180030ce6190c0bf4b39827a29a459185d50c1620345988b331282200c541857d15ca0f44565868114b6128c52383b115b611bc1af823715120a4445289a712fe0bd45368259137e20ac40c86fb0f521d643658195149216e448387470c6e078c00186730c8624ba57ec46f0bd20d7c544829114d2269c17a8a6d04b225043a381c513be241c4bd87dd12ea0b1c45e892e920f241c57e4acb846e04f4544829114d22c8c2ea8a6d04b20bd450384dd07b610740368519048a182c4d3857d148e2cc45998a83137e200c40683ef0cce1dcc3d3859301822b2c36587590f521bec4eb80c90e0206ac5938031166e128c52d8680959729a417a8a0714da09641f787730f4e13741ed841d038e2a2414889a712fe200c4a0882b1032065452485b915f604044bd8203099e2b2c31b886503c61dbc55f4b378c1a0ec42cb80dd0e8e1bdc31b823d03c60c443b785f30822065a574c9bf105620641cd82490eb2074436582e515d12afe26e83db083a01b428c82450cce00c43068abe966b27842dc8b34926324c40b74b3594d20bd45038a6d04b20fbc57e88fe9663213c42b8b309667214442c8b3193ba291a597c36f062a11f432288fa96571ae44608b2b02dd2cb63068746965708bc3e2817f0ece2ca62b181ba964f13741ed80c101a206aa592c59301812c8e0c286e7035e291c217885304092ab655685d4964324141f74b1f844e002441f4b1d8d2a0fba58dc1590a0e2c6a556c2bf15592c6e301815895cb26fc41588190aee115c574c6fb02d206524fdc8ad115e15a2554ca85064e10ec35c4aab8966294a582c9db0fb92bfe1e88a850c261c8c0b780630b6a2bfc46c831b045e1ae423e804106de2c4a57fc2590ee60fbc436c695154e163a589c7c5011524fe1f5815494470ecc2ea4ae1925a0fba518c46f06be153433384f1125a2a965528204945b1904491c4750bde06aa587c8f5161e08ba563cac70d712ae61e48a2b093d2c3634085db07e9212e03f831b11e6135a529c9b30a66294a532c58113312b7e11580449613236c2d1822f0d7219142b183151611299e1b785a3104f191418a4a8587a2073c11282c1045d2c461af8b1108dd274e56e846f06be0a34278833507de096434a8b0b0b1d2a0e4a081731032200c4158a830b72065422082270c2e) (ReplayFast.packedGroup 6 0x1ac256eca3b052225fc0fb890911962ab258dc23d0faa230a55fc46314da0204329869d0b261e9c12c87730fc61fdc11b860b150604f4524806f157e1a042ed83f5067603cc0298aa90cea07e43108a6b0b1220741808941101a2c6c53680810ca61a742c987a704b21dcc3f187f7046e182c541813d149201bc55f8aa90cea07e4310868114d6162440e830112822064406897f15ba29b4040865304b21f8c11b860b027a29240378abf155219d43408a6b0b120c0440686d9166e229452b85fd0baa1b9c4888a47015e1f4439380990c1a114c3d9859906d227c425183b10e8e0f1431b832f03c6068c001876f15be2bec4f38aad06b60a344f6856b066a18f41718a1e966f1b644bf82370c1604f452486810b120c044068b37027a29b43f182370c16292455f8aa9074a29ac2c483011156200c41589490c1a296c4f6849e966f17543738a47015e1c9c04c860d08a61ecc2cc836913e2128c1d88747078a18dc19781e30346000c3b7867310ca241c0cb4add806215341af891315ba27cc2d18b37114a295c2fe85d50dce244452380af0fa21c9c16f8099109a09d41ad8b3508a627144f387b30e5a1664001836903c627c431b8a9509452cde537897f02fe04940fb82990fc2000c11e832f03c617043e78637166e22ac4f6849e966f17543738a47109e214444683b1166a1d1a58dc291122e28ec37f87b30dce0da41cf85d5123e27c44558b3506aa128c36883b10fa21d1c37b83c504d608f4197871b0bc21f3c0d187df0bfa20dc58d854d06be29bc587891315ba27cc2d182df13da1204426827506b604ec03f89c513ce22541a08353119e05fa58dc8ab00621b644f689058276226431e4a9587621d1a59ac9df0d8e13a459a8aee943f03744914afb92fe1cb44328044920f09844f683c894b71b644bf854f05461db438d84290da617f441b8829104a27b41e4803b05aa228a55fc4630102194c34e85930f4e09643b983ef0b120c04237835f0a9a00c4519829114761b9c2ea860d0db22b2e40686810bb60fd419d80f300a61bfc1b4891f13e20d5425186d107621d1c37b83c5047a0cbc22e87cf03462c5c46e835115952c5e45583050c7204ea519c58900622b6c4bf83011466183436c8adb05321f84001829d047a0cbc0f1871b0256068c31b80910e8e1e8c022892f04c20de458b83c90f5e278c449870f010d28ce0fb872d114a17543738a470c8624ba572c1190ea123fe4e688ab0cd1292652488ff0d2a163c4a0880316122a0c5724a9f852e19c247fc941100623fc5548a8315c924ee12c8ab3033a045c10d8023090e1af449d85a512662a7a489c8d70636244c11748ff91fe27845248b0706de29b404086530d3a0964237835f051a0cd417186f91506200c4a084950b72040457283d108fa0c6c4f68a9891ff292443689411032200c415819508ae2a142da86cb0eb21ea454189bf0df604742fe4aef8d8e183408080310df22ac45774ab784062ccc3d18acf0c6d2c9e18d88f3044a0b041174aa59562153419a8aa5149f0d7c5378a4e940f16d4160822e94d30cec1cf4b0b86d227c42514b0987a22c2441e8b0a95ff008425987a2962f049458b4ab9939a22ac1e1835115712b6e092892e949329b404086530d3a164c3d383ef0ee60964524822f11b620f42d186130e4605bc03186b900822a0c4df8803128220ac40c8ae50c8a0c541b787c5011617f424a811d15b60652524ca6d07de13c4171847506c614d404086530d3a164c3d386130ee609642d287231506200c4a08a4901aa0814460893116162b941e84a4994da0204329869d0b261e9c1f7877304b2236418d84f105c611d41b185350c2608dc09e85a5151a0a44524872302de018c35c8041046a29dc46d8a831006250437385d515ca2bfc11782850d56167c32285a30c9617f256fc12515bd29f635c843b14fa0c9a546c6bd020622245408a8d08c606d406a8a290409292653683ef149218344f280810ca61a742c987a70ee6096445a813d14d20bd450386130e46200c4a0882b10322c9c53683ef09e20b8c23a83630a6a18344f285a50102194c34e85930f4e1dcc12c88b7116a04f43098723150608dc4df880301aa118c5408ab711fe20f45848a3291ff29b404086530d3a164c3d383ef0ee6096409e8a810c1a279445b88b50c261c8c5418237137e200c55b83d1161628ca593c205118224c4593883d11fd2c9e53680810ca61a742c987a707de1dcc12c8a83100625045858ae507a123fe5848457032a077c47f4a3394661f84593832f0d96068c3ac87af0f522afa519c8a5146624c255fc9d70df52ade541880312822b92524ca6d0102194c34e85930f4e184c33380311506292255ec33b157a0a4251bc8ab0062182c1e18a37156e00c41e18a3707912b2e1e183c896470acc0414a7d91b629f2598c3ad000a0cfc3ee4b3392f61b1c2674a7d94fa20f42d1822f13e62a2616081cf04492c9e1f780810ca61a742c987a70ee6096445b88b50fc20cbc0d1855d0eda05f459389e50c1a1b643d74b2792822064401882b032a278404086530d3a164c3d3861307de199c278877300620b8c12c82390df222e40808a938d8e2a4a536c60b046e1fdc4068a6d164e0c0440e8589027a29a45448b3316620bd45918291140e17544d388a5159610bc1028853115a)))) (q (q (ReplayFast.packedGroup 6 0x118c37385db0baa0fd419d80f300a61bfc36c8369123e27c41aa84a30da20ec43a383c5065e1f3c0d189ed120921b612c87e315962aa40fc86811566067441e8941101a21b435c843b12761b641938b31065e0f142778ad7040a03542d2853506c611d41e382e308920cd4146896b13da08bc1608225039e27cc2d1884d0da61c6c1518b09125d2cc63f1868110da24ec12c8ab3033a250440681a313a617541d985db07ea0cec07980530dfe0da448f89f1126a0d5425181b50da20ec45148747040a045406a876d0b4a05f429a836308ea0f1c2248b3112b225cc5038100966327b41e4863d081a10d45984aa18dce1752497c5d50766176c1fa833b0e8e2ccc079810100a600143ee86ff067e0da41d689f104b6128a426c3c90c7a10340c48b3092d72abc4b9897112d6040458882c7040623d44698a5300fd2cc65988100940f103451a4a4b808a08ac0bf486d9476203423186e70bb617541fa88ab067603cc02986ff06d2247c4f8835509461b441d88747078a0cbc3e789ed093d2c1e0e784d6959728ec12c89f508c61b9c2ea86d915952b7607d81a3093609644208819051a0cd4171847506c614d42d280d5040a215c42c888d11ba0e0c4f6863c951b25fc3f084ef054e2bfc50f49d390821f3c07d8b0911b92bbe52485890fee08dc3058a6d027a0c0440e8abf154a18340184aa58102194c34e85930f4e09643b98941101a1f8c2a68aa506be118c2378aa90d0207e42ed83f5067603cc0298aef13a62274556829114761bfc37383690baa247c4f8835509461b441d887470dee0f1411e832f08ba1f3c42088dd0c7227b409d49d388c61a042ed83f5067603cc0298841101a1f8c4e9835f14de25fc546881909361f3c07d88dd16122b724e9c29114761bfc37383690baa247c4f8835509461b441d887470dee0f1411e832f08ba1f3c58488dc955b226c40688a50baa1b9c52380af0e4e026422987b30b320da44f884a307621d1c31b81e300062ab4518c1250c861cb256ec5d50dce291c56e884f10a2000c44681e3076218dc3a34aef93be2bbc3638acc951b0cbc3f081f7024a05fa584c8ab093e03b43344abf949201bc2c4881d060204f4536860b046e1fdc4a08abf11b20c6c4798a770062183453e846f06be0a34049819d022e086c011848711b20c6c4798225101a221c25189f106d21ae434088db116e22d4584889d151a226c36c8a310f5d2a361488a81151a1bfc2d280530a6a0d8c23a82e309e2274c1f78b07045e0f44436892d09ae292c33a8a07040a1b642ff87af02060ecc17581a30da612dc2ea823d065e1c6c14983970ce20a8c2e185fd04961f4416f89ed106e0d6c09d8481109a279c03f82e7125e17d41a04b0994fa11bc1af828d0126067408b821b0046121c46c831b11e622dc45a888b11122c241b18475078e0b8c22484f113a60fbc58383d1125a135c0fc82050bfe1b643d782eb03461b4c11e832f0e36183c1e287e1054625dc550897f15b607da550c29115020ecc2ea88ab093e144403f8b330e8e04043c8896f075a0f4c3ee4b09916e22d429a85a5151a2c241484abf9492162440e830114da0204329869d0b261e9c30582370fee250412c8773157e2a9449d80311542296c2ea83b3124a27d434085db07ea0cec07980530d7210ec1938b271566067409e8941101a1f8c1a886d911be1b6444d8b0f065e1f8427782a715292c3e1a881a313da0f2246fc2910dfe0da448f89f1126a0d5425181b50da228a41d882050e8e035408a83c50b4a1db4197853502fa068c1b183c90f5e11d41e381bf11be10d42248a35075a04045878aa6924b29b404086530d3a164c3d382590ee62afc4fa86810d7224ec524830114b617541d985db07ea0cec079805312821fdc40e8589154210ec1938b27154a00c409e8237124a0a4437f8369146d2ba645b88b508c62c245408290961325fc36c87af14630bac0d1823d065e1f543f084ef152929de53e846f06be1a044438a771116222404086530d3a164c3d386130cce1534518869509e2118c373858f160e0b8c54085db0baa2c2426b86f905220fd40fc897f114a0cec079805308f22b6c11081f71256000c14e81b503c61c6c481863701222ccc0808ae90e8e218c02286e305b92ba64ef84e915d21f7254acaff143f287c39689fb008a234446149258db20d444bf8925065e1f8427782a703ee2bfc50fc125143d249636c81a313da0f2251bca6d04b22acc0ce8abf1492162404086530d3a164c3d38773154a00c436c89f50d7210ec1938b2706a225043fb881d1542182c40687e3123e27c449a8355094606d436883b114521d1c1028115078a03543b6832f0b4a05f40d1853507921ebc1b181bf11be10d423a83c7146a11240808b0f075a2a9e55383d300fd296e5368259157e0204329869d0b261e9c3b989f50d021ae449d8103096e0a4c2e1861b05da10ec1938b271552115c5248589154a00c4180813d0c1608dc3068a5b1142229414883cb04421b64524858900620d441e1860b100620343f38a370792246c49281a30a7e0cbc25183c51529296e1e189af093e153c3e7876d065e0dcc1e284cf132e2cda50fc8c315af22b4457819695430204329869d0b261e9c3b98aa5006227d4559819d13be0e2c16c8aa715422b5c52780d504092cde4d7835111aa) (q (ReplayFast.packedGroup 6 0x270c1844b35938601aa51bc9e507912a9e4f287ae952b270c26747ef8fde0d4a587c9c90211237e4f3864e964f27ac050492593ca05da52dc9590cbd2cc6417866a91d326fc37d489d90361992497c98100b921364df813e921b259c4864a8190d226f431f49f7915627da495c8a91255274e41589d2949f271c5274b09939a2c22484c9c712112a3e4ed8a8e94ef27ac53b4ac393862ab2554c8a715512cae59582e8966f22ac4d189f6945f28bc4ca8b36945f26bc42b88b1115a2354512824d10e20d440ec8a2f0802209425783fc95c7040437c869c966f210445888ad144a2cdc571832491fb0e1423d490d939a0724227486d92f621b248ec919086e2474110813c90f327243014a7594ea15f43408185085e118c43c890d0bb606d406f83f511fa0cec561813c921b1a0448685db150217c24b5c2970b4d2586350896091f70eb434e856f0b2529062aa87d7056617ec33c8429114621ac41283fc94bb275406347e990d60ff23f1c4bf041a0d543f187e90fca29723f1ca410fc52b962e1861b05da2b92588c117156706745598093051a2c4411288fb04b1298e531868091eb0a3419a4a758d0229d45014935926a143c35c49358e8624d2482c519147701b4573c41d0fe30f6c26e8914925b040c49dc93b14fa24b249ac2b1093a03a428c806d083a0f6c26e8915827a245417a815f0e4e026422987b30b320da449a81b510f21a0453182cb05e92456019857d05962452523ca470afa10bc42c8204948f04f44288a46922b24a4102487994520812500ca0110f22452500c8570409245609e884f148d23c648a88f093eb27cc4fa843693e727cc50087f10fca24c24f9c7ed16561de2498c7ad12052cae595893101461bd414d4931926219dc32880a292630004384829a96572cac498800109060a6a498c67704fa028a595c0a302260a6a56ec9eb03e9246651481b510b2215c28487930dda24643bc48f391e6220446e845d047a105440c8adc923f214c3f1891f06d204f24fbc9cd093d23ce494857d006613741ed841d00da14644408259048a1ae4479822513ee199c018872316560dbc46089310ac627cc1eb8ae693e7168c4f9847d06360adc573486d93b622cc45680e5136a189a574c9c712fe26fc574866c920f12dc149490b8fce1f9428d82270382205a48dc91b03d927c64e181c4947b214c102842f0afa28f2501c13d110e22041b48a0313e2242a432c2df06b529860578a6094f7276433e8a7a93a720640ca4afb916a22ec3044aad8b2226343a349118f2611a24f7c04f05d21eb44f74a578c261e9a546c5930d39293e41181a6952f2a5c1174add935a25e443985df02d92966040859314b1287e46d87ef040a04f4523857d085e0204329869d0b261e9c3b9825894d7275445788b104452aa64e3890893eb204440a891d018a16643d9845301321c9c0578680945f228c3048a2f06e124b6237835f051a024c0ce81170436008c24386bd0bfe16941028535125a0d8c1f7847509e20b8a3f1c0b906aa1a3c36887e311e128ce48989fc959710bc0d74aef8f661662540c3f514ff29fc23c491d85061d8c2d5853f123927de11789f712592b6e45589cd0cd124a64298a47027924ae45589cd0e4923f64458889110e220414188fd12561bb40f689190b5624a43bc48fb91b62364479c1cf11e627cc47d4a75815e29d2525c38505512ba6505867294ef0d044c7872a954b271c55f4961939a259c3488961089d2afe4bf867314162482506cad7141a2482513c2a3144e248240ec9db116622b454787af15a32b440be49c5938a0bba524ca490b122074180813d14da182c11b87f712822afc41e8aa511b6168c4f981cf14ee00c43068ae914fa11bc1af828d0126067408b821b0046121c46d8887116e22d444588890db21ebc17581a30da608f4197871b0c1e0e5c1e284ef05462b5c10289770bfe03542d2853506c611d417184f107de1a543798a4b15b60a4454083b30baa22ac4f6813b13960b9c2838746954b29242c487f7046e182c536813d0602207455f8aa500620964559819d107a250440687e315de2b2c5778a490b121fdc11b860b14da04f4180881d157e2a94018825912fe28cc4fa8aa903f21b64535832f0fc213bc1538aff143d29ae12c89f514d617f4559819d12821f9c0d18add149e081406a85a50a6a0d8c1e389ed108a14b41e4840d02022b34002833f13b21e0c0de85c709b6099a519caef149216243fb82370c1629b409e8301103a01bc55f8aa5006202043298259101a28cc5358aa90d0219d454688a514ae17542fe86e71222291c05787d10e4e1b645568099051a114c19a87b305c6166423a83690bde27c425183b10e8e0f1431b832f03c6068c001876f15f6279c1ad89ed0ad618f406e81aa951b04f44bf88190db22a34197849b0346274c2ea86e7148e213c428888d07621d1c31b81e300061dbc3398865120e065a519c6530d3a164c3d382590ee628cc1f74acb85222b2c5358aa90d0207e44368a3b0d7210ec49d86d9064e24145278205045e035416085a5044a23d429a81cf06c627cc23a83c70b4611244b589ed109a068c369832f0e360f1433882a3125e227409d85fd11d214b403f81f5132e133a482c259051a0cd4171847506c614d42d280d5040a2b5c277832f15b928ee44e8a3b101a) (ReplayFast.packedGroup 6 0x31a656a891a922b2fb4585887b123524f649e891496332c644f84c67924e2b22632c0d10fe1318e4b98c4898c321cc60d4b6b940a2dac53f8c5f10f62b5262fcbef147d31765f38a3e98b72c2c5f6880d123531665b487c317ce20345f54c578fce1fac3d68a68920b295c4828a8d18ab2db453a4c538d6e305a628c975182d313e3898900965f0f445974c4d97c229e2625ca6f17bd31265ad8acd067e2762623ca3914e531164ad8c2d057e03bc5d18b0e988725e454a4c4192322e6a61fcad91512215642a89fe987329fc5518c38980b21ec4d689a912fe25e44f88a9510c21d7c1278c05133318b44cc4c3d90ea21dc4f84c3b960e212c42ac8d713f9283e5078ad49223244442a84f70a12042a42ac85110aa240a61cc463161930de4698a40986b0d9c1d88c33969a24e44f84aa592f2229c4398909154a15742358c1a986321cc4d6887f117e234c5208b4d124221742358977180d30be4d08bf6941f2fbc43d8a3e956f1b1c55b4b0192fe2c0250ec819135a28724e6c9cd1156283a55fc8a7138e2afa529c82f14a52d9602783990da21de41698b6496c7013c1cc86d109ee00dc5b14aa5914e269c5524c2d92ce273415f844e9857253422a85650a252b1642080f10eb62b12614c3850b9a1fa2613c825012e050c3c04c25929a1d2c21f85129683206420082131681308e15986790fd12cc64a584610aa22cc2610c8410bf60dcc5624a5b8bf6150c52d4c1f8bf616dc0464c1d8bf602943f44c1b903217ec3498b409833252c0ab8b30982f252c0a48b30982b25340c78512982721041148ac49823210403c8ac4981f210426c8ac4981b0d143f44c0b9032179c5a04c09903202ec5a04c0790320d745a04aad93860ec45564a3192fe271c5184b17939a2c5a54cc84109762a62602c8771382034a4e8c9d1115e16823fdc823138e1fea4f1c9e3116e021a601c967139a113a600c9e900312ffe4e688ab07e12ff64e688ab0e49272e4e582e697f7272c2b94bf9939a22ac09d4bf792fe271c3394a51938e29425fac97f138e1cb25f9c9c712fe07da405c9c712fe07da4ecc9d910161e0a534c04f07321b442848b6491e31eb4368873d11e124be41780f10dca24ba5b3c82f0bf615ec497492d8d02056449684b70aad29863408a6102b1241e340892d120d2aee3e8829116ce2aea48bc7d1052229a448b4ac18fa22d9c5604aef8fa229a45774a5f8fa2026452f4a8b85222a2c17683ca97e30a4448b809908a52b5609e8ad509452c2e585813c95cb2b9409e4bef827a08841414bed827a0da41f24beb83da123c06f4b13845e2c4c2fe4be9845e17f449a828509c92a26544822e959708bc1428234955f0b1c01885e90ccd23d61638259155e23d2592c2c700622abc2a64a7194e20b1a53cca79058d28ee12c83ad14761dcc0254ab184b200c45588334956709641af88f4956b2ad412c4905920a091412c4af9820206ac5598af895cf2b9c0e3810095a704045598ad296232c4426881aa8fe306ac59287f094c708142ea8acb14c52a8e1028aa301a92f9e01584a297cb0c6c03f847d0bed2bde57b831a904f01fc2d188270bed2c1e583807e96531ae4594817e91ef1ae42fe88f708752b2656486b897c71ae4020806297c31bcc0bf4a6f94de05fa5efc03106be1532511c0310d2a199a49dc93b144520b62c5877710592f762c5861c97b711543cd48dd81e2189446e48c381e2100c4614a6581e22992451c0f106e2228a5ecc0f10fbd2f5e07884f297ab03c42444bd3870a056c4614bd1870a033445147ef870a1cec3f74977870a16fc4bb4bcf870a13ea5e6c38506492f2e14b82a711852f2614b84bd0fdd2f1e14b808f12ed2f1614b81c297870a5c2e84bc1852e074a4aac0970d162552414c09701fa20a24e9c097047e274a5dfc0970ef52ef63a584f8977710042fc88a2911b10041f6888c9773100409b8976976f0acc22e88dc968f0acc1328b46976b0acc2f087ee97670acc0b54bb18566029a5d7c2b30a5d2eb6159839697570acc1d14ba985661ec25d3c4db0c2e20b25d2c4db0b8d2e8e26d83b6907f1184150883e902f118423988169743118436589d2973f11842e747e38ef213dc169810a92231de427b89110fc52e762fd86e111b92e6e2fd800f118526662fd873513312e662fd842911452e5e2fd81e511192e562fd84eb12ed2e4e054883e9723054441f4b8f87fe20fa5c6c33910592e2e128895497130e94414489d8db622725c3c44113a52e1622b89d2970703ec46e4b8184a623725bfc3a911b92df634188c296f71abc4514b79827222325bbc72111192dd610587ee96e712644bb4b718f32163a5b7c16f0e452db6329808096d71a1c1fa4b698642037a57acaf5019604d25b3c5c30495245e3d9891696c70ee45b14b658dda2d8e17f88f096c326fc277832f00220fca5afc48513d609041fc8045119e1caa55cc9e5157120764f2881c965b270c5964aab905e234c5554b5d93ca1eba599c9c316652b364ed8acc96b7276c0024b5993ca01425abc9e504d927564ea822296ab27541b54b5393aa17ca5a8c9bf07e52d3e4df84a4969b26fc3364b4b93ce13325a4c9df03792d1e40d86329393272435f4b45939210ca5a1c9db07552d064d6816c967f27ac2e44b3d93b603fa59dc9e50a3d2bf64f2863c9673))) (q (ReplayFast.packedGroup 6 0x9342068ad9110e32f466a8c7f0f0a2a24689883d13fa0e0c0c8881c9a2b23dc63d4d13910e32f455a8a8d16da0614231891f14e62a244ff88d713fa24344b1895b152e29342b3862b10da2b0c54883769a231b4c51b4a5994b2322a687c91917de317c5b48cee9a1b24145948c3f197a329453f8cd915b1330645a8ab5198123e61e881710c9623e261fc9ed187d323616c881c987f32f46518c3f0bd632f46518c3f191a343463d8ac7118a2a22646ccbd194630fc40c8ccd190e04746468ac718f63424685851a9a1b25e443988b1115a177c1268c1b180e1f5c5e6860911422482685c1710c962c7a684c11d100223a42ef8873197a22044bc8c1b19ea104c2cd89bd115e2304458860119ae19045a98b550d823002683c8af115a1b64682c60d032d30fe4828b29187e2b6267ac91f19a22bba61fccbd194630fc42a887313ae32f466c891f11ee33d463d4c3f997a328c61f8cbd19b2247c646886f11ee31ec1268cf490ab2a2413b841910a933d62ef8cf515dd340e4bc823b143933d643d8919140a32f466c8a7f15aa2a143c286a1180625e44b18cf5143934064af890c991b21ec48c8a05197a336453f8ad510323334643880112f2323463d86d90c1a177c4398a1c931b263460d4c9d9512131c2388c9c991324645f78c5f16d2322265ecae111ee32f45638cdd151133fe49b8c4299fb26c46104a6b91fa29aa67ccb4106ed28be5708ac719ba2a22568ca19181524a630088e899cb2f9c5b44cfb99f62a2265ec9ed197a2b8447b8c83158e28cc11d8a9694672b845638a33151132f66418cbd049a2b8447b8ce510322b1c544892915a22db40c28463161a29fc65288c5154222a451789ff107a27f41c18cf897fb292c5bf4cbd95c223dc6728ac7150a15dc5688b6d030a118c6458c89990e04746444ad195c22b1c5428ce519aa201c40c8c8314fa24cc17188591166215c4568ad1197a2b8c3778a8f06ee033c508888d0aea2cec1c188dd137326e45624cf999f22cda568cac7150a33544038a7d12660b8c45988ad197a2b445714cfb842e06fc64e4ad1946e2b445474cd5900e3352677cc89190d33966418ce519de27b4570891918be29fc5638a8911ee21c41268cfb15c22b1c4628a8899f727644548cfb145e27fc41e89fd0c722ff40058a4b124133ee5708a7d10b2215c5bc8a19166d33e65158afc99ef28245fe4cef99ca21bc64188b1115a25e412685df18362d043eb81d90c12228449049cd939a28da676c60d141933966418ce519621f0c48c8ced18be28fc5f58c8713da20045708b0d08c606145638a850aee241c47b811d11d233bc5604cf199e22a2267ac23b152d33ce49f8b41131a27da678c30507863272516cc8108a228da519c4810a5a28ca677cb6d15c229f449982e319de18045164cb7996e2a52677c80116da2b8453e893305c62b1c5428577120e32c445788b111d232bc4de860117ce248c06e8b5314360bac3068afc99db320c67289ed15c22b1c54488b1115a25e447b88c513b221cc2ef8c0718362f342a78b3711421b643044ceb92f2268c60d81150c1a310a642c37b190933a65e68c0699cb29fc5f78b69190e33945704ce7860a0f0c4794ce5923e2bbc4008a7f1232281462f887b15aa2b1c542857718fa047447b4ce3934227da670cb0d08c606145b68a8d156a236446d8c9499bf2c34231818516da2a3455a88d911b6336a66ec3d7056e28ca62accd71246315264bcb0d08c606145b68a8d156a236464b4cdb87ae0adc64a4c3f920a2ca413b85eb083230fa64bc8db192d33666548cc499af2ad43f84cd5928616e45c24cd387122c12668c8811989328e494893b154206145b68a8d156a22046514ccf9966330c5864ccd99621f0c5b48beb17de22046628a7e992332444fd4ccb95e615a2664c963121a27f400e8912998f221c662cab5161a330e546846316da0612660c9e1081a2e144a18ae699172da45868c8a997f22bc4568196997b27842068b8512862b8a65dc64b02e2325265ccb35196f265c5934cb5902a204c42c8853031a08dc5b24cb394fa2ad2658c90715c932be560880118f932b61eb82b70d3230ea655ca85158e2c345708463030a2db45468ab511b2236c5974c898ffe2044407885910a623a45418c889953236c46c8ca79512327664e89fe994b24646508a049947328c4438ab4994724645028b0d14fe328656a880d18bd327e4258b07193b20f44fe4c9b901a2f9a64cc8070ed62e1264bc41904ee32564fe89f8992720dc2b5835a9427284c0cb4c9195e6202a647c3d1083209dc47c4c8d958e2a142bb891f18fa2bba52cc463156a29640c24c8b94fe2fba644c7f916c9321e42c8a2910a62d8e3f187e70fd61fb45b14c818db23202642ca6f14e1320e4608c4a99032b3c56b4c7f956a2b9a63ec0d711d131ee48288c117c2288a5ddcbbb104a100425787e896532dbc4608b2898f322144418b9498ef22f45384c75922611ba639c26106062d62638c7ad009e2cac5dc4c6f90fe21f44bb49d992762c32472c8ef11ca2d5a5dbc887176d231632581711465285e4d388a7049a21c45148abf1242190c42e87d700222e6c5108a17118a202a50bc9bf117622d44698871049a285c3364b5b960a2d6c5a4833f04ce2e944ec4b49960a2d6c19f8b4898db27c4635c9371811) (q (ReplayFast.packedGroup 6 0x2464502885910ae23dc6748bc115c229f45638ce110b2215c1ab8ceb13b2223436c8cf110e6177c50e488d911a0cc46834ceb94fe329443985df12f2306c1208d0699d32f9c56a8a7f19d22b8453f8ac7151221cc2ef88c519d62762674ca3f16f2203c40883011432276467889a3166e2294545818d149206824fdcc83145e23da50ec9e50c1a25e450e4bc195c22f045708c8716d232c43e18be7101a2fac4398979158e27942ef88f71682076436c88e313fe14b454b8cfb1a052f066418a2f11ed343667083571946268c666891f19662a345b68185196a118c5868a7f157a329468689ed166d343600587cf162a24dc4058635188532f641c8c1699c3338465e8d0d178222a44608853117e268c4388a0d124213a42aa801102ba2eac5758bc5143227ec56d8b4b08ee271455f4bd197a230a64128c2899c30e845e048e19072314267aca91166533164408cc4944f22a45138b36997b24145948927197a32ac53f8ca519ea0e845e04cf5978221bc68688a91242057450c89ed166d32f665e89051652249c67a88e1194a29fc66c8ad907ae0adc67048e191c2002c5e0886f19d234344548a4b124124b64b48b8891c333a46868bc1115221bc4704ce987422f02471c8b1115a0bf446a860891c3343459b8d0d116222b44bc89a3161223cc47088e319d2182267ac0f71a1a2f044548905165232f467a8ca5120e29fc6678cd918f62b04438824d15b227b4496800b14962482496ca7f1a1a241446088bf13ee255c4d0899b125a2a2c3898c4d149d33d667a800b0a9e292c5e0886f1a1a22a44bc8c1b08d6248267acd0d178222a44f68b36978332f46668bc119ea1c046434ccd96d233345f78cc714fd33d65e08905165233d42bb851b150a335c56c4cf5997a33d46638cf510f629fc6874cf5997a33346438bc1120a2ca44938919140a33d465e8ccd190e20044828b29124e339465e8ccd18ba321a672cca519ca241c5604cf5950a32ac53f8ca515aa2b6467a851b19af0f5c15b8b1e99eb200465e8c7d19e9315627882e318a9317665e8c5d14b229fa62ec577100232f448c8a0515aa31f467a4ce5997a33346438cb11232329453f8cab0aee339463e8c5c94b322046624ad7959e2b5a5e0ccbd1782221c52c8c8719ae2f044f689051652249c6028a85158e1ffc63d4cd793ae221c65e8801023a032466b8c8d120a2ca445980dd10f6221c65e89051652330453f8cd915b122ce5428ad8991b23dc63d4cc1997a246462f8cc119aa323463f47ff997a221c43d8a59190e24646558a7f18be1ffc45988ad19e61ea46478d1318fe064454780cf142215d451b8b3b0dde0e0c4dc8b2e99e721ec6558a7f1a1d30165e08cbd198e21ec2bb8a7f1a1d2f065e08cbd199a321c4828b29180a33cc5e04c05994a29fc66c811d15b133ce65e8ccd190e21cc08e88f718f6177c683897919df306c1204bc1997a333464389ed1a1a2464502891f178232f46668c87120a2ca44938d0d1232281448f8cef07a22a146558ad914fe329456a86d919e6229465a8abc978331ec5638ccf14fe329456a8873196a2af44d088a513ee23dc005854f0f9e2c545e089371212202c4bc8c0518362a5c17e852d13fd33ce2ef8873103227b468688b1115a33cc4e681d90716182458388d50a5a27e264dcad1166d33be65e8ccd190e32c448c857719de15dc4828b29197a333464388191936247453f8cd91a122b62677cca5120e33bc51f8caf17cd326e65e8ccd190e326c4008c7c993732f467a4ccd99622da464d8ccc99cb32c44068ce519dd323e65e89e1081a2e844a18c7e968f0e0c5a34d0d997a328c4828b29124e34346478d0d197a328c2f58905165232f461f8cd915b130fe61f8aef123d30fe3c28d0d120a2ca44938c3f197a328c48f8a731a2a326466a8361128e25444868c2d192e106461d8a7f194a221c4d58ab518fe2a3443680e516da0ddc0c28a9108c62ce43158a4c9a2b32f44828b29187e246462f8a7f19b22b62686c9051652249c61f8cbd115e22c468689d71a2a2a146558ac714fe31ec5f78ca516d2221c56c86a9023a335c643874f01ba2d4c08d8a15195629fc5f78b69023a321c4eb887116a1345668a89051652249c6448d1b14fd322665e8d0d1a2a1aa4651857713ae30fc48c8c5f194a32244438cd70e9e332466a8cbd110e31fc45788b101ba0b645a981cd15d632fa664cc7b158e23145444d1b997a345c6514d15920a2ca465e8d1514fe336456c4d15997a328c3c28d0d13ae30fc48c8bef18be32945b48cd5110e289463f8ab51a2a321c0648cd71a3631ec5638a89127a332465f8a97048228444364d1b910e32f466a8c7f05b203744f68afd137632fa686ccbd1946343468d8905165223e44934d1b9a1a32f46518d1b120a2ca44938d19100e32f45124d1b98f62b1c4628a88989b0dec6264a25910e3312403c9051652249c68c88870aee32f461f891914fe317c644880719aa31fc6608191049a221c45988b1115a2a3c40e86b316060e0c5e68a251705346665e8ca3187e329453f8d1782e2192c6704d0d920a2ca46868a8515b1344e2dc8943174134366868905165232f46898d1519b22b62689ccbd187e343444385771a1e331453f4d05915e22b46824d15997a328c61f891914fe317c68a8887197a335463f89051652) (ReplayFast.packedGroup 6 0x2fb45028c5712060d9c438893110f6339c4a08cc103f22f9c4ef8913092a28f456389ab152e14b447b4a3d986a25ec573800d159930c62aa8c3716352cf653e8ab5151a2db4539887b19ce280459e8930989f29f455a8a8d16da280452389dd147229cc5f68a0518ae240c4fa8c4d123626b44bc8873189e238c4bf89a7186229f455a8a8d16da277451c8a5f14fa2ad45468b6d13ba313c4718a3914e62c2c66085771402291c5f68a0518ae24c44028a3d114a298c1ab8c7d023a23da51eca7d156a2a345b68a01148e325c4ee8a3914e62fb45028c571206313c47189a712fe313448d887312f226b45858cc10f0a28f401d8bd10c6e002c4f88d1d0a0e298c6908a60986324444538aa5147a190c618803b17762df2690c3571a19313e53e8ab5151a2db464b89dd147229cc5f68c4d123628144fa8c4f147229cc53e8ab5151a2db45008a4717da281462b82371261313e4888a3b151a2db4531894711ae201c47b4a3b92f222a468d8d1c94f7267c53d4d1d93462c2268dc8730016153c5258c1b199311ac4904c9794fa2ad45468b6d13ba28e464b8a5e967b29f455a8a8d16da29b268fc9df09d22c144b78c9e992f29f455a8a8d16da291c4ee8a3914e62fb45028c5713ea325c43d8ce71a3e244459e88a91992298a59eca7d156a2a345b68a01148e277451c8a7317da281462b8903192e27d41d8887b19ce347c488836710e22d34008893717ce277c4988941167a277c4a08a7d156a268c68d89f0967b298c4a38b3d1312262c52088d51a392cf668d89f099932b1c47b88c51511346e4bd8ae7158e16e400684e91969347e53e8ab5151a2db45008a6d1261325e53e8ab5151a2db45008a4713ba28e45398bed140a315c48189f5189a246c64b89111a3e29f455a8a8d16da277451c8a7317da313448d8a0513ea325c488894712f2346c45088a914c6332468e4d1b94fa2ad45468b6d13ba28e45398bed189a246c50289f5192e24444a38979161633043c28d1b14fa2ad45468b6d1402291c51c8a7317da281462b890310e625e459e4d1b94c61a844af8c03103e27b44ca8d1b10e625e453e8ab5151a2db45008a47147229cc5f68a0518ae240c66084fd19ca004449b89f1152a1e4428384e91476298464f85b1189d347e471897f134e229c6144d1d91ee201e0b888c513f134664bc8c071836292c08a8b51197f216c4f84cc993da21cc42082fd11ee302c05f864b158a26c461d4d1b9356327c091801d1929322639c8cfe932b21cc46a82fd111a302c4ca8ac4992f29f455a8a8d16da277451c8a7317da2c2c6608a01148e281462b8931100a15dc64b88e319122294531835718fa047447b4c8994fa2ad45468b6d1402291c4ee8a3914e62fb45028c571206325c47189a712fe313448d8c2990e625e44d6888d147a00ec5dd8b80947b25e46058c1b15e2045451e886113e1307e439897908d61bbc6038c29183d223643989ad05fa22346148c06992f28e45398a7d156a2a345b68a01148e2fb45028c57046e24c259ec9a30ffe33942aa8011175a24dc4e58a7b8a0e27c25a1c35718f92ec63eb8a110aaa2ec45a18a7b1679251e2a28ac6919f26845f9495d92ba233a60fc9ad12f221cc60f4d1586a233f2467c713149d272646789c8987f06dc1078c68995f0d5c1808c689a13236c46c8b2f123b295c5118927159130b62af8c2c939b21cc2ef8cff92f233fc60449b989e20b8c54e8ab51112222c4988c571a262a8c2314c5798ae1fb45224d13940a344c4068b0d156a29fc4438ad49a272ad44408a8718bd323e43f887d18ae240a507ca0f140933ce55a8a43140533065428ac6931b248455f898d0fad22ce1d089a1157d25f6439897d0e72306a602cc0516993236438824d12411ffe4388ce5180b292c4d18c5d80162b6a672c3a11241343e36382030f4531166228153147524be46984b3125d335e20d88630089311615f8c03188a0e6c4a78b9f16092e8e36b80f517462e7c587894f1609313640689dd1331223643982fd11aa307e4518c0a929b253460f4a1d90e6177c36c8a1c988f311c6734ceb9486339a674ca05188e2fb24ccca431615238e51c8bf095af1eb45b24d0d92b630b25e7cafd04662cea51fca2308de2f8445e8aae996b2a140fc8b0512de2a5a673cbed123529662af8c0298af315c5224be7955a24e45a64cc593ba27d44888a05147229cc5f6491198ae24424fdc9dd147132c66708cb1123228144fd8ccd190e33144fd8ccd190e33846588919140a2f9c4fd8ccd190e33841ab8907194629646668c8719c20d5c651891f19a221cc2ef8ce7134625e460d854f13ee229465a8abc94b332944d18cb51a0e2a2c19888a5127e27b44fb4be797ce2b5453f8a59147e241c40788110602328c4d18a491a0e0684198818d127e2a2c45289ed166d33166628ccd19c2247c4608853117e0d5c2f28ca318f622ac6598a8d16da06142318b0d14fe32944398979134632d455e897f114a2f3c6708357194632cc5468b6d030a118c586891f199a32d455e88a51a192f3e648869b13da27dc005854f0f9e2f3458a8bcf15ae24dc47189090d8e27c452d8999138933165f38ad514fe333c63d8589147e331453f48578a9e27b459b4bc18bbe21cc4bc8c070db2183456b49fb95c227ec5e08ae1158e29f44838ce11962))))) (q (q (q (ReplayFast.packedGroup 6 0x22843fb8c45131e26ac4cf8a610e262574480881f102e00e2480c9ed09fa2404587836d1682304464f4c45874221bc68c8c4505fa2ff45a84847983e238a40bc817087126564378ce5132a2ff24ccc6a113312c3e4f0890503f213f44808b0f06da211c4a78b5b13fa2b9c58380b518cd201e454880699132a345b689dd1a562a345b68c4d128e1f9448889dd188e24145008a4718ae240c5f18c4f1912298c4bc87850aee08dc47189a71a461fbc1ab8b0b147229ca3f7c9a7100a34344948a6118ca141c53d811f0c6e2c543f78a31137a23a43808a9a925303244944c89988e268c4bc89ad151a2db453a8a471912276c11b88e312fe22944468b831212202c52188610d3600844f8811504d6253452d8a6492c32a345b689dd1a562a345b6894713ba2f8c3f2860b12221e144b08c4d13ba2804523894718ae240c6238b130ed2238a4b0c96114c52f8e5f184f105c62a7455184631892349c6268b6d151a344c6854be393722a345b68a01148e2f9c5b7cc571261349e6248d27189a2db45468ab5116a22dc4388b6f049a2f525b7cd2709e20b8c54e8aa3189220345858a73147231345b68a8d156a24145b78be3159623646848b7115ed2e8e45488ab17452bde57b8aa09413282456d498789d22aac5618b7d10c612140224c4998922db454684f105c62a7455184631a26342c6938ab5116a22dc4c38871049a2f524c3cc4916da2a3455a84f105c62a745518a5716de2f8c56588d919e634244c38b711a4d261e57b8aa097af25fc453888c97ab18345538451073a292c5488b5110b6242a5d1c87117452dc643883a113da289a5d1cb7b174621745a64bdd80423102685cab51112222c698cc57120529464268011142a288452881251a612e8e4d088ab12fe15540088c3714422c6c3218bf6989331244ee8d2a98cf319c5114c4993ba311c4bc8d2710de28045238be718ae240c53a8ab5183e238c3fb87f5189222a453183a112be2e8c6238c1f11c6257c437885b18d631144cf8a61120a342c6168bdb01dd2e8e5a887d70022306c4be893715d627842ef826115ce29ec53082bf17ba2e8a624cd2713ba28045238be718ae240c53a8ab5188e307c47187f50fee25e4437880714c6257c1d08c29002224dc53d8a61057e2d2257bc27708322bda622c85b074225e443789f11a32045417e8b9c97bb2f745858a3914e52f764d5890507a22f741078a231592249c5338123160d2f7638982bf12be2ad4601824917ba293c4f38cd71586277c3cf8c4512792d264bc87d7183627840088aeb126e26b401d82610e722b9c5d1898b14812e8e389897913e2310c4e0886313be15a44f38ba312b9201e4bc89a3074230a42aa801102ba2eb449b8a1914f6272c56d4c1f90de26b44bf88a7134e307c68c8ce516bb00ec5204d0b950a288c564892711f22b62635c9791216177c6354a35934228d2589c86f162530a643889209487047c4ce8bf696f726844bf88a9185e2afc51086ef181a2dea4b0c96114862c2a589c8a9134222cc672811f0aaa05745d68a1913962b6a693cd271626349c408880d09e20b8c54e8b0b1546118c6148b6d151a344c5868d0b122130a66268d26962731345b689b91519342e11b8a49134e2af267accf506ed242e3068ac29a4f349c5b68a8d13721f946938b6d151a13c41718a9d1546118c6898911156a2204501891b161a29fc56a8237157a2bbc5468ab514ae2dbc5f184f105c62a745518463161a29fc68988d9165e22043f28911100a33cc4858a8d156a295c5b78be309e20b8c54e8aa311b22cbc679851b1a162a3427882e3153a2a8c2318d13134e222c4448c5712062294696800b13da27da685caa11a162c4a485c90b134e222c27882e3153a2a8c2318d131112315c48188b7116a1f944888805114a30a46968c7d08a21794684860d0db22d72485caa1195e31f408e8b1297b709dc20c8b1e977b1b643068aa69853295c5b78be3023a2c4a549cb6d15262b8a693c9dd1a5628045238be718ae24c43f289111402291c5f38c57126227746238a75156a24144818c4f1a4e268c53a8a01148e315c4988903046e238c4bf88a51851349e531823711c6269c3fa8d27188e1fdc28d85710f5201345de8bdb12162e7c5d2897913860d5c6908d0d12a6258c53089ed143a201c4f0873915ce2d246248277107d201e08f850713da269c48283d1100e22845b8811f13da18dc1358b1517aa2f5c5188bf517f61a6c43c8a9b130e17ac13b8419158a0c6c03f85a30bfa24d457a84e496e32dc459a4d279a46349c694880518fa2c2c51c8a729a6300845be4d2f8e0223a2696cb1514622fcc0108bd2946b2b6c5e5c00b0f9e2c545188bf300422f2a67cc87312f21ce467c8a349a5728e452f4c8990e63222694c357161628e45394d278e0204745428a2315b22b22692ca3115352dc64ef84e9160e24f44828b050712288c6858b1316e1201e5fb829914aa2e0c5918bad11aa201c6084d238c1a2732690c6a1147b0d5c601480797f6261c43c4c8995ce24f46444be793ba33a25c1ca211705251e4ee8ce8967b2e64606c8251819325e4a089df127a13a42dc800d1969313e6278a7d156a2a345b68c9713ba28e45398bed140a27d45238c57167a24444a388d717ce22a4531880711ed2f9e5468b6d1402291c4ee8a3914e6) (q (ReplayFast.packedGroup 6 0x256c6164a1f97aa287c5468b6d1402291c5f3881b11c624c462b89dd0f5a27d45b5880f121e2d92471cbd5151a2db44828a01148e251c62b8903100a1f945f3884311ae238c48883670fee1fd43ff8a63076227ec43883a116a2004450a893715d62ab4485898713be24f42dc8a2303f233545668b05036e25bc61d8c6694470f442dc8905144606dc5c389d3174a01642f5836118c62f945f449fb90f6339c4fd8a728fff2f5431c87fe95d30d9c4bf88a7134e21c45748b4d186a190c3eb8991186e3102471ca8d16da2f9c43d8a6d19ce27ec5394bcb94722fc25f3ca8d16da27746958be7151a2db462689dd188e251c3f28bcb122228045238c571206238c5f38bd5151a2db44ee89470fca2f2c4888c4d188e294451d8a6313321fd43fb886f120a28045238c571206210c46b8c4f08de257c1d08cf915ce2d244508c310f0a07e460189ed0abe28746338a3513722d4442d8b4113c209845ad897312ea30ec5298aae968325e460d8b41022a09044c38ac31096277c1958acc986333e457383a1133221bc4828c3112f224143eb8011183624dc4f085df14f629845ae80ef07362e945cf8c63163d30c65a8885b18d630c4077839b177e2e945c94b49874225e44378ce5169200444c68a6091c7307c4714a5389d2294a4dcc9790fae004450a8c1b126e2bac4c389e1109625cc5ad4c319806157c5114b5d985a288a4c6c93714f529465f38a8d16da31344ee8c47128e1f945e5891110de26b45008a4718ae240c3b488e312fe229c1d08a5110ba33945ae898c97272e7c5c9884d8656318a528c3a1114e25fc528884d0c8630c25e5cbd517ce2a345b68c4d13ba311c5008a47128e315c481823711c62f2c53189a70c161fd43fb88051a4626e469581f90f0a15dc4948357161628e453949299332238c4d38a8d16da28045238c57120624a46868c030fe23194530895312c60f34283811f137a269c482870102d2344c5ad8a9715ce24f434d8203160126f647489bd176a2dd414c8a3117ba2fd24dcca8d16da27745008a47128e315c4818bcb14c626e46958a8d16da27746268c471402291c4a38c5712062f2c5318a85134e348c482880514862a345b689dd189a311c4d38d230a3624145ed8a229487344c63e8b0b147229ca4dcc357161628e45394d138e0204746894a23950a288c63388f915b1344e56c8a229797269c4528bcb1a392f565ea8d1316da26e45464d139a26220c4428bd51262315c4ee8ce897ab344c4438bd516da2ad45464a57932e27c24ddc40d05b203740cb89bb154d26de4db8b6697ab27746958bd51a26277452b8a39189e290c5ea8d1313ba295c4428883128e315c4818cf3189e325c5ea887107422f8a64bca63076221c44a08367120a0e845a88011126e2ab448589df192e24f400685b9148207e466a8b05036e25d451f4a418b7221c41d0836716a2004449b8aad09d20ec44858941120a201452081b717420e6c68085eb06c2209c5f44a419446319c56c864b14cd290e5f888851106251c62b8903114e25fc43889dd12820d9c48288050742213400889af126e28845218a611482298c4ad82bf142e0ec44d38b2c942f285c0db89a71a49285e601878507362cbc5d0876b18cd29061b388a710e20e84426815d143226844f689f6935f26bc46a8a409327262c4c98c3497c727b45134a0988ee2822511cac91445295e68989dd10f6339c51c8a72998b21c44558a4116992f565ea8a6d19892f5668989dd10f6339c51c8a7292c30ec406e86410c1a242c068863715222b3c1ce819704c22a9a689cd1317cf26e45468b6d1402291c4988be718ad342e41c8b8899131bbc0868b988fff22a43ff4a099152266c504892099f325f408a8cf9131e2cca689cd13191213c41718a9d1546118c55a8a03161a2bba528c3a114a1344e27882e3153a2a8c2318c891a26342c4288c5712c22f5455a8a0314e6269c6798a5708c62f8c3c28c4f142e2e8c5508a0b134e229c4bf811f1552157414c8a5514422c8c5d683311819282e526895b185a21c44538ce5141634925fdc7bb0e162e6a606c0110a0e21c46068bfb10f22d144c18b990dde234c285884d1736217c464856897ab313c5f184f105c62a745518c8912c2118c6898d0b19e627745b68a5710e20e845ea888115692f5655a88b5116e22e446c8a0317aa2c345b88a7f157a2a846578c3f123a288c6548ac915260e84237800d146a327c2748aab155e20e4628837b15b12a4e5718a9319ea25ec10186b3131e2ec45e68c2911422bea657c4f105c62ad45018a73117222d43c28d0d195e29345de899f19aa33d251aca3f107208b46284caf92be1a84601496189e20b8c54e8aa308c6322468987e5122233cc4ee8d0b14ae20145f181f90f0a15dc4b08ab5116a22dc45c88d914062c3453f8237157a269c67a800d128a292448d8ad5195e270c3808169146a201a657cc7d195e2a844528d2d001627b459b4bbd92362a1c56a4a35934e22946968a350c6e091c22889cb177a141c6338d1f158533d65b68ae319ea2a4a403caa11a42254c4b18b5a92c3220455a4c89951a2db44ee8d2b19122a345b689611402291c626894718ae240c4ee8c4717c6201c53188471332311c43789bf12f224145468b6d14ea1f9c3f2878501ee257c3fa8c0313da157c50e8c67132a) (ReplayFast.packedGroup 6 0x227c4548ca3127620545708b0d19062b1c53f8a33152e08ec6828bc106622d84652888f9522223a506c8af118222b445f887119ca28340088aeb178a15a41c88b4a902b328c5708a2f11ed222e670888b123120464088815034132a66548ca7188d2ace6548ab3188e31d44968a8498b332a46234ae595ca316254dca9b120931fe6548c7e956332a455848f5995223d256ccad916512dde6548b76920f241c54548dd995223725bfcca916fd2e066548b80973b32a45ce4b7999522de23f6c7ed17d52e5e6548b9694fb32a45594abb920e2aea560c9071581249e4938b28956b32a455a4933995224ca40ac919101e204c50748119232204440a8a0e911706dc1078a0e99a32ca456c8c9d152d2896483891f157a2a2c5128cd1194932a65948ca911162b62470c7d311c1222e59489051116230453e88db1536221c4408ca514fe249c5708cde91b72ca4443888b14fa249c5708cb111b6236445b88b511122ca46548ad9165232ec4934889994622a4444824d13da2a3c5ab8a2b193d22265948ca915b12d9e2598b669117222c4448b2917aa29f42378bdf11b2236c66d892691132ca46548ad891172ca44f68ca9116e22d4445888915b222e45e387ad0db21fdc5d2860d16b122e659481a319522b644f68b29124e236c46c88b7116a2a3c64f838b11722d62547c8db11b22a3a5d2cb2914fa2f544938ba511b62364627838b193e314c5904c4f9112222c2288977159e15d46278aff15be2e6a627c9071652313c53e8bd5124e2e942bb846f1406236c46c888b1112221c4408a69157a2a2c5868c6308c61fac5228911154624c43fe8a13193e32544eb89ab1492246c56a83cd0db22c445ef837d0bca23a2515ca2b160532564838b2914fa2f546548ad911b623644938a13193e222c5348a8b18c61fac4448a451262280c55e8b0d08c62a8c6278911192a2c745d287f716422f844e98b2911762ca453e888b18c61fac4448a45126226ac3fb8927163a11bc4cb89b314e22f845c3833115222a5245dca7d110e22044458c630fd6222452289311356292448d8ad50fee1ff44818927163a2e942bb846f117622dc45a8b2117c208ac5c380910c222b3c5ec8a1b08a22cfc46689d5162201d41be88e90bca2a9c5ef4a1394fa2f5459089071652222c5348a8b18c61fac4448a45126232a45d282a518a62b625c3c88b18c61fac4448a45120608ac5d289d3008929a664a8a69192a2ca4444888b14fa1eb45ca857517aa249c654846f11b6236456c8b8719b61b645ef4c3592da08b41528c1694d3313c53482371221261e4c38b2694d32ca453e8c6314fe2c342318aa30fce313c5ea8ca9163a2e94534888b11122b6461a88b9046e1fdc41b8b2117c21f8c628890315a608ac1018a1291732ca453e8bd5124e11bc46d88d919b61b645ef4a518bea121453b4c959652236c46c8927192a13a464f4c95965229f45ea892708de18345ef88db11b21c1c3dc8c94989f2ca46548ad916522f5453e846f189e2f7c4458a5114fe318c3f58889148a24c445c892716422e9446d88d9054a314c1c58c9e989f2ca449388db11b2336a61ac37b1641294653e8bd516422ca453e8b0d08c62a8c5288ad317aa32a456c88b913be249c58e8ba503f211bc46d88d9106a25d45f087d318a6305c4e98c9f06f60e2c5ef8c3518821eb261ac907111622245ca89030aba315c61a8c6294a329f45ea88b908de29445948ca915b2249c46d88d919b5294616c8bde951f14b45474c41854a25141c4897516092fa64d3880a99a72514006896f0d2e334a45ccb29117229f45ea8b1d17c212141d08ca915b22fa42288b86986b2a2c45389a910152f964d48a30970f2ca453e892708de236c46c88b7116a27b466d8b8697d3222c4448acf12ee08ac0224cbb91b6236465d48b99652236c46c8a7d17aa249c64f8ca915b222e45d2888b11122fa459488db11b229f45ea8927193e32a456c8b210f5a2e941528c5297d3240c62b8c6314fe2c342318aa315a62c843e98c52970f2d645ef4a8f93f212044fe48c995ba232459348b9874222e445a888b11122a3c1018b86951f25dc3598203151d318e5028887110232825d2cb2911b62364597892698a720d44b68c5293a72ca465488db11b2279c2428c9f15b225b441a8c16970f2f5458e8a7d142608ac5f04a13917222d45098a8e95db08b44ae4b03934a14444fb4bc397862c0c5768a8e922327cc4884c67940a28545398bec9917322c6434c4795662b1c2374c4d989a27746234a239402291c4818c5713ba33a2459cc8318f6333c53f8ccd13ae24f465289d71166321c08e88f69167230442988a510e222cc504c921141215545d589c4927b22944d0897f10f632c4437892102ba286458489af11e52b2645289a11836153c5844a79920a2c745ea88bf14f12ca64828b2917aa2b2458e4a69910e2b944408c588fdb1f0c572c90715c91fae3f587e70f5a1fb4534498796ce0fe2568cbd90121332e1158c2f024a332a47fcad111fd30e640888151872283a50aca3915462a824fdc2dd0dc601123ffcbdf16ca11bc1bd88f696cb2c945ef890f917a29ba447c88f15852dae1c18bce932326444f849f5847628da598c83b108a2cc2471c87119c922ce43888b2943f1e545cc4bd597aa236c55a8a1e97cf21c41d08b50985b))) (q (ReplayFast.packedGroup 6 0x30764128c1c901320246154b1d963a23dc5f04ac7963a2b1c5f048c191ee11ba479cac708dd2ade4e18ab695570e845554c6b90e631aa68cc86f1a3130164548c0499cb21c46724bd7915227da671c8a519c530be4528c2e994b22946174c8f93e6323a5bdc589170932866508a0498c325e417e8c60921f29f448788f4994729f423789ff158d31ee5708ce7161a2af2570c80d161a2af4585481590d22b0c43b885b102933661718ae2902b345c5ca4b1d963a2f5668b8bd4918b1f3c54f8b269a2f345c462881511ee33645708a7f18f6328c5bd8ca512f228ec5eb88f298f7336453f88c511ee31ec68b8871102a229c460888b19da2a6a63dcd17118a093447b8cd915c231ec53f888b19462dec652897908d624ca68bc8c5102a25fc4608cd914fe345c5e089a7199e328c45588a5156a04343778bbb17a2002c6718b0917020f0c47b8a9a956b336453f8ccf156a2a345e08ca31a2e231447b8ad918f633c448c4ccf918a23dc5704cd9918a23dc56c8ae119b123164628ae1199e31fc6528a7f156a2a345b6818508c62c3263fc8c518fe31ec5d586111a0d308e4128c229757286c5d58837118a31fc63d8ae1199a249c40a88af1162338445388a5190e328c08e8bc114fe2b04655867513d220544d388c518fe31ec4e388c1115a214c4f386d90c1a2f145808331138a2a443158b2c93d30d6c4f4856b13aa3152670c8c518fe31ec67088c515c2330c4f688c518fe31ec40a8ce3127e2ae2661cca31782330c53f49d58c8203744ea4ce190e209346764c7f924e31fc68b8a7f195620544628ae119c2328c4d088a51156230442b8a1110da20544bf89e719222fa408686ef14422cf263fcccf118a2b8463f8a7f194a222c6518b7b915620544d388a712fe21c45bd86ef112a33125bdc8ab102a2dec45388c110a6282244acbd1112a317263fc8c515c2330a436ccad10da31fa667c8c515c223046678a9b10f632c451982fd11e628ec2f58ca29467231457088c1199e2a6c5198979126528ce2f58ca29267205443d8cb112662b245eb88f2999f177c40a887b1962229c499897918361f5c646493390f621bc65848c5958e20544bf88c5126629fc66789d91466320c45588a519e2338c54b800b0a9e0a3c50c86d316ae2054462893314fe27644528ccf19062b1c6788ce314321b4c5198a970dde00ec1c58a3696af2f4443882d5021a32c467e8b5707062eda499c9330db224cc377810d118a20544bf8c83194622ac4528bd1001627b46714933918a2b1c544881512660b8c66e891314662a5c67d89f513fe20f44fe891f0d522464491869b19d1247e5638a8919ba247c5068aef122628cc54b8cfb13ea27fc41e89fd118a330448c88bf13ce219445788ad08a22b3c11d844290cb21942ef8ca5070608ec5e74865847628da45fc8370cea24cc17188c1117e0d6c432856b13fa29bc53888e112462b8c360840d0ace20724fac8d513620d4456286d313e933a63608ce908a2068c47e8a9f1166239c1c58a7699d308ec5e74919923233a45b68185127a2a82459c8af116222ca489ccdd118a2b1c6518cf1127922ce36089d499bb2b1c5448cdd118a320c6518815116620544d088a5123e28345778837158e2a2466086751922279c34d8865152e27f42968912990728bc6414a0d918a2b1c5448a0d13b2342c66e8c829a172b1c678893d902a2294671893f127a2ae465248c5958e2314544494b9296342a661cb0d156a330a63fcc7f17c2238453c4815902a32cc5708ccd190e2894658818d046e20446638a7e99672054658887b123232cc4478c83158e2a2466e88f6996733345128cb3198e321c5468a7f16da317c536818d1021223e4f68ac71512223c6608675102a32c449982e3123e241c4478cc112660b8c46088bf1a0a2c34231818516da28b416c8ae311c229bc5384a2d902a28b2483cabd120e2c345f78bc108c62da44ec8185190e268c55d8b6d11ee20dc08e886506b627f44f4856b07062c5c491800b0f6a29aa516ccb10db228b4640835108a22dac5bf4d05902a29fc5f78b691a0a321a447c88f102a247c42c8b6d030a118c6458b0d14fe2af411b881090b3223c40a891f10b22a3455a88151276268c5468ab5111e2054658887b123223dc642890717de317c4088b691492321a49dc93b1782241c64288f690b3322c5868a7f157a08dc4084ce1996221ec67088591452214c1dd81b716c1223e4f38ac7102a32c448f88af115a223c55e8907144a2c3468b8bc1190624ec4d18cf10c1a0b741988a91127e2b0c4488bf895772aec48f488f902a21645148853031a2d8c6668c8511ed2d863f68b62978332c443d8ce112322fbc62f8b690602321a55cc39d13461b643068ab9178134160c6823710212d2e49b8b4a9a2f32c443d8ce112322fbc62f8b691a2d2d2e3158ac29a2f16246434bc196d62e025e2c8af115a0b7240ac3a1102a2f145e08d17178a2d2c652888b10e234145e28ac7118a2a22682cd0518f52f0656c88f719b229fc4458c7b10e234145e08ca49a0b34143068b61111e0cc25a5c88b11822f0454d8ac7118a2a22506cab5151a2db40c284631619345e5e2881514fe345c493481595c22f1447b8ae1158e23145444c85918222fc6424c35907230d25e2cbc5102a28325e2c8f715c2328c4548a0c902b) (q (ReplayFast.packedGroup 6 0x333c1718a9d1546118c5868ced150a0e2c6708b15158e2f945778b2e99c30f4444d8b0711ca338459d8b09150a156c4148a7714ce246a472ca8511e623945ef487590ea21dc59a4b3b950a23cc59d8ccf05c62a745518463161a33b44f18ad507a227e41e8889b160e338446a835119fa15d41f089b118262a7c49b88d715b927e64fc8845150a2b644b488f7106e2eec3fb8c1918ed278e3d68aef165d2cee4728bde95bb26ac11d8add146e2b0c59d87530a56224c4f14ad5999e0b8c54e8aa308c62c34676891690530f4444d8b0719c2303a47bc80512922a1456c883719da23dc613882891372a1456c83d1090214b444d48e5950a2b641e883d7056e226e44d89f899df269423889f695a32b443d1485f90be065a66bc87312f2348c63585df19de335a546cbed140a2a3463dc9a318862b0c1d88c5a990f268c6434ccd999a2442604c873181121a64348875152921a6525897710cf219c4348b4c97ab001c548855b15820ec45614d0d949a28541808d0c969f2a2454b812313f92f3e1b3887115b22a2454b89fd11822f7c1268bcf14962d42681c86f15b22a5c4608bdf0bbe09346814c7f956223c463f8ca29a632a8c231492791ae27fa649cced0cea324a68fcd1f124d327e64f8926995b32b4493484b9096249a4fcc9f9124d30ee61d8926960f2c1c4934bcf870611445e74c0f936223541a88c0e99cb22a46724cd995622d6c66c4a47849a2482500ca01148e251c6984c7394aa0cc43d1483f8c862fd2458c9ab01ca2c9a3f1c7e312052cbe5f68a05151b323c5464ccd98ae063411b8b2a944f0e845134d2f9002179469747eb8846085c53b4b198a0e047c58c8ca4997f25e443788a913ee002c3e78a4b126e32fc5a648f994de29f2560c885110625da435c86b10ce2e625bbc84f10a22dda5f0c485178128f65868ced01ee29cc55e895d1499343667687851a19256e4ad817b147933b65428ad919da2a14479892707a227e42968b0717c22b0407a88f919c21fac36c8ccf05c62a74666838b16da33844938b2f15821cfc41b88f91546118c4588ccd071633845428927165e20fc5428927165e1b04666838b19c2156c5ec8acf0da631cc56386b5088520fe53b8423158d22c649186a90ad60d6c5dd88b1107e001c5ec8b4f127e1b4c58b8bd518f6177c4728bf88fd7277453189a50fd61f3c49b8ad517762574530823b1696310c6264ad5934a33846668ad48fd7277451c89470fd62f5c4888ce3156a2fc25f0c2b717bd20fe6708a8514ee299e2118ac695ab27745e588a517e62c540058ce2969f2eec5a74ac1958233b456a4d1591423452560c9ed150a23cc5608bdf11f2249c1e88a67107e14b45838be1158e108c59889e717762b82598cb31139e0e2c6668a770ab62b3c36c87a295c322c45428ac70846333c1718a9d1546118c586838b0db229dc2ad800717b22c54567893f0da62d3c57086d9150a2b1c115804495c32b8461788a511a22ffc22188ef18e52d3e66782e3153a2d3c50a88af17e12b061eb82b7107d321e45489f68fd7333c1718a9d1546118c5868a7f101e1faa610c351184123e6542892711f22b62670c927042e06fc5974b4f999e0b8c54e8a1518ce2d3a458cccf05c62a744d289a9142a2fc2457c55b162a2a145f28ac697ab156c58a88a5101533365428ccc9873345c61c4c4d9a2e3132511cd1714452d965b28bd48fff1ffc5ea4c679a2e319a50acd1714292fee68b8bfa928f345c4a34d2d9a2e34b263ccd1718f131c668b8c7098df345c6374b25964a2f525efcbdf17a92a8e68b8aa296fb345c5be4b1b9a2e2c6a5cdcd1717352f4e68b8bd29187345c4614b739a2e2dca538ca7117a925de68b8976972b345c5ca49dd9a2e2772531cd1714c533b65ea8a85113623cc49383d109022c1c5638ced136206fc1a88c2107f2222a676c3d717bd2d3e5398ced169d308646a8c20999b12145634d07871626ac4e649b791aa12cc4db4bab8eaa2d1263fc1bf19f924661d8890a951b33b462d4b6791a626cc5b34b09950a1c2c5634bbb86f62f8255acd17199e0b8c54e8aa308c62c3453f8bef16d223dc11b818d15ad2ee668b8bb8969f2fb462d8a05191d33de0928ac6913322145b18902977321fc43e8bb8912f345c4428883177132664a081b7193131de63b8bd497c32f545428be111e629c2667ca8518b12b8655e8bed140a2b846478ce6966f183404e88a9144e2cdc66788670a9e1f3c5cb893710ee2b0a667c8a9199e2bf444b889919ee2d3a667c4510aea292c44fcd1718f20d9c5a8889f1851312e6258bd4994332844884bc194de29f2499c8c114f92a6e441887d150f2a1c6504ad59086246e597892695c32af45708bed110a220c5028d30941f283c647891b15aa33b644288831a6131a668b88c114fa0b8c54e8aa296df1eb45078b6f191e31a25e1caeb17860de422147eb90261faa445c1bf136226ac11d88c8979f08ec5e74be1950a22f456348f79a2e2a1462c82e3153a30e44f94b6f910a220c5b747eb941e1faa63bc8f318ee2b1a44dc8d714ce249a478ca9718b123d645e88f498af244462b8237031a23c24f7cd17161a29fc65087eb13e6244411b818d13dd26ee10183cd1375340e4f28d029997190c4528cca986f260461b49939136264a615c9a7114e202a56bcb2b15ad) (ReplayFast.packedGroup 6 0x214462b85e517e2285460188211a5d23165858bed140a34ac48880d7165e316c4bc88511a4627c462188c513821e4427488fb13c62f7c62b85e5069e2fc444e86a11429228e5508ccd179526064c088d3114534ae6958c5b165e21bc3d68acd13560e8467c885b05c623c44998c2d15aa1aa464989e719ad30b66168af916a21f5c630852d1945216e67c886f0f5a2494006885b074221bc4bc8c611836177c1ac826112c62b5449180d1043e2d442aa801114362ecc5758b5516a615a446388eb1801216e3eb811517ce2d4442d892318d62b0c56a89df11822b645ef8389196930b60068c53121d2b563548c9304f632b456a4b518a46087c5a84c1394e2217e45e8b1c959b316c5668c5b165e25e41d084e91a322a54130885e959b2cbc4bc87ad074233e468c89e105fa098444189df17a20b8c4928945001a2b34582896f10952f4653e88f1194614b44604a638d52324a441c3a1152a217e31b8a4b159e217c5f34d2b9546316c6958aa113da28743f1ca7b17be333c460496391822b645ef8a970f7227fa4a3c96512c6251a442c97910e6153c6308c1b1946177c15b8ab09a37346c44288830fc5346e650887f10fa1f8a4dfc2b7161133264388cc88fd3214442789a311e232746438cbf0a9e30145cb4acd928a0cac5664b07962a156c52a8ce117021fac5e048c592662ac41eb82b7161229f2677c471118a33ba44dc22b13f533661528cbc92ef179463e482b824a2f024b3c967154220aa595c7ad009e2cac4bb4c0f9782303c2118ca8999f05c43258b0892b7333c4ad4ced96da33b466c4b4391362d0a47dc8fb16d9326664c88e49297252c472484d99da2132620cced1881334e6768cd2997b32f44724c35986a2392470c8e111c9314e62988e492bb2c1c4ae4d1f99da347a690cccf1a412d6e6768b5a98fb226c63e4cd599aa2392412c82501e207f43f449dd982e23925c2cb8511c92be657c8b6c924b2b8c5b6490d999e243244ec89d11c9248e4918b6c97172e2c4724b8997122392527cb07149d2b366768acc8ff72c1c3fd4b0599da2c12542ca85124923a644d88e896772cec13a4d179a2e18ea464c6370ab62a544cb88c8924f0dec4874b4f93d62d3c00e8926943f307450f4b678a662d9a4a3caa1179528062428533118534be44d8d2e96db2db4500894713ba26fc48888711a36298c5e88d1b14c62774609895f185a266452c8a231a36298c4af8c1313ba30b44cc89ed14b231344bc8947137e24444c588a1140221c412685df1a32302c4c7899f158a298467e8ad91a0600744ff4a2397be23043258a2297a32f2c4538bd10aaa0044611893714422aa432188611312291c58d4a2382e22c22616cccf1402251c4df891106ce304c68d8a6310e2277461688e5144628041d88947137e24441b3881b1a36298c43889dd164620bc63b8a3914e6245464c8b65049a2d442aa8011126e2ab411d8b4f0f562d1a616ca61185a33f44608bdf049a2d4400889370c1a2ab253dc8550bd62b62591ca01128e26fc488836707622c8c5f34b1b958e21546254b23933e15540088b23163624dc02a8a7b179226144e4498b9402251c4df891110e227745e8855500222c8c49b898b0762264c4d78989186e2edc58d8bab11ca2c1c5118d1b14c62f444c5881b13ba304c2aa8947137e24444388a011326004449b83b1131228e45398915193226bc5db8843186e33f44f68bcf11822bb45384bab94c2267c3d580551755262e00889370fae304c68d8a6312be28044a389bf122221c44ee8c4d133225e452c8c1b14f6177c5308bdf19fa23025e8ca01128e26fc488887112422d3423586ef06ce216c62689ad12f2306c603811517a2262c4f84d1b9402251c4df891110e222a44d18c05189a25e451d8d1a980b22a44388367132630145a686390aaa26bc5db49bf93ba26fc5e5897f14da21cc4d68a0112f22b746678a0113ba26fc5e58a6d12f221cc40c8701023a26444d389791632329445289a712f221cc43d85df1592306c47f8615139532964608bde9323298c51c8a73122a256c5308a7b022a306c2ef899095bb2b7453188a5194a307460d803b173132964d38ca495bb226c43d8c13144627744028b43161628e45394ca5822a15744f88861194926fe4df8947199929b651189dd14da339c51c8a72948f09344bf88a7134e291c55f85550fae190c5cc88d31635304e4ee8d2a932323045ef4cfd82e2192c67e4a57931e295a4c4c98913212c2658488f299fb2c1c4ae837b105a2e3a4fccba70a62237a52ccccf14b1300e6678c0312c6278c5ef8277083230ea511c7ad14452b565ef89e3952e23ca47acced159a2c144b78c3a91f3239447c8c5311e92dee47287fd0ed625045bd48778d6e243a533ccf915a5246e4bc8ca905fa21cc43d8b2f1346306c08a86150a9e29ec4f689cb17f120a6414854f18c22e72414c9a3105225e45978a7b10f62b6c4e5861518c22e72414c11518c22e72614cb2f134625e4439887b147622a468dcd1b15b62eb46148b4d18db11ac42d8c6c975b15540088bad126e29ec4e54cb5928a32d2497c9b30a6624ba584ca8919d7249c4fe482b905633aa5f2c87f10fa2e52670c9b1037e2c9a542c72f11c933b60fc88e4999f1e144724b3b8c422392583c0f711c9226e2bb88e591ca0f4444d8b071676)))) (q (q (ReplayFast.packedGroup 6 0x21ee5b48bef14fe2c342318a9d154520365b4880d13b22c34231887b161a118c5518a9d05c62ac4586846315462a741718bc114fa316440c8ae517e2268c54e82e3178231643d6822b140a23c42748be1193a27ec56788c897e32b045f888f10f722c241eb8c6890f7243c1718a9d1545203653f8bee97e3268c2748c9d119128161528a9d05c6314c4994b3590ea2dcc5bc886312f22cd2639c6ef0a1631ca5f6cbe915e72bcc4fd4c7398e6202a539ca73165f2cbc5f68851140a2fc4406887b180a244462b8ce7114a230453e897705c6245c54e8d3099cf2fc44d18b2f0f5a21ec5f68a05180a24445248ce712f224544068d1d151a27c44ef87910e022a141a7893311f534c66988b0c950b2fc44d18b2f0f5a21ec5f68a05180a24445248ce710e625e448a85e5150a27b44f08c9a9a3b2fc44d18b2f0f5a21ec5f68a05180a24445248ce710e625e4406811504d628644fb8d1d19a231844be8c1b195227841718925128a25bc34b87f7160930165f88b2f180a2b6c5978bf11152268c4bc886f169a31b44904c05980a316a56dcb2f17e222a44d1815d1432347456d882918b625e45d6482997e23014597487b901a21ec41488c117bd20a65978bf1134620a465f8c0518b521ee5f68a05122221ec62d8bf11346203469188c117bd21ee59787ad17e2268c43d8a4919cd20a64068bf1161733c456c480d965e1eb45f68a05101a24445858bf10fee268c691882912ee2f7c4a48bed140a2034488882912ee2cbc3d68b0b15a60b8c3fb8bf11346348c4bc887318c2306c4f0826108d631ec31b826b159e2e745ef884311e61fa449c8a010f4531ee5858bed140a20344888b2f0f5a1fdc4bc887318362784630882912ee2b4c1718cf9124a2fc44d18d230fea31ec54a88771a3d252608a8a95164a22f4537482996162fb4502880d165e2fc44d1885118ae2b4c1718a9d1546118c5868917114a20a4696800b1a392c2e5f68a05101a244459787ad17e2339c4d18a489853278c42583c317bd20365f8880d1852339a592cbdf164a314c4f1480d97e22cbc4068c05161521de42187e997be278c2968b0895a72fc45978c5915a61fa443b87ad12da243a569cbf117da268c5698a7d140a2cbc3d689490fca214448887fd0fee1fd462b8a49122a339c44288a5106e047463e891b122e31d45598b0d184e118c1fb8aa3109a299a442cbf117da268c59787ad140a24445248ce7110a347448d4ad3965e1eb43fb8bed140a2b4c4888bf113462cbc3d68a7d1492245467385e51562273411d88f913c52b4e62c8bf1165e1eb43f4887712da243a4dfc3d7137d2fc65f88bed140a2b4c4888b2f153a0b8c5e0822b121e29f444189e3090a13a45bd8a9d05c6243c53e8bc11106278c62c8cfb11152dee5bd8ce713f60cc45488a94911713a44d58485165e08ac4fd8acf119123765ec87eb11162372441cb2f0f5a0a9454e82e314fa314c4604d19890a13a40224ad397e22a74171890f15a62cbc54e82e314fa1eb415289790742230462989e3135613a468c826111052b4e5978c5b06ce2f9c55680110c1a24dc5694a9592f226ac2748a9495a72cbc54e82e31562316c53e87ad07622b0c36384e915a6334c4f14b7b95622dec3d6496d92da33625f8cbf11a562fb45028b2f15d22fb45028d2b191a24444d38d231006316a574cbdf15d2316c552891112ee297c53d8a1497e334ac5f68a05165e1eb45f889a7191a24446918a4919cd323659789a7049a229c4388c8d157e15540088861184624dc4c48a4692ef2cbc3d6880516f61c044bb891497e32fc46958ae916162cbc3d6880517da28145418d2b15d2316c5528b2e950724442f2870118fa297c5418a14954b229c43989a712f22a94430885d18652ba659787ad17da281443d8ce716f62ba44884bf19a562fc462d8873165e1eb455882e30fee269c4bc87f519f2249465a855d162a306c630863713c2310c4ef84e911e932d65188c4a91eb347c42188f497e32fb45028b2f15d22fb45028911165e1eb443d8ce7134e2922401cb2f0f5a21ec67389a714912a0e66788c09a5734ac541880317e22cbc695880315061eb43fb86c709d2277c59787ad196a30d447889e305c62f7c6208924996b1b1c27489df10f6339c59787ad16ca1dac4878c7705c632d25f8cbf1142a2cbc3d687f713be21ec673894119322ac417186c7124a16e4582897516c924e64ef84e90d8e32d2401cb2f1a56200c556c367155a24e45f3480395462fb4502891110062a846668bca996b32d44924a83965e34ac5518a8315422f2c36c8bed140a246431b81151496227c6664a839a562fb4502880312222cbc1b38be7002224dc48c4803965e1eb4695887b19ce2504401830115062e140b488e890bf2b6454b8c3510be29c2695cbed140a34ac5518c0316162fb45028d2b1222243406b8d2f165e1eb43fb899f0ffa270c62d8aa31a422d0c4a9895712a2251c4eb81691a4623146768637159e343a601caa1199a2f2a486cd2b1546118c586890d122d267e5f68a05161634ac488890d17e22a8c2318a1512b629344cf8c5b18062fb45028d2b18b62cbc42884851a0e312c62b8bf114f62852601cd2318062f7c45189e2921b2fb45028ccc9147251c5f68a051222228c1ab890d003a2c22601cbed140a34ac4888b0b165e) (q (ReplayFast.packedGroup 6 0x33341bd8a8714c625844914b8f905a2e3a61dc64b1875204e6438a14930f27b44c388411026269c34d89a9114e30ac58a8a2115e218dc0088866934f2a5c67b8841114e269c6158b1514422bc431b801110cf219c61e8b72996f08ec65b48139546118c4098b0d152e321c4c3884117da29fc3f68b43133a2932409c9871082204c5f649118fda2a8c2318911150e2a6c44c4813990e1a6c4d487ed154628e45508463161a29fc4098a4d1002047438089a9163a23041e78bdf071629442ad8b1517e92d0e3f68aa314722a8453f88131002047456c480190022d0c5078a49060223a461c4a739492283a526caa314722a842318813149a29cc4ad8a0e930f2a8c2318987152e2c3455e88f1158e1eb4152882f134e049441f8ad913be18343638b25188224924c3c987135224bc34d89a9136613a441f8cb8925f2ddc5bc8b15125e28c44614cb9973604541fc8cb8907f20fc1158af299730ec465c4c3b82e230ea4c3caa308c62c3455e4cb9935613a434d8cb89367234c4d989ab09d214cc4c34c87990e2c0c6688cad18512c0e6438a9716062fec5f6899b18e60dec56c4c73990e23c24cdc9c71546118c51e899b18e621c64388a26990f27b464348698ed221a2643cbfb190e2fec58184e917da2cd44f38aa308c626945438ccc990f22a464349a5934a225c63c8007022a153c5938bf91122295a59ac9a518e5261e259898698e7271c5518463147a31cc5438ccc98e731e423b854f17f12fb65518463161a2bba434c6c31871321e4d28c8709d2002c3e7893710d12c0e5818bed19a230a41eb82b718752fb64208bed13ce22945f48b150016338a5f6cb0317f621044d088a50fce2a5c4bf88ab11e223845638925024a202c363855d162a2bc45f68c7310d618dc59a4b0397f6210458184c708e22a7444b8b809607269445287e716052a764528b0290f72a7443d48139026346a539ca73153a343251eca3d165d319e54e8c66942b2a7450a8a72924b24cc4924aa3953a2a8a55ecabd165d248e4998922987330e44098ad6949b29345394c259026309260ac81318292bbe5778b2e90832a745978aa308c62c3455e4c2993c630a45ef8841060a327a479c8f317bd2f4e5e9800a96071a6c4bf89a511562fa4274855d162a2bc45f6863700162cd4581886b11aa29f446989a7173604946394a7d8aba2fa4092869b18962b1c4ff87b9152d2fee5fd8a7d193a29dc4f38d17105e0dec274889b134a22c244dcb1d0482226a68bc9a51a2e26945b384e91161345e12083f909d22c9c4d98d17045627ea53bca9711e20dec56c49bb953a2cbc5518463137522c65cd88b10ab62c9c53b89b108462e72458cb67173608ac56789fa993b33441bd8c9c936b26d44584bf3964e29dc4d889b3173a108c5e94c9d91e2327463b4a7d97f6279c53e88a513422fcc58a89ed1055287e2858a1e97f72a745978aa308c62fec4718ce5161a2bba471ca9d165e2a8c23189bb153a2fec551846311c62fec4f68b0891c72a1c6664ce5953a2a8c2318ce51152238c0ae8a1913da2cbc4e3892b08ee28f2672cb77149633924ddcb0d15dd2c2654e8b2f138e2a8c23189a3147a11dc5fc8477161224cc0058acf0a9e298c49183cd01a226ec5b38d1917a52c2658482c90f9e25ac2a7800b16ce2d145e94b09952e2b624ddc93301a2278c4788cad11c22f7c4dd8924968b17d402a8b44906f20dc5c448f1952e31da5fdca7d13da26844528ce30016153c58a88cf17f62a5c4058ac69057002c6714a7d953a2cbc5518463161a2af2409ca9d102530e661c8a9d953a24ce171893314fa20ac478852d09022c22415c82b156224cc4df8a7c90572cbc415880f047620d455e89d913da26945f08ca90ab62f6456786d30db21e8c1308a36906b1b645f08835047627944f58bc1121e27b43fb8933124e32f44ac897116be31fc0488acf17b2303a63fc7a30a16098463f4835921e27b411d8be10db224cc41a8c711656001c607cc0f14ed20d65f08927106a1fec4a9895713ba32a44e78ad0905724cc6678a7c901f203c36c882b13da2dbc4d4838b160e32a45e0855b159e2fd4468804496df23c453e8933090214b45844b079056203c4d48b06901f24cc55889bf14f91f9e63c854f13ed2c1e1c58b0699532f0453b8b27084626c465448e9886223a266ac1b719a928e651c8a729027204c55184629027204c5868a7e9027204c3f3880f16dd1fb646b87ec987330e44f9480b9016232c5fb4b79909e21445bc48d796d2235c1718a9d10f5235e46b8c5913fe2064572880d17e22da45f78a7f13b233c4478852d1265235e5b48bef17e229fc4ec881915ca203467888f118b22a2446b89fd090224ca678cc5919e226945f0838b162e32a44d88ce119de34541fc4b17934a2c5c3e7893f153e2c9c3f589b316f92fc65f88a9d05c63164406881915ca2a9c65483830db21834560891915220e7457e8cfb17a12b065f88a9d05c6316455389ff101a183436c881915ca32a41c18ac108a224cc57e852d19f623c2553c80d10322b94553881915ca20345f88a9d05c6316454488d713fa0d4446a884113ca246408a812318fd2a9e560863708a20d4436c860d154e224c5614bf196d22fc453f8bee97e32c34551846290f72a8c2318b0d14fe2fba406c80d10f60b8c558885518b1) (ReplayFast.packedGroup 5 0x32b44e7852d19d6249449188f319c62b1c67b86c7079a10345e187ce963b2c7458a800b19c52c764058b1c96172c2c4608bde99d733ac5444871954621c450a8aa308c62c3455e89ed114a34b2438ca3910822a844f6887114e226844528ce300162c544058a6e90e321c425988d3004222f445289a10fce22ac4bf8be90aba0a6458a8a55183a26dc4358ba9175e286c31b800b06622e645ce8b9515022ffc108810d10ea23bc47685690f3e29744e84d2d934234b4415498793da2fb43f68aa3130e321c51c8aa112be29fc54b8aef19b20dec56c4cd98ff6336461c4aef91e229fe3f68aa308c62c3453f8c8715de28e4550898712ce2e9c4d5886914e52e9e3f68aa3130e321c51c8aa112be2e9c5518987190e28e4550896709d226ac4d98a71104621544fc4823904620144af895d149e29bc3fa8485105a030c3c4883710752e9e61c87fb136629c45d38531199e237a434c8691546118c5868a7f0fe60dec41888330ff21fcc418895f104620144a587f5171621a43fa883313ce26ac55184630742296415f80c3184a20240a28b91109a2adc4924a5987421fd4419883113ce13a44d5895f14b22fcc59987ff124a32dc5ad8bd913c234423fccc3902621fe44f383a116761a8450789b5124a33544a185b916b52cee4f384e91356257c52c8b3b10922b643ff8a8913fa2c743f588c911ba0fe4525826b102a2f9a4dac4e9136a080c56847f39356257c55184630ff6238461c87f3124a252c5088b3294e71fb44888a73031a30e2539c911103629ca416ca5916ca31dc4168b8d182a25544ac8845164e27fc61083f895df2a8c2318b0d15de261c3d68c3b12e226ec4c387ad187620144098aa3190e259c4a58463138e279c27489ab10a2213c5568b7716f22e5c5678bd9022a27ec5938863132e2ce24e3c7ad09d226ac4e38a3d11c22844283892512f62ce24b8ca9719b20dec56c4cd991c2336449289711532212a61dc8f11376204c2748c3b11822aac538483b904620144fc8b8f149e20ec3c48b889877192c0b88b8e937730ec4dd4855999e26cc5384c3b902630ec3d6898710262a8c6438967100a118c42a894b09d22fcc4f78ac290ab2a8c2318813130e208c64389670f5a31dc42a8b65047620b44b089ab12be271c4fc895d147a305466687f50a0e2e2c543890b12b22f541358a01164d30ee54b8c3b15b127be5518463076227ba5f9c4e9135618dc08a826b17b228444f38bf2942309ac5ec8115142213a441c87f712be271c5278a3d0f12294452c8c4b126623945b68c1718a225645038ae29037206c11b8ca092c32a8c231864b02e217ac6678bdf171e))) (q (ReplayFast.packedGroup 4 0x21fc43e8a1512062ee45b18c39046e2ee261cc18d187128565dc8a15130e33e449289a31a461eb45b2898710e613a454a8cff0c6e09ac2358261159e28043d14b6596ca30d447089e306f6217a5b2cb6519a623c25dcc98710fa21fc5dc8aa3135a2852551caa308c62c3455e4bb997ca2ee45b9855d1082319c4d088a5104a202c5be4c67930e319c64749ad930e26b44d088a512fe21cc4698a310aba307450f8b990dde332a469c8d3134222943d68a6f17a629c41528ac718a622ac58589f6958f22945638b9b0d3615744674ac7952e2b1a5bec987135a21cc452898116f9234e4c389ad10e625fc45288d30042233c2ae8c1d173121f643e8986935b26b44c3487f90fe261e4c38bed12ca1fb44888c390ff608b45a78c1292232fb46098987186a2d3a609c7ed130e2fb44b28c1312222a8c51c8aa113da261c5f689eb186a23046568b3716c9304e61c8c130ff5244648887ad17da261c61a88c10a5a12045c74c1397da261c03e822d118124464888bed0fda063411b8c38918323046094bed930e2fb405f8ad919d700740918cea969f261c5a78c7697db2fb44388841142a27b458e48ab914a22ac4bf87ad12da334c4f38925119e080c2ae8c1d105e3224665482f905e2e6a58ec9a1114a2c744c389eb0d6e314c24088e114c6) (q (ReplayFast.packedGroup 1 0x302411d89ab126e310a4f6ca15130e27b453d8a1d11e51f8e3f18a15930e28546378be518ce1f5c4bc8873180e21fc4548cc890ff21fc43d8b6890ff) (ReplayFast.packedGroup 0 0x28544f68ceb152e1f8c4c385df12f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002200040040050200010200040440040021040401000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002200040040050200010200040440040021040401000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j22.mpr trivial)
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
  exact peel_all [9,34,48,58,66,72,77,90,102,106,114,129,136,153,160,162,174,186,201,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b24,b29,b33,b36,b38,b45,b51,b53,b57,b64,b68,b76,b80,b81,b87,b93,b100,b102,b117,b120,b121]) rfl
