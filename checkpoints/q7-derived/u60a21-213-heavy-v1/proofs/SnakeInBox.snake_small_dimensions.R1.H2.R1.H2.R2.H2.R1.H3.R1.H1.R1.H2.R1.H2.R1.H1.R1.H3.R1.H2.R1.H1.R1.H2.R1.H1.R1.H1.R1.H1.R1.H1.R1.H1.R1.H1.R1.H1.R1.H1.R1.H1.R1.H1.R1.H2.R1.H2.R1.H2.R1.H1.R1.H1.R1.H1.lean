import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1109271653573455062323789299776)) (leaf 4587989)) (.fork (leaf 92918464454791) (leaf 4456873))) (.fork (.fork (leaf 25840603766799) (leaf 4260225)) (.fork (leaf 48856629288) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 56515293)) (leaf 4596271)) (.fork (leaf 693292364427837485998026178580) (leaf 54893079))) (.fork (.fork (leaf 58384741) (leaf 43085619283)) (.fork (leaf 114912724033613) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 53762445)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 4243795) (leaf 4334095))) (.fork (.fork (leaf 4407727) (leaf 172)) (.fork (leaf 52883652708) (leaf 51133264076869)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 140204577906811)) (leaf 470758843163)) (.fork (leaf 4506031) (leaf 136905775440055))) (.fork (.fork (leaf 31339772813353) (leaf 54483429)) (.fork (leaf 52229017165851) (leaf 1178586625400023222798062420060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 35736342732825)) (leaf 4276521)) (.fork (leaf 4391295) (leaf 58384657))) (.fork (.fork (leaf 54696447) (leaf 69826975162423)) (.fork (leaf 138003407855771) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 33538661785629)) (leaf 671)) (.fork (leaf 4325697) (leaf 123709890863261))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 48932092846103)) (.fork (leaf 4227353) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 58384705)) (leaf 56628003282983)) (.fork (leaf 4571549) (leaf 4473271))) (.fork (.fork (leaf 106115288719541) (leaf 467805692693)) (.fork (leaf 792339658304644129070137081888) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407803)) (.fork (leaf 70926621089897) (leaf 4292929))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 134702322573365)) (.fork (leaf 53332690001951) (leaf 70927023808609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 65427854876743)) (leaf 4530727)) (.fork (leaf 4227437) (leaf 62129856700463))) (.fork (.fork (leaf 99509627953203) (leaf 476799378221)) (.fork (leaf 140204713140347) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 1262776220732490710621275799678)) (leaf 18144022437905)) (.fork (leaf 4588017) (leaf 124808731320451))) (.fork (.fork (leaf 55531042021381) (leaf 46732801155093)) (.fork (leaf 5014110) (leaf 118209782145159))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 464584073995)) (leaf 70927023743073)) (.fork (leaf 70926889607261) (leaf 54319569))) (.fork (.fork (leaf 54352341) (leaf 69825498701855)) (.fork (leaf 4538783) (leaf 4358523)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 125909315919971)) (.fork (leaf 132505178595533) (leaf 455858856691))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4407751)) (.fork (leaf 58384717) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 443777786579)) (leaf 4210999)) (.fork (leaf 1168683104938148213610415063128) (leaf 24740957921293))) (.fork (.fork (leaf 51809779796) (leaf 132507191861423)) (.fork (leaf 458812007165) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 62129722695761)) (leaf 34637770743823)) (.fork (leaf 52212482138) (leaf 136905775325399))) (.fork (.fork (leaf 4440533) (leaf 18143888236557)) (.fork (leaf 4506061) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4489631)) (leaf 1109271653573455062324326301760)) (.fork (leaf 69823216672815) (leaf 139104933028021))) (.fork (.fork (leaf 4440523) (leaf 96217938927759)) (.fork (leaf 55401045) (leaf 131403384938543)))) (.fork (.fork (.fork (leaf 4571533) (leaf 41877512257)) (.fork (leaf 861672762837928402911926845516) (leaf 100615985504407))) (.fork (.fork (leaf 4276503) (leaf 4243813)) (.fork (leaf 123710025179351) (leaf 131405666967751))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 58384737)) (leaf 35737953542169)) (.fork (leaf 822053845287203943693542834188) (leaf 470624609051))) (.fork (.fork (leaf 123710025097375) (leaf 54335955)) (.fork (leaf 4424105) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 732911281978543932467369508872)) (leaf 4391261)) (.fork (leaf 641) (leaf 226))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 68725987057741)) (.fork (leaf 68726792233005) (leaf 61027123585067))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 53332555702301)) (leaf 58383297)) (.fork (leaf 44) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 4309357) (leaf 61029808365607)) (.fork (leaf 35737953558581) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 58384767)) (leaf 69826438291503)) (.fork (leaf 69826572574823) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4424177) (leaf 478410187567)) (.fork (leaf 46732801122309) (leaf 136903762043093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1010224360840251973481320742936)) (leaf 51944013910)) (.fork (leaf 647) (leaf 51272843340))) (.fork (.fork (leaf 58384681) (leaf 38655893521)) (.fork (leaf 105015105871919) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4243805)) (leaf 74225826193411)) (.fork (leaf 4588027) (leaf 4538781))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 66528306044981)) (.fork (leaf 645) (leaf 127008827564131))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 135805726941411)) (leaf 4596271)) (.fork (leaf 68727060930605) (leaf 4538761))) (.fork (.fork (leaf 53926305) (leaf 460288582399)) (.fork (leaf 72019286728707) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 1119161876109595754168954421316)) (.fork (leaf 112711552868493) (leaf 132506252353741))) (.fork (.fork (leaf 130303739125805) (leaf 91818415939715)) (.fork (leaf 35736342749201) (leaf 4571575))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4440501)) (leaf 45631544647683)) (.fork (leaf 70927023349823) (leaf 4342033))) (.fork (.fork (leaf 4243787) (leaf 55827081)) (.fork (leaf 4506001) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 458677773053)) (leaf 85218258313243)) (.fork (leaf 4374813) (leaf 116008879808643))) (.fork (.fork (leaf 40132468775) (leaf 132505178579089)) (.fork (leaf 99517413531813) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 125909316690019)) (leaf 101717107974313)) (.fork (leaf 1079557465668652625655670014100) (leaf 4358527))) (.fork (.fork (leaf 140204578889951) (leaf 53002939)) (.fork (leaf 132507057627309) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 732911280207620468745741565960)) (.fork (leaf 58399683) (leaf 66524816023605))) (.fork (.fork (leaf 4374801) (leaf 44025258081)) (.fork (leaf 124808194449539) (leaf 53331750395921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 693292363247137775041065943048)) (leaf 4342043)) (.fork (leaf 464852542219) (leaf 84122371432583))) (.fork (.fork (leaf 42145980485) (leaf 48185458718)) (.fork (leaf 35738356211759) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4407779)) (leaf 123710025162911)) (.fork (leaf 437334549187) (leaf 4292961))) (.fork (.fork (leaf 118208171532423) (leaf 4227345)) (.fork (leaf 4407731) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 51129505521691)) (leaf 4456953)) (.fork (leaf 4235779) (leaf 99513654517813))) (.fork (.fork (leaf 48453926946) (leaf 66528440164439)) (.fork (leaf 615) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 122606218076311)) (.fork (leaf 83022322917507) (leaf 92919001391241))) (.fork (.fork (leaf 42334217707533) (leaf 95110776053773)) (.fork (leaf 87420906365063) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 55040553)) (leaf 62129454227497)) (.fork (leaf 121510062301325) (leaf 70925010083873))) (.fork (.fork (leaf 42817151055) (leaf 56351433)) (.fork (leaf 935920755438411884356153589818) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 140200551833759)) (leaf 452368769771)) (.fork (leaf 53823291506) (leaf 4211027))) (.fork (.fork (leaf 4571561) (leaf 140202699579551)) (.fork (leaf 822053845287203943693542785036) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 69827109511223)) (leaf 931005867666333555936184696888)) (.fork (leaf 1049843277800734667185862017064) (leaf 57252663))) (.fork (.fork (leaf 119311441764505) (leaf 68727732084845)) (.fork (leaf 455456154355) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4555257)) (leaf 4358451)) (.fork (leaf 76425118900227) (leaf 96210421899279))) (.fork (.fork (leaf 53565813) (leaf 931005867666333557036501631032)) (.fork (leaf 1015176725534081272640691126410) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 86322064891931)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4473239) (leaf 4243757))) (.fork (.fork (leaf 4358521) (leaf 472369652513)) (.fork (leaf 121506572230797) (leaf 99517816152117)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 53975463)) (leaf 1143928535577245169356555534414)) (.fork (leaf 123709085556881) (leaf 53328528793617))) (.fork (.fork (leaf 136905372803241) (leaf 66528037642343)) (.fork (leaf 457066963705) (leaf 4211019))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 1158785629363652716749034913876)) (leaf 861672762837928402911926845468)) (.fork (leaf 4374789) (leaf 4260153))) (.fork (.fork (leaf 4407775) (leaf 62129722466349)) (.fork (leaf 732911281978543928618877485064) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 4276485) (leaf 119311307415701)) (.fork (leaf 136901614297269) (leaf 54712833))) (.fork (.fork (leaf 4276601) (leaf 39192829977)) (.fork (leaf 139103322218701) (leaf 136904835915945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 134705544192197)) (leaf 4325661)) (.fork (leaf 673482905652448238364382035976) (leaf 139104127590573))) (.fork (.fork (leaf 107213323526147) (leaf 70927023808625)) (.fork (leaf 4555201) (leaf 135804653068487)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 85218258296859)) (leaf 4210991)) (.fork (leaf 136904298930329) (leaf 50467438656))) (.fork (.fork (leaf 4538769) (leaf 4358465)) (.fork (leaf 54303183) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 47380054034)) (leaf 136905372803301)) (.fork (leaf 51132995575877) (leaf 125906229502117))) (.fork (.fork (leaf 100616656707719) (leaf 65424633258007)) (.fork (leaf 51129237069845) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 601) (leaf 4522465)) (.fork (leaf 4473335) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 120407060602907) (leaf 106115288703145)) (.fork (leaf 95111849811981) (leaf 140200686117047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 58039191)) (leaf 822024830477183337389646970892)) (.fork (leaf 140203907735727) (leaf 41743278143))) (.fork (.fork (leaf 55450203) (leaf 1109271653573446052925511303232)) (.fork (leaf 871577492225609516479488393248) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 56924943)) (leaf 1084509830362490931463398277174)) (.fork (leaf 95117218521101) (leaf 62129722662957))) (.fork (.fork (leaf 66527500754985) (leaf 4571545)) (.fork (leaf 827006209981051255601953816590) (leaf 121510330671253))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 99517815234611)) (leaf 55056939)) (.fork (leaf 136905775308983) (leaf 4440499))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 124805778268291)) (.fork (leaf 4522421) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 35736342700049)) (.fork (leaf 101716972740661) (leaf 4260151))) (.fork (.fork (leaf 4473317) (leaf 4424081)) (.fork (leaf 56171187) (leaf 861672762837914890463374573596))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 68727732084829)) (leaf 439079592649)) (.fork (leaf 123709622509781) (leaf 136904298930389))) (.fork (.fork (leaf 470893077275) (leaf 62128917192781)) (.fork (leaf 130) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 7129)) (leaf 4358453)) (.fork (leaf 123709890896077) (leaf 95115071168557))) (.fork (.fork (leaf 4571585) (leaf 18144022454295)) (.fork (leaf 139100905971885) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1168690358751333829216279134296)) (leaf 66526426882133)) (.fork (leaf 95115071037453) (leaf 56335047))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 117110136316053)) (.fork (leaf 68727329169461) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 87421577486363)) (.fork (leaf 105015642808479) (leaf 53689057392))) (.fork (.fork (leaf 123709622493337) (leaf 66526963769431)) (.fork (leaf 48934106603603) (leaf 4292973))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 4366867)) (leaf 454248047345)) (.fork (leaf 136905641205941) (leaf 4440469))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 52228882915351)) (.fork (leaf 70926889525345) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 138003542139035)) (leaf 846815668756404478836625424406)) (.fork (leaf 70927023825015) (leaf 4342021))) (.fork (.fork (leaf 4489613) (leaf 757673105447744466510940487698)) (.fork (leaf 53778831) (leaf 4227369))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 437468783299)) (leaf 56892171)) (.fork (leaf 4325729) (leaf 29140078338053))) (.fork (.fork (leaf 99513654485029) (leaf 681)) (.fork (leaf 4210967) (leaf 57072417)))) (.fork (.fork (.fork (leaf 673) (leaf 55433817)) (.fork (leaf 4211023) (leaf 4391293))) (.fork (.fork (leaf 4292909) (leaf 466194883345)) (.fork (leaf 57088803) (leaf 4374841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 121510330736797)) (leaf 4260161)) (.fork (leaf 100617059377319) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4227393) (leaf 85221614641283)) (.fork (leaf 4325725) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 871577492225609516479219892256)) (leaf 136901614280857)) (.fork (leaf 464449839883) (leaf 134702322327605))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 1158778375661147563935220793428)) (.fork (leaf 4301323) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 137997098901595)) (leaf 111610833232003)) (.fork (leaf 139103322218653) (leaf 54628696190))) (.fork (.fork (leaf 70927023808577) (leaf 121510062301381)) (.fork (leaf 56531679) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 4301323)) (.fork (leaf 140204578824383) (leaf 56695539))) (.fork (.fork (leaf 4489697) (leaf 112711552966797)) (.fork (leaf 134705812644067) (leaf 140204578889967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 66524279119897)) (leaf 461765157637)) (.fork (leaf 48051224604) (leaf 53328528777233))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 1247920940039705221737177612408)) (.fork (leaf 1059748007188411278803332268172) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 95115071037483)) (leaf 4260129)) (.fork (leaf 68727597867061) (leaf 96216999387271))) (.fork (.fork (leaf 53332690051161) (leaf 70922862583841)) (.fork (leaf 99509627953173) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 132507057823917)) (leaf 250)) (.fork (leaf 96214716899371) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4342099) (leaf 4235779)) (.fork (leaf 139103053652125) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 1064700371882249584611865968782)) (.fork (leaf 56908557) (leaf 53332555735117))) (.fork (.fork (leaf 623) (leaf 64327672045637)) (.fork (leaf 58006419) (leaf 4522395))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 64328745918563)) (leaf 69827243532351)) (.fork (leaf 53330676293661) (leaf 58384765))) (.fork (.fork (leaf 53332690051105) (leaf 4243739)) (.fork (leaf 55073325) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4260113)) (leaf 61029942616163)) (.fork (leaf 66527500738601) (leaf 132506252353681))) (.fork (.fork (leaf 122) (leaf 66524279119913)) (.fork (leaf 4309361) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 4440525)) (leaf 445254361817)) (.fork (leaf 1247920940039705221736103870584) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 742796666782183246296282071052)) (.fork (leaf 100615985488007) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 841863304062557166928214392852)) (leaf 67626341195803)) (.fork (leaf 123709622509721) (leaf 4465183))) (.fork (.fork (leaf 140202833862871) (leaf 114912858316945)) (.fork (leaf 132507192058031) (leaf 92919001325703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4260209)) (leaf 58384685)) (.fork (leaf 4276505) (leaf 95119232573485))) (.fork (.fork (leaf 4260137) (leaf 136905641074869)) (.fork (leaf 1223161534459014884902752075886) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 980510172086854270676569718796)) (leaf 4505997)) (.fork (leaf 4358441) (leaf 4407687))) (.fork (.fork (leaf 70926889525313) (leaf 4440517)) (.fork (leaf 54494462076) (leaf 61029808201775))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 34637770743847)) (leaf 134705544077493)) (.fork (leaf 57105189) (leaf 43354087511))) (.fork (.fork (leaf 43756789853) (leaf 698225385127853240133640929290)) (.fork (leaf 54532587) (leaf 4374837)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4309293)) (.fork (leaf 132506789388457) (leaf 127008962797667))) (.fork (.fork (leaf 123709085573265) (leaf 4227421)) (.fork (leaf 40669405231) (leaf 4342041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4243781)) (leaf 53332555767885)) (.fork (leaf 1010214688548219814063071363096) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 136903762026649) (leaf 96218744414255)) (.fork (leaf 4243835) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 70926889590881)) (leaf 911196409186092209084383756336)) (.fork (leaf 53332555767837) (leaf 65428391780451))) (.fork (.fork (leaf 4506083) (leaf 47245819920)) (.fork (leaf 96217938911367) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 29139004465157)) (leaf 85214231765019)) (.fork (leaf 50601672770) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 62127843418129) (leaf 5021748)) (.fork (leaf 4243763) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 792339655980340863884071403552)) (.fork (leaf 931005867408065628105368862776) (leaf 43433863553039))) (.fork (.fork (leaf 130307497500845) (leaf 55990941)) (.fork (leaf 98) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 140204310323383)) (leaf 53330676293649)) (.fork (leaf 1134023806189555049689116655690) (leaf 69825364353055))) (.fork (.fork (leaf 4588005) (leaf 4489627)) (.fork (leaf 101716973658265) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 112705378295877)) (leaf 455590388467)) (.fork (leaf 56630687948871) (leaf 70926084087873))) (.fork (.fork (leaf 4587973) (leaf 62129856897103)) (.fork (leaf 66528440279095) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4276569)) (leaf 64328209031237)) (.fork (leaf 443643552467) (leaf 472235418401))) (.fork (.fork (leaf 4538779) (leaf 62128917192783)) (.fork (leaf 24740152582149) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 435857973953)) (.fork (leaf 583) (leaf 42280214599))) (.fork (.fork (leaf 51407077454) (leaf 1193447346517305449837751713954)) (.fork (leaf 70926620958785) (leaf 139104664461493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 72018481422339)) (leaf 140202833862815)) (.fork (leaf 105014032031895) (leaf 4276531))) (.fork (.fork (leaf 4506097) (leaf 4506063)) (.fork (leaf 58384761) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 931005867666333557036501762104)) (leaf 599)) (.fork (leaf 31339638497305) (leaf 4243797))) (.fork (.fork (leaf 4292987) (leaf 99513654485043)) (.fork (leaf 1010224360840251973481320841240) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 99509896421429)) (leaf 105015105904687)) (.fork (leaf 140204578660475) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56367819) (leaf 130307497681093)) (.fork (leaf 713101822022495500225963294736) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 139104127393965)) (.fork (leaf 4538777) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 67626206978075) (leaf 131403384971311)) (.fork (leaf 54876693) (leaf 4292891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 106115557138605)) (leaf 87421443301511)) (.fork (leaf 55528894341157) (leaf 4440549))) (.fork (.fork (leaf 4489723) (leaf 1168690358751333830316596461656)) (.fork (leaf 4432411) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 585)) (leaf 4440493)) (.fork (leaf 1158785629363652716749034520660) (leaf 467671458581))) (.fork (.fork (leaf 44964896879) (leaf 4243789)) (.fork (leaf 4505993) (leaf 4538849))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 118207768879239)) (leaf 4571547)) (.fork (leaf 56187573) (leaf 440556167885))) (.fork (.fork (leaf 139104664330421) (leaf 4342113)) (.fork (leaf 940910596906454227163330347068) (leaf 4440477)))) (.fork (.fork (.fork (leaf 4227425) (leaf 4506085)) (.fork (leaf 53959077) (leaf 137997233135739))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 70926084186217)) (.fork (leaf 911196408632676376074215096368) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 5021876)) (leaf 46843117578)) (.fork (leaf 444985893593) (leaf 4456929))) (.fork (.fork (leaf 28039358603267) (leaf 43488321625)) (.fork (leaf 101716973494325) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 106115288703129)) (leaf 56138415)) (.fork (leaf 120406926319643) (leaf 452637237995))) (.fork (.fork (leaf 138003407790235) (leaf 58384695)) (.fork (leaf 58186665) (leaf 4489713))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 54843921)) (leaf 653)) (.fork (leaf 53332689936415) (leaf 4260121))) (.fork (.fork (leaf 96214717030447) (leaf 18143888220177)) (.fork (leaf 86322065793051) (leaf 4588003)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 132505178595473)) (.fork (leaf 96218744217647) (leaf 4342045))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 35738221977645)) (.fork (leaf 57731273482279) (leaf 58219437))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 643)) (leaf 4473241)) (.fork (leaf 99515801968661) (leaf 53188935))) (.fork (.fork (leaf 53330676293657) (leaf 55024167)) (.fork (leaf 473846227747) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 4456849)) (leaf 53582199)) (.fork (leaf 121509793800269) (leaf 679))) (.fork (.fork (leaf 55614063) (leaf 133)) (.fork (leaf 68725718556749) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 62129856897071)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4489725) (leaf 17044242358287))) (.fork (.fork (leaf 450892194535) (leaf 4522493)) (.fork (leaf 767577834835439090877182820374) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 4538837) (leaf 57269049)) (.fork (leaf 4210975) (leaf 121509793800333))) (.fork (.fork (leaf 4571573) (leaf 139105066262651)) (.fork (leaf 443509318355) (leaf 34636696870927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1247920940039705221737177874552)) (leaf 639)) (.fork (leaf 4358513) (leaf 64328208916533))) (.fork (.fork (leaf 35737953542185) (leaf 5218911)) (.fork (leaf 4497955) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 54499815)) (leaf 103915996749877)) (.fork (leaf 53332690018337) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 53746059)) (.fork (leaf 950815326183454880137596502080) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 57629541)) (leaf 4407799)) (.fork (leaf 58384725) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 4325659) (leaf 18144022437911)) (.fork (leaf 635) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4473257)) (leaf 4227357)) (.fork (leaf 18143888236565) (leaf 122610110881991))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 62128917192721)) (.fork (leaf 464718308107) (leaf 822053844696854088489839919116))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 68726792429613)) (leaf 4358525)) (.fork (leaf 457201197817) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 136905775456473) (leaf 68725718491165)) (.fork (leaf 37934560485379) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 473711993635)) (leaf 473980461859)) (.fork (leaf 58384693) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 136901614280873) (leaf 100615582834823)) (.fork (leaf 70925010313305) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4473285)) (leaf 99513654485013)) (.fork (leaf 66526426865689) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 94018647187587) (leaf 1010224360840251973481186525208)) (.fork (leaf 4227449) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4268551)) (.fork (leaf 655) (leaf 4309289))) (.fork (.fork (leaf 58384665) (leaf 134702322065461)) (.fork (leaf 965653078595662189055595044870) (leaf 457335431929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 117110136348821)) (leaf 120407194820635)) (.fork (leaf 106115691372719) (leaf 463107498759))) (.fork (.fork (leaf 4292893) (leaf 4325657)) (.fork (leaf 55530505150469) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 136904835899561)) (leaf 70926889394241)) (.fork (leaf 4432411) (leaf 128108474425541))) (.fork (.fork (leaf 134702591025205) (leaf 4374825)) (.fork (leaf 135805189939383) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4374849)) (leaf 55958169)) (.fork (leaf 99516339658901) (leaf 96210421866511))) (.fork (.fork (leaf 476933612333) (leaf 139103053717709)) (.fork (leaf 69826572574767) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 54680061)) (.fork (leaf 100617059360903) (leaf 42951385169))) (.fork (.fork (leaf 56548065) (leaf 871577492225609515379708264480)) (.fork (leaf 70926889607285) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4268551)) (leaf 4358529)) (.fork (leaf 4440475) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 42334217805837) (leaf 57731139264581)) (.fork (leaf 665) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4489665)) (leaf 31339772813337)) (.fork (leaf 631) (leaf 460154348287))) (.fork (.fork (leaf 135805190037703) (leaf 56498907)) (.fork (leaf 57645927) (leaf 4538773))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 89619258433539)) (leaf 4391251)) (.fork (leaf 58022805) (leaf 51132995575837))) (.fork (.fork (leaf 59930162520133) (leaf 475322802985)) (.fork (leaf 69825364418591) (leaf 56154801)))) (.fork (.fork (.fork (leaf 4506029) (leaf 4391281)) (.fork (leaf 4522457) (leaf 4440541))) (.fork (.fork (leaf 453979579121) (leaf 451160662759)) (.fork (leaf 45501833335) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 48934106112023)) (leaf 4342049)) (.fork (leaf 4210971) (leaf 51129237069837))) (.fork (.fork (leaf 67626072629275) (leaf 96218610196615)) (.fork (leaf 4555177) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 53332287348761)) (leaf 91819355463811)) (.fork (leaf 69827109511271) (leaf 70926889607277))) (.fork (.fork (leaf 49796268086) (leaf 56711925)) (.fork (leaf 124801482793059) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 18144022454287)) (leaf 96214716899343)) (.fork (leaf 4522451) (leaf 5014111))) (.fork (.fork (leaf 106115691307167) (leaf 452771472107)) (.fork (leaf 1228113899115955198964373258352) (leaf 95110776004621)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 463241732871)) (.fork (leaf 35738356228129) (leaf 1005271996146404661023355322390))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 70926889590897)) (.fork (leaf 1247920940039705215139034103928) (leaf 4424089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 69823216607263)) (leaf 629)) (.fork (leaf 57662313) (leaf 55417431))) (.fork (.fork (leaf 4325757) (leaf 114912858317003)) (.fork (leaf 4506055) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 109410601984131)) (leaf 139105067180253)) (.fork (leaf 4391271) (leaf 131404458745903))) (.fork (.fork (leaf 96210421899303) (leaf 80823165411331)) (.fork (leaf 29140078370853) (leaf 4325753))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 66528305913909)) (leaf 30238650343447)) (.fork (leaf 45636067449) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 52228882915343) (leaf 123709890961617)) (.fork (leaf 4309317) (leaf 4243717)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 24740957888517)) (.fork (leaf 99517816021045) (leaf 135805324288227))) (.fork (.fork (leaf 4243837) (leaf 4456897)) (.fork (leaf 4309253) (leaf 30239724216359))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4505991)) (leaf 4588001)) (.fork (leaf 58203051) (leaf 132506252353743))) (.fork (.fork (leaf 4563499) (leaf 440690401997)) (.fork (leaf 4276533) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 657)) (leaf 871577492225609516479488393296)) (.fork (leaf 29138736029701) (leaf 69825498701903))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 70927023825007)) (.fork (leaf 4325759) (leaf 4374835))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 836910939368709853920291733522)) (leaf 53942691)) (.fork (leaf 53330676293663) (leaf 55810695))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4227441)) (.fork (leaf 4309265) (leaf 53332690001999)))) (.fork (.fork (.fork (leaf 4506095) (leaf 58384669)) (.fork (leaf 70927023611969) (leaf 29139004497941))) (.fork (.fork (leaf 54663675) (leaf 442032743119)) (.fork (leaf 98416693764227) (leaf 96211495673871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 140202699514015)) (leaf 140200686117039)) (.fork (leaf 137997233119323) (leaf 130306960662733))) (.fork (.fork (leaf 57285435) (leaf 58384727)) (.fork (leaf 4424149) (leaf 1148880900271092483464258715728)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4506065)) (leaf 4456945)) (.fork (leaf 4407711) (leaf 54155709))) (.fork (.fork (leaf 42682916941) (leaf 1188499817268455153417690808416)) (.fork (leaf 4497955) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 87421711769627)) (leaf 841863303177095435342177665044)) (.fork (leaf 4211071) (leaf 47782756376))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 55777923)) (.fork (leaf 35736342732817) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 851768033450220264447797690392)) (.fork (leaf 4424129) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4522489)) (.fork (leaf 4440573) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6aa57dc33700512be644f85d895ef0b9c38f4af588b6058a579c7eb0a352bc6114866295df0ea40514aed90761602575c2890dad2ba6203810495cf0d1c01f4ae5856e1bca571c42f02712b863de84f095bf07f431a4add86f201d256dc0d50ec12b66245819895af22ac2f24ad585e61c9a569c7f70a512b4623189a8959f05ac4d44acd8fe626a2565c52313512b2611689a8958f19c44d44ac58b7613a2561c9a9071a1502560c9a9011615024e4c9c913512afe24e89a8957b069c4d44abb866626a255cc02513512ade44d89a8956b17544d44ab385ca26a2558c71d13512abe22c89a8955b05844d44aab84b226a2554c9a90d3a2872553c9a9090e2872552c9a9032e2872551c9a906362872550c9a90bc2287254fc9a905de287254ec9a90e4a287254dc9a90caa150254cc9a90732150254bc5bb00e52a5640b89a8952715344d44a9184ae26a2547c5bb11452a362dd80429517181c50e4a89869a2872543c04714392a164378a1c950716a450e4a81857a287253fca1d00560922495c92b143929f650e85db049129ee41e8a1c94f3160c50e4a778516287253ac6d9143929ce2048a1c94e3041c50e4a6f8f2a2872536c4b7143929ae0e08a1c94d30d2450e4a679352179c50e4a6593520bd450e4a638e522872530ca1d08ce26a252fca1d02da26a252eca1d0cf226a252dc9a9077a287252cca1d015e26a252bca1d109626a252aca1d0b1626a2529ca1d10ea26a2528ca1d04560922527ca1d0cda092248ac9151439293650e823b1351292e1e48a1c949302d450e4a4790a62872522c5911439290e14f8a1c94831b7c50e4a3f8b76067a51ec6d104a528ee0088a39860e10ea50bca17094e0a1251ac6b3143a24ac50f49af9452289c22f87231082029c25d886d135d28de3c7858f08da28cc26083b7146e285c4ee8a2b05620f1c14282fd094e08bc086813f146928de13b833b050928d62b08a2c9467277427d8a2e946313ec4ef8a2f8d5628b649a83409457284c446896312c2087c0ab85c9143128a62c38a27838a289646788cd12fa25fc20d88550ab20ae431d4a2384ee0cec1db4a218a7223ac11e4a1f8406015a4d4c81b135128762a989a98c9e0e424d7c9af11d623c411e89a910a926be29c89a7135e08f4476885494370e8c4af865c94330e8c500865c942f20d450ac7db1427223416c4a1185ba11f2507c71308f928360ac847c94171f7423e4a09895e11f2503c1eb08f9281623e824b0305280e23e874d0305280623e8311030527fe265854093fb074c2a049fb8c2a15024fcc3590a8127de027854093eb21f42a049f3836e1a224f8c03d0d1127be434868893db1bbc34449eb902a1a224f4c54b0d11279e34b868893cb0f7434449e3819e1a224f0c5f30d11277e34480b907a52776344885907a5276e34486e307a5276623e819b0185275e23e83210185275623e80150185274e23e88ad0185274634486910619273e34483d90619273634480c90619272e3448755061927264158540938f0cf42a049c58a8200d412449c38a8207a412449c18a82188c12449bf861a024c34449bd861a15d434449bb89f2030a4dcc20b018526de19280c2936b0f1406149b381860a6c3a449b18186105c3a449af818613343a449ad818607543a449ab81860d6c3a449a9818601443a449a7818621fc3a449a581861a6418649a381860f7c18649a181860344186499f81861d74186499d8bba15024cdc2e90a8126663908540932f0c3422e80c2932b0c340b380c293270c3428e80c29323123c186498f802e0c324c6c8af0619262e2f4830c93130be418649878e5a0c324c2c30d022a00024c1c30d009a00024c0c30d10ee00024bfc30d0b5e00024bec30d058a00024bdc403030525e62cf818292ef0ab40c1497580ce060a4b9c80d030525c62a2818292df09440c1496d8d1e060a4b5c3d7030525a60c188c108f9259e0c185fb08f92596182818292c7060c11f847c92c3060c42e847c92bf060c375847c92bb0e24124495b810a09224acc8270491255e2b2824892ab09a412449538d6a09224a8c06b07a5253e40883d2929b15241e9494b8d260f4a4a4c3db07a5251e06583d2928b1d5c1e9494389060f4a4a0c47307a524fe0bb83d2927b200c1e9493b8a6e0f4a49cc3d30f521a2249bc3d309a21a2249ac3d3071e1a22499c183021e1d22498c1830f3a1d22497c18309861d22496c18303961d22495c8a1049124a612480630a81249e2a18248924b09241268540924709243468540924309241ea8540923f09240628540923b09243a785409237092445e8540923309242fc8540922f092405f8540922b0ebc124491382de1d22488c7fb0e91243e2968748921b19ec3a4490b87821d22484c0b10e91241e4278748920b16343a449038c1e1d22480c3550e9123fe43c874891fb16c43a448fb858e1d2247cc7490106030a47bc749104a030a47ac5630e9123ce3a48499018523c63a48021018523be3a48895018523b63a48719018523ae3a48453018523a63a484190001239e3a4811b000123963a487a70001238e12482b50a81238609b824891bf1eec12448dd89de092246dc1f904912366318824891af0dcc12448d5864e0002469c01b0001234600084a90619233e00083690619233600080610619232e000880b0619) (ReplayFast.packedGroup 6 0xdc46034c17826a310e6218c17161628f2622cb0b0561310e4e88c1698830d144c18252987f260c1294c3d930a094a61dcadd04e21efa61ccadb122a1fbc53584d8986f2c0c1214c35950a099c2224c3395c214d2618cae909492e5635e850f16332b6c54c8ad316321cea583c54f06052c2e4b189611615289e513823c983f2b5c1094a2194fa03bc0ed4b05960611144a285c4967b260c12984b30c5e2b5c4c0817916662cf43e18300945326040bc89b1135a0fec5148b05144128be1ab83ea97cf29f438b83570d4e076c5f3838293bf261412989df01fe25844b1865f145e28c460f865d160e2e52517ca2f0ba530be0698b58985b2c0c5308a5b111530ae47b81ce9853192c5518828984f21b42794c25906e18944934c238f5a108413c839d041e1b840ed8057121223f447a4c2189ba108260fcbeb1461307636e8880983719343bb4c19922a07825bacb750509305e27d83ed05fa02cc0eb814b04d6008c28c87930da2197c12985d3146628be1fa846d0a0a163c1ae4b0b96162fac58649df930a277c516825305fa03fc32f85d307ea14141ae858f078e11b415889d1145d3056320835e982712cc0fb4a1985d626c44d688410cd6177c5104a2b87fa24b4498896112c628ac50c8577048e026c542818696d72dac2844b5195b624545a84c1195b624540da8a7903c1303e4aa832d01b530364e48ae10e6d2c3e5158b0f0509302e4e48ae11001286e02d8a5d0e15284e5028a03043e284c5838a1a98132b4c08086a50e0d2d960698b64980f2d6c3ac4c0588220c62601ca2708be0fec4c0817896332c643a24a1f92562b8453a83f3143d30061e78aa5100d2ff65708a7d17f92ffe365854701f92c7e5748b1e97fb1d9c53984d297f71ee434a4bf9843e15da5fbc9c90a692fd611387e70ba603fc1fa82530a0a28dc1ae4bf3852e22e44f04bf195aa1b3a5f7c15110612fb657089c90e6d2df61838742947b0ac45c181d7029609ac01185190f2628f432f8a3716f92fae5008a238746288c1424be986be2f9e32082a096972d2c3a14be586560afa5f1c14f17892f865a4800a97bf0fec582853897bb28e445b4bdb829e2f1445b83bf118e143c59549d18f1e13044e883b6970b0f2c5c2830097b3197c07f4bd7865602824e8ca0513a2257c32e8285160e2f5619d821f04ed2f4e54488c297a30ff41cd85110e1e286a5e7cae703a12f360fb84b31306094a5e5c23509f92f2613c800912c92f1e3b6846c978b2724570873697872eb41db84c10f1d28b64ef8b5f14592f0657788c2977f11a40c64bbd885a1a525d9caff0b4a2eca5ddcb010ca52ee628286b703e52e265c4878e976f1d6434d8474976b026c1d18a130aed2ece28a8768976328c42364baf87fa1974387839a975b112410f827706760a125d1c3ed174613ea5d0cb0b09f60fb417e858f078e11b4158876d174219125adc48516b52d660bd8b5897032e0400c4a17942e1492589c21b16252e0e5c1823896bf2d7c2b04a19889228625d5c847114e0a12599cb330c5e12cc4c182529753094c259862e974f1c145d2c41100052dde2e98b7697470a143c7833b17112e8650183a3050a1e3c288860907fa229c4234b9f8e360e925cec11f061d269657689a496672ccc5894b9b87c6141c0df4b9987fa28661cd85110e1e28625cbcae70c252a3e4c98a8e96172c2c1424b9596160a125c9c6730d992e4613985de971f04c4036843d044e0fd42e949d193a20a125c6c43d07e92cd62e98b76967b2c4c59e8a25166a19fa5c5c6090c892e261db84c096632cc44024b8795861e1a59acb2b166a0c02595ca9916552e1609080590fad287656e8a1c935321444404a1d86f618dc50e811113512e0e45a8b8184c62d7e09f8b5f142e08ba5bfc5d30cbd2db65b6850896fb174c5bdc35d16f314141fa4b77844e01b25bac33b142a026a5b9c4690b692dc64328aa90b392dbe34086e496db01643ac81210d3611d41e54b6b8796048402c4b69865605024e8ca030746288e3c78a1314461302599cb33043526964d289d113ae06225b3c0e30ffd2d964028b638ca202f426b888696c31aac2364b5f821a1e3a5aecaff07d52d6e29d8b5990b6077c2e0839516252d5e098806d0fa20e943bb871a96ab11a40c24b53949e2b6c5388b519112252426c4b4f95b6118453884d8969b2c6c2f74b4b860e1e6a5a4c41102152d1e54c817e968b1d640c7869b0e792d0e4b3836a968311ec4c58244967f05344838214967b210422f83fb167719443ac888701a6135c40280bc935f23343ac80d3100a02f426b88870ca20fec4d784f30ab22ce64be841a966f12ec335823c966b086c599c88709ae02f44028b3181a61d6258ccb19118d2cbe592879a965b0c5408f87aa96572aec3a24b2994fa097c359836096432b845904b278a1e1d12592c307118d2c8e36188429643053c39b4b1f84b619ba58ec7f906292c6e36181b096330c1c0084b17918e0c1c45b4b15908212ea514ca2708be0fec4c0817896272c4c3bf816914512c4e4c08178945f13ec5174b1187460a145098b0f84ee0cea586cb070cb92c2e10f827706760edc260878e96130ff428883a2960f22342e44a139426055a50aca1501292c163918a28944f029c5134a258f322892581c56d04dd2c0635d83f695ff03b43bc4afd8942)) (q (ReplayFast.packedGroup 6 0x35a620888be9acf10443984d6588220cba6b1c411006d358620882c09abf10441d54d5d88220ec26adc30705a93566183872a9aaf0c1c4334d55860e08926a9c0b70fda32926a8c0b70ec6298a47ac0b70e0623d2615c0b7053230aa6a7c0b704ca28fa6a6c0b710ad352e05b85969a9302dc0ec4a31905a19645184965905a1d444b24d47905a12345314d45905a1ecc4934b43905a109c5a14d43905a10da6a0c82d040d34fe41681249a7b20b42ca4d3b905a0a8a555c48103f62aaa4dac48108d626d269cc4810fd128ce195801d1465281e19584e1140d327e19582bf193d34de19586a311a134d619584469a670cac0b24d3186561742697c57d04fe28c251bc57d05f628da696c57d041e23d2695c57d05d934a62be87a49a4f15f41b64d258afa1a12691c57d086134862be84949a3f139c18989649a3b139c0098a629a37139c28188f49a33139c0f78b429a2f139c3d08c2a9a2b139c3b78a3e9a27139c4544d1189ce1a2a687c4e70481343627385aa9a17139c08c4d0989ce204a683c67f075a103259cc67f10822892613c8550b26309c59c4d058d861ec45034d038d86003c4f04d018d8620645554cff8d8612ac4e34cfd8d8608dc4da4cfb8d861bda67cc6c302e133de36185a299eb08845184cf3873e28c2678c8c9146133be3768b4299db04bc5a14ceb8c062d0a674c0c712c9339e0c5896499070abc6414ce5854e298a671c1ed124d3386211892699bf045c6154cdd882a30aa66dc6db185533662638c2a99af137c6154cd58f9623d2669c14711e9334621c88f4999f1ab451f4ccd80be28fa665c12b140d33261548a06998f1d6c4f04cc586ea2aaa661c785138d33061a88c9e997f21c464f4cbd82e626d265dc533136932e63fe89b4996f01e44684cb58e360272589c88716252ffe56b8bfe986b2c0c61a4b3f95a62cfa607caff181d2f4e5778bd299672bc42564cb195de0012657caff069d32b656b883899572bcc1184ca995e62132653cad30e75329653280a499472bcc27f4ca195e6050a64fc8f90dfd3276569870699372b7425a4c999606111264bcaef08493256560819c99272c0c3434c9195de04b2647caef0555323657c85be99172b5c1c54c8995ae021a643cad70acd234646883e6990b2c0c4454c839272189a4dfc9bf01553206581853c98ff2c0c0604c7d95e614aa63dcaf9113931e656b80fc98ef2b5c1404c7595f206a2639caf9093d31c657c833498df2bbc0c34c6d96060b4a635cb030b892ba657483b498d32bfc06d4c6795fe124a632caf90bad318e57c802698af2b4c10a4c6195fe1a9a5fac9370e712d6656987d2946f23e43974bcd95a60532518c9690d912e8e575873e98bb2a6c0384a3392d22242601ca7d18052f964e98af50f812f8e47c842b156e0e4c0a78be30dfe2f9417f4c33939230ca50cc9d515ee199a510cae1144130ae4958c2a94572bbc5154c1995b630625e2cab717892fde5708bf697670b245d94b2b95b62caa51acae114692dc65778b7098032c0c6004a1595ae30a254bc99f152d28fe5278a3e968729fc5a14a1b9606286a61ecaef0e96298423f4c5f95fe1da2590c9c9164130462308c10935f2adc5f14b3393922adc619490d82621f443bb4a138822142a601cae100ae08642694c4f95ba1b5261fcb650c5e12cc61f4b2795322b6c1008b26989b23cc0f3805f148631346278bff0e22099c6018a13121a04a45c083c706ba14141fa85d300da089c599820116a20c02486c90d135e18bc62f8b81078e0d7428283f50ba6089c0364c5f896630fa509ca13056217b45b2858f0c5e0d7462f850507ea174c113806c98072ce44308c53119e300c48684f3135e18bc61e8179142a26cc3ac8c5f10aa21b425d8a1904e6142402c8121079611d434d84ed146601b250ac86118a6300c48689af187a23cc1588983142a31740364a158f721a544d7862f04a612cc50a8ab91392262c61983150016047c20886690006064c5468a9915b611ec3f2889713c1285604d8a1517460bf41e3835d0a0a0fd42e9822700d930f631788f3187a12cc516835d0a0a0fd42e9822700d928b651682fd0b1e0f1c23682b113a228c24d7c9af130205e2601c03b11d6300c0948bcd11e626b41588759158228dc152803a946f18a40368c4918822e0c19883a5044e22641fa850506ba133c51b83c70852094c17e84b3174618bc50a8b3301a6026c5ac89890402262c55c8301186630e445b818f060e085c13a866109692f3634a8b5b18962f343ac88f3135a0ac4036822717ea174c3dc83f501a61414402835d017a0f1c26b82fd110e08041f684fb0f1e13041db8bad02522c4c5a88300980708f46018651110e135c05e880518c2315c62f4c618c5e034c3ac4c5f8966260c1294c5d98962fd40dd4c5b916e316618386609467312c11385d307ea14141ae858f08da1f9c5fa80ff04a627445194c5798920a94036862918ab0cc41134c538ef62ff2628c4290eee185c3264c4f949e237c0068a3e989b036407380fc921b079c5218593092220e448686210b26235c3834b398ab2233459c4bef8d021b941b18bee9897008c624c26b188f052c622c1d717072e0c05982fd14272e8c13b8a1307da311427d4b5b96b61d6251ec2fd078d2d963ac8b651451301e2db80890936115c2bf8c419882) (q (ReplayFast.packedGroup 6 0x36d2731c49705be39865868b089cbf04a46108e5b0dc236da72ec9570c222d7272dc449092e0b7c5cc4e5988f231fa72bc25b0c222ba272ac10116b1394e52989be96cf374445d8ca693bb27745b34e51926a2d82727ccad1ae21b82726c21d1b3d392e4fe806918b9392653b8dc297d72fac27d4b0b961613ea723ce2d1709391655e8d9e9c872ea45984e418ae2329a71fc43f1b5538ae19c8dae9c5b2ef45db4d97930236245ef8b39134e208451349278b1e24d451e8b6113a213ea718c2010f86341c61349a9973e306c2c789a906ba30fc5bc8b3496af2e445134b8f9b122f7c4d38a26988b31140c88b8e988331040068b569c7b169c0aa87c3157638e41668e3c9c6b2ea460988cf130238d45988b629c6b235c5d48d891c6a362446b8ba91c6236246fd88d7149e29f4475837f148e2f7c4938619110634f468b8db501de03e46a2897512c9249e1c98a4706fe143c56d88d7149e29f464e8c570fbe113c32b86c51b6a0474150841d0dc2353451f89271a26345c6b8893f12ea365c2e388b11b721d042fe8e2d16722aec3e18b3d085638ac1848ae517ae38fc6ed8bc90a42320a71fcd1d14d230bc1668c9b1602320a718ca27134e2f7c1f4877b020236d41508c15193938d671a88d707d21dec0808db51c620a8271acbdf134e289c1bf8b31162629c46db82a11af638d271ecb2b153e0c2471dcbd7189d38e62878abb0f86368c5d38c1e9bfb362c6fe4e3794e236c2714ce29165538d660a8e339b62195c64e4e31982a3272705ca891c1538be4868b9e98e315446384e2d94e631e2715cb3d085638a669b83089c4f327432b8e2594e236c2711c99d1ba138866c58b369c3f2de465a8d811c3a383c4864e1d96f232d46c0800d121938566c58e149c372af45a04e1997be36244758a269c2b289470a8b389c2f2af45934e1591d62e42603cc1d180e306c65a8c3e9c271e346e74e1190f616946304b438a4e2d0a545ca8b1b9d383e46f8a4b1999383633b88e1070928b62c78a2d16162ec25e8c44917a1382e6588bd3079a2bb2704cb3116c52d9e5c58b669c0f21842248d4d16122fe400f8a8119dd381649a8b6096cf24d45b34de19bc22eaa701c9811b1623cc4778dfc9c0324cc4968de91b0137fe496892f18ea18146394dfd967228944d38b909bf723cc6fd88ef134e289c4c08d889bf726045ef4df993062ea26fbca91190d37c66f88b1096db13b45b64df592c625846f9cbf9176a37c65008b0c9bc7378c5c84c2792fe309a6f7cd871449277e4ef84ed176d37b61fc842b194e28ec60f4deb956a368a6f4c13d124a1f1a6f3cab5043a085c6f2cda3162e30326f1cd8b134e2cda6f0c96312c211245cc4ddf89ea2b4c5fe8be90e0d2f6e56d8ab517b5377653e8ae10672134a6edca5309ba182c2d64dd994a602dc3cf85ac9baf294c41684c50b59325647b848104c232524dfc32b077226fa5faca530afa01242d64a5194a2139c2f88bf49bab294c27383530b592e1e4b386c307fe2e1a6e9c6c30cea26fa6e8c8f70d861dac64a4dcf94a206045fa4dcd92ce09ec5c34dcb92ce025c5c34dc992ce15ec5c34dc791ee1aa464a4dc591ee038464a4c2995ae18e42158c28986b29ec61a4b4f922a2d3a5f8c9a117e1273657289cd02bd370e48a8adb06c9370648a8adb0c392ca65708b289b7f2b8c0664b9792662e5a5e7c933179d36f64968af508c936ee4968af50fe936e64968af505e1239656a88e50ea536de53e8ae100ad36d653e8ae106c136ce48a8adb111136c648a8adb09b136be53e8ae103b536b653e8ae109a536ae57089c908e136a657089c91001369e57089c902e9369657e83229b472a6456d8744968f2b6c5a34b4195b62a645a04da195b62a641224d9f95b62a6423d4ae795ea274c0ff49cf939e2b9c4ec867c9b3b273c57389d904652bb657688e910bd2a3e471841109462a3a6cdc8e3090203c45474a97949a1b0c3168a969b3329343db8a96958b238c0d68a8e93972b8c4e58ac49b2f24a432081490c91365649487cd0c91364e49482110c91317649b841109d631726c8c937060e07d462e4d8f926e1b0c3158c5c9b1b24dc0998c5c982f1d640c78c170a9e17da617c759185e063a583c759182e2c1a5b7c30116de0d8c2214b1386022c4c05e84d6972305e45c8853897bf2f7c0bc4bef97de05e26c5c17904e60baa6c4c17907f6117a5afc23d0cfe147c2064a25847a19fc3358a2497ab2f541424a3d86820ac45af8a3c96b70d0401d8b5f0bd92d865b0834096cf2d9c1a04b81856200ec5c083c697b30ac41f68a3c935326a41584c07980e0a741584b8d826231145c64c47988e15a40f94c4984a618a4624833117b1312e129806d18961f9c07f4c1384a61a546098b5a96ff094c5bf80fe9b0f00bc29c4bf997f2026a5c1cb83099e10a26c2c61708513156314806d189231526c1c62900da310444c83a49b0318a444c809c973f01b45cf8c40942f1e3c3668a1709812e2e5c5878e988700ec1f685ec977b310c5de49278c82138c4934a3f8c820fbc51f4d7f8c820dba6bec641070535ee32086e694c7137418f8a629af313740728a3e9aef13740f24d7589ba21ca6b9c4dd00dd35c626e82229adf13740f84d6d823e23124f0c411032627824e3c41101ee271a468c411103e23426b5c41101bd) (ReplayFast.packedGroup 6 0x3e366c88dcc9e2b363c23c4f8396f23e0c78a8b79166a3d0a7c1cb351df13c564668edf119e3c5453b8f8316a13e2e54d89fd138d3e2630c8d3b16a13e1e5988b7f17f53e165fd8b309f071eb469d86191e3a34b27c0cefb17be124476f4ef395263402788cdfb16c62abc55e8b451bea0ce47884c879526321a5e5c055179539c64ae8e709ae711246b98bf914023bca7bfcbf9150a2c246b983bb1d753df65448eba9c5729a47154f7b94ea300c6db801f179128de2a88a369e7b237c523837f1e7924461f489109e7b3cf46664ddd94d2377265fca39197d3de65988b1296772cec59c4f7793323b8a62dceab155a316a7baca391e713dce1dd8e0a9ee3266431c8b669e2726647894f6f9552307a77ecde517092f160a78bc5156e3bf27b6c7d90866315a6f2c14f1bc93ab65388a4711be20847a88d6f1d5a36b466f80990a4e3b2c5e487ac9ed701ec4248cde96772cec6c44f69948633327b3cd891dd2156c59c4f6592ba25bc1c24f6390c6306279dcbb514ea36dc6018f3a9ec3225c3f28d029ebf2d145b148e59a3612f277ac77b1de9232e5388db69adf30846b88d6f119629dc4724de58402143c55a8de49ebb272c6c74f4f9e9e30e27adc7ad1a963b1427b8c689eb325746a24f5799d2162475d4f55955237427a9c9570a1a31a27a8c2a11af62d42754c6bd1d523aaa7a7cd150245239661c88e49e9b0b7c24b8bc89e97237c0068a4b1a293b560798ed49e93233c4668c390f5a34ec69686191e353d1e1f48f1a9e8b1dec1f48dac97d329c43bd83e91b5a2fa478d4f4397523bea7a0c42b00aa0e4c55d8ee30a1e2c9c4e0830916d2327c507ca0f09f93cf631088e11e793cfe3108a4711c2156c6668f3d99ae1ccc62b4f3995623ce2488cc9d122236b24c7c98f183d3cee00f8e609e73169c60f4f3787d2395279acab516813cce53587ef18313cc6101825f16ad3cbe1f4837f16ad3cb65718ccc9e57186469d8b509e5329ec793cc79101e32b2772c8b7147231646458a9f1ddd38ce09188831c6526a64d4858f06ba2de459a4ddd86723b946ee4f258a1e368a791c42b135e2f7450a4ea795223a9c6e249f39a622f5c69b8c9b13e62732790cc1515d6315a74bc62110c23a5a76bcaeb0e123b5a6f1cde316293c7e0dc84b9193d3a867508bec9caf15cc72b4f1d91ae04042488c9c9e37235c7484f1981f2309266ecae315ea3372693c89716823c5e5aa8d8c9e2b156c46e8a4f148224ac53b8f151872048c69d8d091a2e345430c87e3193a31e436287411e2e309278aca770ab623744658a4111d63c5464e86571b621eb469d8d270fc6239278bc93f1b7d3c5652088eb0b72014c6938d7111c92cbe5978d9e9e27080455a8b9491cb31e4656880f11c93c460748dae9e1f29b42378cac9e1b267454a881d1ba1393e5398e4f1b593c2e6538c05156e002c6064d739612007c5fc4ea99d52002a77ccba913023be459c4d95927e25d414985c71b7e35cc6ca4f099312322a783c9751b713c165b484fc9e0723ac5d48ef49e03118401c8dc09ddf169c7774eff956e085c2d38c0d1dfb2f7460f49a997523b744d44dd394a6374a704ce091dd13bee58a8ef99c123622595c7c30a1e2caa77bc7c316553bd659d8bde9c6f2a4c0e68c869c4f389c3ef8099193a38dc61080529de705745d74ef194d23772777c2d7189d2f6e3e18bda9c4f235c5388dad054235ec60a8e26974f1f0c215850f174e2852776c28d19193bae5d6824717822a145ba4ee9944e26046c44ee79b5a3b963028dae9dc718e455d8b94947718e46148a3b194d3b865d48edf162a2cc45b189811b113b7e4678c269dbb2cec6fd4edb97522cc276cc04115522a4c5f28dca9c1f00347074ed797723b563698bcc9da725741dd83849da30a4c66b4ecf8df23682766c5891502224c68c4a37905e28da755caad1d553b2e53b8db09d93020463c4cdd947e3372763cdd10c013b16228832d17913b0e228835718d13a7e74f8b329d83296452b8ce09d7f2a2468c4e7d96c6299453a8a6914e22fe45a28e7d17093af64708db71b6a297452d80ef185633645e48ebb92ba33ba5a1c52711c2297452d8b4319b53ae65398dac973311240d1871717313ade2248db71806068c5cc4eb583461c5c5e44eb38dc235c463b4ba7974e2caa758c95d1c0d3abe55d8c869be32f5416f84971be13ab65388c029d57085c6064ea9980a329a753ca391bed3a964fb8ea3958e2e1a750cc9f05fd3a7e58e8dc699d716244ae889319d53a7612d8ae899d72a046754e939d262d12742c8e11d093a6e54289570776173c6754e99829e36a264acbbf192a2a8c6194e979b5a1f7c64e4e95956a30ca749cc3917093a460808c9c9d1f2efc6194e8d815a25546754e8b88a20cb47304d3d823a34f42b58c7b18ca15442c48bc89d1329cc6db4e878bde36aa742ca490cee335a741c413178131d6497892d18e93a065208e689cff08d46574b179b562c5c7264c5b98b6326a73ec1a51c9939ee38b81a31cc139e652d8ccc9cef114419687751be539d64ab8b5c9ce71ba46c04e7187762a246754e6790c228145018e631ccd39be5028a0317aa39ac5884e6d972223ac7104bb5976a2fe4735c95f161939a6470884919ad399e6da8e6310c203bc6db8b0d14ba296c58480ad19ae24946754e658ef6)))) (q (q (ReplayFast.packedGroup 6 0x21ec6308e7b16e2255c7c98c3f140a280c18b8e1315162ed43068b2296e32d845b88bb5157a225c6258b4117f62e940058cf89d1730745018a0517563a2c78b8aeb1f261d1c43d8c5e9e2f30746598bab145228145018f17133616945da8039170a080455e8b949e2f30744e889a915fe2d345d58f9309f630fc5028a031e2e2ed47ce8c1d175630fc62a89571e753e76621860d18aa2cd47078b8c9e77280c5028e8b149e3e4c3a388df0a1a3d4c761827d161a338453f8b089e2f307473785a51725391e28a8d85851e286a56ac74712aa37e2659cbb7189613b27d0c6bd169a2bcc7c9853f0f923e845c1850f1c2e1d7c1848b9d196634c456a89cd196d2d364e889a909f62d346c286831885361660e8d85169a391c4e889a9175613ec5b28a29126a2d844fa8f17189213b45db8f3b1f2604a45148a0514060b8c22a8f9d17093cee79d8ac91bde2b244fa8f971eba18026f7cb851cc62fec55c8c7f1eba11e279dcc1d13a2361478b8c4909da2edc4d484fb126a2d845a68bab1f2604a45148a0514062ed479d8c11170a2ad46f74e63976e2dac7c9886113a226145028a03136226b47318f3111953c5e2cc8b4c9b0b391c6c24f5d99ee3d726c2cf93187e383c591cb8d1669368655d8da09d07292c0068a850ee63a0a5a6cc1d1cde2e4c5a68b231b09275601c8c609647266c4e889a909f630fc15285c318862cd460e8a03140a2eac7458f930e8e28a46238b230072312c2768bb7170a2af41008b949b0b30744e889a91cde2e4c5d584fb1b0a30747378b9313aa2bac78b4d859b0a310a4eacc1d169a39bc5c98bab16ca275473d8c4b17f539ee5028a031cf527564ea89d319f22cb46464b4d983a39bc5c98bab1f261d1c5028a03176a2dc44aa8b09161a2bac5d94fa58a2a0d5c6304b718b4a3e4c3a38a05140621ec6fc8c61161214545864c8f96822e124ebc4051b65391e49a8e4693b330745d58b0318963cee4e8898516ca26c44d684ed17f63cec5db8b6b1e61361661f8d850a1a3152723cc1d1352274427d8e4718862d845688bab1cde3e4c3a38a05140627644eb89d315d6323c4cd806913fa16645b88b930f163a2c6ae8e4b038e2bec4ab8c66991f2bac60e89d1135239bc5d584fb1c8e310c6c28b9316ca28145018c8f1cc63e946258bfa991f30744e889a91cde2eac27d8e47188636145c98b6115a2323c5a68f9f155637bc5538fa0991f30744e889a91cde2eac27d8e47188636145c98b6115a23e4c0948a29140a280c4eb89d3191e26a44e884fb1c8e2d845688a93149a2a8c4fa89a913a213ec6218f930d7a2a9c6b682e304022c9c3008b251b1e00445718ca711c633326b6cb071f2621844e88985145226c44d68b8516de38b470a8f311d11323e647878b080203ec5d28b731ada3e6c79686391cce2ed46088fa7160e27444c289b1135a3cec7988eaf16dd3e9e7168b8515760b8c7674fa59352274427d8b61169a3e947c9812914ee2d427d2cfa1156a37be4fa82e31bdd3e8e6d583291b3d3e865148b85176e312c2764f9f9f260c2c2cd8129145228145018a65156a2ae45568bb5182202045c28b05182e29545408031076630ec7304b4d983a2c1c4d489d109f62d845688b4d17563e4c0948985140a280c4d889ad1c2a3e7c55a8ab91f3a2dba7cfcb07136226b44d489d109f62d845688b4d130a38544fa8aab154e2dbc1718dee9f3b30445da4def964e2e945aa800b052226fe6d586af195d2aae4e48ad11536275c4e989b3191e100419f8bbf155636ac5298217137d2d364eb89d3156e2a4c6198b4d191d399e22a8abf18fd3cb64ef8f9310c227444c289b1135a38545b58e2d1e5a399c7328dee9e5b277c4d889ad04063cb27cdcf9310c22d947cc8c4b17f53e6609d8e889e5b097c6f74aa7983a2eac7c98129140a280c6088bb508aa29345538aa313ea2a6c63f85ff08f22d2465785cb19fe238c7968c5c9b0b28145018e8b1e2d391e60e89a913a213ec5b08ad1175639bc7c981291452281450189d713aa274c57582a50d062e4c78b8c8d09aa107c30d81dd174a2efc58d8b7d16e2323c55189e7164e31fc6198bb5182203a47234f1790f63e4c3a38c3f18d2255c62a4f3b9f2621845028a031e753e5e100850f168d3e5658a89d1130a26c44d68e6c9f2730745028a0317a22eaa709c9531506384a5e1c5cd0152286a591c5730b66317a67ccab9186537e62e78e10980f2b243068e4b183717fc63f4bc797b22e2427d4c2797be362458a88cf1bca309a478c8eb11e236247748b151e26309a787ca431e1d2e2e4cd89991b0238267818ba91c11277655a8dd10bde2fda60ecc1d13ba26a45c58bc697df22944efc6bf16d6277c5838bee983b307460d8cb5180e3b766fc8edc97632e244c2c985176226a24d5c9fd133a26ac67c8b23038e14bc4e74f919f222de45ef8b6316622cd45d44f919f062de47c88edf09223c740298d7111ae220c5bc8621178611244758f9314863c3c68a84fb1a122de44d489ad17b23e547cb8ae314f624d478b4f979f2e143c52189a9195a2ffc7938ad5173e306c6c28935042e2f1c6df826717162eac5fc827518b53e5e6178b3517513e565bc8f79166a2ea27c9ce09166a2ea27c8cb3518253c5e27d8bc716c227f45c58bab17f22b2444b8f171c353e3e6df8d7f0639) (ReplayFast.packedGroup 6 0x187c3748683177230fc6c14bfd82522ff475a844917562c2446788cd14e22454610807f0dc237840918a7d15c22e644aa8daf124230943c489d49c0b233c4668a71025237846bd8e5f04be080c6694e519712394275aca01175e2eaa5fec95f126a26a45388c210dc2300c0778bfd02522eb43d68de114423ad45c98e0506ba3d344ef8449169a27dc5c48bab16c2310c5fc8acd1e2e0a547338479170e0f947374f17930604a45d68bb116f22cec59a8ba897fb233c4668c210dc204a46f08d7b17fa20846694e6f93062de40948bad17623084029861f0d06360c59a8b9f1e862ee461fced51dbd3e4e4b08ceb175a2f1a730c96112c639824d9c28314f236ca7d0c92f125a31ca6facb751bea2f1a524c67714922f026cec9a913b62d8451e8b0f1711376e1e18d0513ee32ba4e8cae113a1308e52e8b509a7b23cc69e49219242308a6f6c6391bd92f9e5708aff17cd3dce4b08f7298b7085c62d4f5194ee3d426cac7331b29313656b8c4c9c1725847054b9584022e52517caff145d3db646d8f6c9c4f235c7134e019c023b727b5c8e114823daa767cabb1d9d239e4738dda97eb239c5fa4dd39346374a4cbc9971b39273e4cb89ce95db24c45764a17942e13ea5c4cb8909f53c8646b8f209cfb2edc73e4ed995223b625b3c99916cd399e5648e669ee32a447b84d6f948635ba777cab11ddd28ee1fc8a3a9caf027c72b4e478b4a391a4d8c4f513613b465248ed09dab236c76a4b4392ba2d0a746c32d1d192ed653b8b509efb0eec7be4f6991ae3da270cc9811c312d5e31e8cd69cdb39b458a4e2395220df47114a2397b2288c27d4b4d88922c245d54e05889237845d04f2f94523ba45db8b84945323ac5db8b8517bd37e64aa8df896cb2eec61b49a9930626a24c2c8b716fa31fa7cac5131b3d277e53a815d14412fbe12f82030276341c5f789a713bd39365578e4c996708d46824c95992a372a720c99b1c812d7e0a7899b0ae23c2a5eeca751b5d369e6d38bdd19152c1e0a98c6696172ac45854d87941a327a585cc5914721bc46458a9f1616313a60ec4611b812c2e56c8dc093a33084370812314fa308c78c8dae978f27445e34b8193a2163c5c08b0b188528f64e88a3c97272e4c60e4de19bc230724dac9d1136932e64e88cb893bf277c6c34b6f960e2dba65dc9d11975332e4e88cca999327446644a0793a2281a682c9d11a0932f64e88cbc99fb274467e4bd993a22f625f7cbef16bd2eae5d58c1c935b11044e8c98313a126c646b8a731d2d27464e889b1189613b45db8b6b135a32cc7ca8edf130a2d945148bfb1e5e2bac7024a2994522ad462584ed176e2dac7ca8cb31dbe27444c289b1135a2d345ab8e150f862ed40058ba50a1e368a5a6cc4b09da2edc5b58f9519663b7c5758e04976b3a545144e4b95a2392a502cba518353a7604f8e9c9a4f2af45648d2696af27444c289b1135a12442ad8b56945328a45028b85176e312c2764a038da6311a764ca7b0f8a3b22502cc1d175628145018bb51f422d325dac9b31769373e10b8daa927724ec49f8dce9cf304a473c8b50969b2d346598edf13523e4c0948c3f183a235c4e88e6f1f2613ec57d803917263c5c5328a5b199a2b8c49d8e4916c13c5e7c9812916a130fe2308dc09c932b244fa8f159e2a31fa5a6cf9516d62edc62584ec9f4330745d58a0514063e845da8b4d14b6392453b8cb313523e4c31089d1130a13ec61f89b1135a312c2768bb716d63e5470a8edf166a0a5408988d718862e3478b8b91144d39265148b85176e312c2764b9198122e425a6ca29169a3e4c0948b50969b2e145db8c4b09d93e867d08bb7189613b24d9ca791f2604a45a84e0591ae3e4c3108c569e2f18f47684fa19f2604a45148b8514f22d42659cc1d17563e4c0948a29140a280c6598fa1176a3c5c6088b849e2f30744e889a91cde3c5c5c98e051366080454c8a0514062eac7d08bb5169a13ec7248da1157618045d2870505ee3a2c4fa85990d06310c4ec89c91bce374c7798c7d1eba21ac7b74e8b983a27444d48e6f1e2e2e4c70282011c9236844c286011272340a779cad11de5381627d82e31c09392660e89d1135239bc78b8b9309f639244fa893516c139264e889a909f6392460e8e6f1e2e2e4c2cc8c1d1f4239bc78b8b93169a3e5c5d282f71d162b443418ca89d1732cc5b58f9713a218044d68985136238545218f93187e363c5718c5511be3332724c93516c13e867d08c1d13a226a449a8e49129213ec5b08e6f1e2e2e4c6598b6b169a3e4c0948985145226c44d68b8518963a2c60e84ed159211544fa89d1175613ec7318b649d173b2c70a4e49983a26a44e884fb126a2d845648e6f1e2e2e4c22a89f519662d345d58b6514523e845c28c4b09da398c6598b6b14523e845c289d11f2604a44c289b1135a38542308e489cc70a540898abf1886398c5fd8c330bde16647ae4fa1983a27444d48e6f1e2e2e4c27d893516c2115455e8b41040224e42cc84db174a17fc3008adb159227d45a68c3f166a3d745bc8c470c1a1f245c182b318863e845808c809b9f293c0948db31b82297452b81af1b9e234c6704f17945232cc78b8b851f2604a47804f179e2e30fc62a89a913a213ec74582a518853c5e60e89a913a213ec7458c431e2e2d345d58f930e8e2d945028a0312ae)) (q (ReplayFast.packedGroup 6 0x3a245758e549d7326a44c1812908922eb45d589d518421b844ef8bf91ef62e645c9890912d22f444fb8b890f5a37847a68c43158e03bc5d88e051a763ae44c189a9025211245d68bab13aa308437089df17f23dec5cc8b9312122e243d68de11e9a310c4b48bd1158e2ec45e3835d16f22dfc2768bb716d6362c702882106fe29045028f091a0e1a0c76f4eb998063ae45328a5b1696236466d8af51d46372425f8479195e32044f789e118ba2b8c6674b4b930604a44848bad1bc22f1c1ae8b7916fe13b45db8b6b176228147848e5f96d6362c68386831dbd3dee4d48983025211245d68bab13aa308437089df17f203bc6f08bc706ba2de45bf84ed176e38145c48bb100fe28847158db514ca29cc7bd8983135227540778c210dc236d45108a7314ca04a45d68bab12d22f4422489df17f22b1c6f08bc706ba2de45bf84ed176e38145c48bb100fe1eb46908d4b11d623e412f890b120e0fa46218e5f06ae33d45808c8f15f6318448d89510341397e5c9890919de396414a825d18fe3ba42ff8ba51cf93dee48e820306fe310c7bd8afb12122e4c1ab8c6112ae254c5b0889716262e145988d8917522c546c082a51dbd3dee4c189a902522eb45d589d512d22f445c4891d0406310c1bf88ed158e2ec46f08bc706ba2de45bf84ed176e2dac6c58e05140a3c246838d971dbe2d8c5c28b451c622d041fc81550c022e9458c85ff138a31fc2b78b869e13260c0948bad1bc22f1c1ae8b79052a31fc0038b7318522cd47704a0591ee28a47368e151dbe0a545028ece991f2dac6c58c810bfe001c5d28b73191e0a546fb8b371e5e3b3c76f4df795223c246fb4c8f9672323c6c44e5993062b1c5d68de1178e0d745bc8b7f09da2edc5d8890919de3a9414a8e5893ab260c4d48129175a37845e3835d16f22dfc2768bb71c0a2e245d58bb118421b843d68baf179227547bd8a411cbe2bd44b78e2b169604a46f087ad1792397c4ba896f17563084370812314fa240c4c189a918421b840948bad1bc21eb45e48e5f12de38ac4ba8bb11c0a27545e3835d16f22dfc2768bb71ef629045d58baf16d6362c5c4807f11d61dec7328b2907d2310c75b898315ea2dfc2768bb1052a3a9c57d887b18c13ade6838b39144a3b7c6c48999172a2e12481c91d11fe240c6da8eb714b23c625a5cb9312122d2c4d4812912122eb45c480ad12e2310a5a5c91d1cca097c1f48cef18860a54753ce0b1dbe39cc77489990c723a9a739cbb716c62e145a28ecf01ea2e942ff8c009c172edc5b58b151c4236245b18b85168a03d4600800716e61f0c6fb4e5f82522eb46f087ad17922eac61086e11af6397c48e877b13a2382c4c189a91cbe24740948bad1bc22f1c1ae8b7916fe13b45db8bb11c0a27547bd8a4117562ebc5c48e7304be0fa46218cef052a08d45a5893516c139ce4d4898302523dec4848bad17562ebc61086e11bc21eb45e48e5f123a1dec4e88bb11c0a27545e3835d16f22dfc2768bb714822e240918d111de239946d68f4d14b6310c73989a902522eb45c487ad1bc230843708e651e9a310c7bd8bab175e0a5411a8b4b126a2d82739cb391df2362465a8b63170a2d145a080f5174a17fc6408c011ce62b2c5798c41123d382e5c98b9912aa33b2692cd89162a3b7a677cb6b1b16341c59c8a251dbe36244cc8b951709247e5e0890c969727d45a54e8993062dac6c58d071df2235c46f8d810b323b7a72fc9a91ef627540948bad1bc21eb45e48bab175e38145c48c210dc235ec72f89a902522eb45c48e89130626a40948bad175623ac5c482031886247c6778b9917262ebc7bd837f11f62ec470289d51bc22f1c1ae8b7916fe13b45db8a410f5a2f240918d111a4a11544fa8e7f13ea115456484bf0f3633dc6c78b7d15c631fc705860d180e272a744c93516c1397e7788e5f02522eac61086e11a962e644aa8e891d6d397e5c9890912e2310c72d8e5f14ba296c676892519bd24264d48bad1712115449a8b6092e3260c4d48129175a2ec46f08bc706ba2de45bf84ed176e29045c48971135204a45d68b8913ea24d45b04971926a2d844ac85ff169208d4657495993062b245d68de1178e0d745bc8b7f09da2ec45fe8c81167203d47afcf5f1b1133be4c189a918421b840948bad1bc21eb45e489d117562ebc7bd8bc706ba2de45bf84ed171211246a58daf19de24a44ac895516c22e4c11a8455195e0a443cd8b5516fa39f45fe8d9693a329744b58dae923f04a447d88ed1bc21eb45e488cd14fa16f4167833917ea247c52f897113a1247e6a5891f0245301e4c18455180e243465a85991dc13dee0948de10f5a2f245d58c210dc211246a5812314fa35cc5fc8e2b14ea2a047bd8bf51b5e242448e88fb11fe247e68e891f19dd24760948de1119a1eb44678d2c9d1329746774b4b88aa399c5a58cae94832afc55e8b3919a72e146c449d5825237843d68bc918421b8453989d519a625ac6db4cd3825237843d68bc919a629045398c210dc2048c3d68a7d1de23a245fa896f1a3a247466f4cd3825223346f08c210dc235ec6298cd293ab04a44668de11af61d9c4108cd3919e334a61fca4f148634725fec2951ccd38164d48129175a2eac5c48e0518862ff45c9898302522eb46f08bc706ba2de45d88c2100a62cd45cf8f43187d24865bc8b9f187f) (q (ReplayFast.packedGroup 6 0x38a63e18e289c772ac471d497193363b8a594c983147a0d745bc8b7f09da2eb45d88a7314d23d7e7af8b38920728f41ae8b791b06240c47c8b2912e2247c5548bab1b0e25c42248bab123e2fe44ef811d1ae61b846bb890311f2348c5948aa918fa0b346034c7d930628f41ae8b7918f9361e5d78055180d2aa64c1844917562fe46b98a3d06ba2de45578abb155204743708d771a4631f66178b3517512aa64c1844917562fe453a8d73147a0d745bc8b7f09da38ac6db8b4516c6365a58fcd1d190a21145fa4c0791f22ca42248bab17f235cc6038ba505ee1c145aa83090a1e0e4c58f87c30856285471c8d37193e2aa454986c718fa102c0168bd113fe372a58fc44917562fe46b9898317ae29d4594850f14fa0e4c47c8a3d06ba2de45bf84ed1756112458f8983072628f41ae8b7901de277c14784c9023a1b846978d7715ee348c64f8343185e2cd45d44b1f9d6a2ebc5848a81163e38ac6db8d9716c62d141a18d871935301e5a089a914ea29f45d68b891756112449a8b6105c62e4c603893514ea29f407789df17ce0a8420e8b1f124a35fc5308a851b7e3452603ceb516122a046fc8955163e3c5c07c8dae963f293c46788cd1bc2047420e86e11a5a35dc5238d23163d247e4d4897112062ca42878a9914fa0e4c4bf8bad17122eac55e88d916820c245d28b9d17ae2da448f8b931732301c5a68e4915863ad456380ef06ae254c5b089391a4e2f2c4e0844b172201a47ca8c431b322b1c5008abd16822e942ff8705061234d43e1842b142a38f40258bbb190136666cc8cc51ca60d0c64d8c9f16022bdc6978a31023a38146da4bcb93062eb44818b29123e2e4c53e850f12e2236455e8b4106122c945d58b99169a392475a835701de2b0c5b48c07174a1c145eb8a99072628f41ae8b7909fa330c4dc82cd179636045628ba9040230bc47e8d37006214846a68ae519052e464c18a3d06ba2de46c08e35172a3b824a9cbad12062ca448f8b9314fa143c4b888d9157a2d041848b2517562e645a68e491d6a0d5c5618b69180e2a6447c8a3d06ba2de44a98c611e2e245c6618bcb1b0539265b4839311f22eac2248bd1161201544aa84fd122e3c5c43d8c609e2f293c46788cd1bc2157c4118d2d11ba30925a6cb2911b22af45a08ba50bfe2eb45d58b4d1306172c4818b2912e22af446c8b4106122da45d6891f1726301c5d58b99164a2e943828bd7153228f41ae8b7915863ad466180ef179636045628ba9040223f41508d7d15d639f25a6cbd1141639445648c8091fb2cc45b188f91c5636d46178eb71b2d2f2e4c18bad1756240c594891f17262e6451e835d16f2266c59a8bca980f260c5d58b990a1e29f41c988f9149e233c51e835d16f223346f084491252270c4e28c0709fa2bf4630855f104613dc6968d4d11ba309407c8db506fe23f45ca8ee1161227fc6c04c079306271451e835d16f22eac02a8bd1172a27fc6c08bcb9c6a3b8248fc8d9157a2d041848b690a1e0e4c5d5891f138627dc5e58bd0923f236455e8b4116aa0a445d285ff0c0233dc5d68bab195e08d45e88e511d462b1c6938c7f0aba01944e54971930628f41ae8b7912e22d8c5988b35175125c651e835d16f22cd44818afb1652260c5d68bb11b122c5451e835d16f2360c4b883931f2e08044cd8b250022329a4b8cedf14be38d2594c983165228f41ae8b7916692ca65d48b291ef13a9e4c18a3d06ba2de45b18b31166a2ea271dc2d7059a10ac4cd86391c76390251dc99b14753ade1668f39153e3bba71dcded0bea2a7c71d4b2993aa2d3a481c983175a28f41ae8b7917622cd47044d8581023612667ca771b6527be51e835d16f22cd2597c6af06522cbc65748d9975a225c72849cf93f227245d68b49195e172c7288f8b00fa31725f0c2351c7e2f8465749a3933e268c6804d239a4629bc6f080310766321452a8a8118762f226aecd671aba071c29789ce93a327f45688d8c9e330b8c7284a5f93522eb45c48bab1cb62e6462186e9172523f653e88ff11fa346452f8f1913a13e5656683e513fe2b0c55e88971d4637243008f951f152d2e12f8e64963f2fd468e4e7d90f6317a5e7c98313522eb45d48b3116c62ec47a1893717122bac374859905a2310c76f88d7166e2f3c5238c571106342468b8d15052636fa5e7cbad16622d8c76f8b3711ae28f41ae8bb1119a2e3c72a81010b7234a46958bcf1cfa1e8c58f4e7d97722e7a59bcbad176218f43528b8e9e1310ac5e2491d8d8a36546704e69948e080c7344a3d975a37845e34b0f961e24d451e4e6d9dbe26047364eb99726285c5878bd89ca339444d44f7b92d22f445d54e05919e23344b1825f040633424eac983135204a45d68bab13aa25a45e88bb11bc22f1c1ae8b7916fe13b45db8b6b1b1638145c48c210dc211243d689df17f23dec7a68b9918862e4c75c891d18a6290478483e91cb2097459b86831dbd3c264d4898302522eb45d88e0508922eac4ea8c210dc2277c5fc8de1178e0d745bc8b7f09da2edc75c891d18a629047bd8b99172624245c487ad1e9a310c4b48bd1158e014c6018f09130626a475c8129175a2eac4ea896917a23dec5cc8b9313ee2e243d68de11e9a310c2248c210dc2277c5fc8ac7178e0d745bc8b7f09da17fc23c8ba5170e097473e8ee89e1331fc14a8cef1d13) (ReplayFast.packedGroup 6 0x2ea47048ef9185e18e45488efe9adf28f41ae8b791b062f3e5d68bcf1ca13d264c18f4913de2ea27a4cf4911f23bdc5d68bb11bc22cc459d8b6314862e3c49588dd00f635bc66f8293015a339c7a78c2f0686240c5d68ef717623d2459d88f916622d8c5c7892b11ba01ec6b78a4319be0a4c6f080ad19ce3d3c6178eab116e2df462c8bbf05ae2ab42248bab16122bd453b814f149e313c5508a531a762ab45d68bab08922bcc0408bf91b9631fc4f18e509a7731e43f18d3b1846351a7a7ca771486293c61c8f4f04e2048c6bd8d4b1a12145c6df8cad18f2250449f81bd074e30fc671855504fa33d27a4c903181a28f41ae8b790c722d7c6c14c0d93063bdc4818bad17622eac2248c0d156e3d2447c814f085626bc2f788b7177e316451c8bed14b629e45358bf9167a2ea47708b31185e235c5b182d7189e2e3c59b8c5b15422a7c07a8c8b17a2394409389fb1b1a33747514bed97da260c7a489a71dee3b7c7958e331dd22d8c4f78eda97db260c5d68a3d06ba2de45d88b351e853d264c18bad17623d247a18a3d06ba2de459a4f49981a3b7c51e835d16f22cd47a44e3391ae293c4958a470c7a327462b8e330d8a34545f68d169e93260c46b8ef712062eb45d88a3d06ba2de45d58de108922ea47048f0316622d8c5ef8b371d223d247c48c2f14f20b5c2d38eab18b62fe42f780f51b06388c5e84c0d93063bdc51e835d175a2ec46f08f8297db36546124ef7930626a44818bad147a0d745bc8b7f09da2edc5c48bab1762112477b89a711f22fb45328ab7156a2ae45c28bf91b122e3c58a8b39148e303476f8f67186a260c6068a3d06ba2de44818bed156a2c4c5988ba91b0232d455b8ef7029e36a42f78a6d05fd30d66218081186a31e2606c983135228f41ae8b79175a240c5f68ab516262cc45d48d81171230344c18449175a2eac4818bed15722fe451e835d16f22ad45898b311752360477b8599172623e45d88b7f09da2edc5c28b8f11ba2adc6c48b3900f639dc6bf4c0d854a310a5f6c98313523bdc4d38903175a28f41ae8b7916fe13b45db8b6b17122ec45f68c43181a2f6c03d87c51dd2388477e4bdb930626a46068bad17122fb46218bdb1dee269c4818bb1147a0d745bc8b7f09da2edc5b58d8b144a2ce4683863d1b123bf677e8ede981b26a44c18c0d00162e946138bad17122fb46218bdb1dee2ec451e835d16f22eac2248da316822bec46c8bf91e4223e44678bab119a37842248a43010229ec63c83a10fc6196c6968d3f11ba345c0568b091792273c6c24f2196762cd45d44da39626260c5988ba9147a0d745bc8b34986b291c46e892b149e1f8c28b865b182a28fc68b8c57193a36543628d44981b240c77b814f181935fe53d80811486169463c87e30a2e34fc6bf8a3f186a32645418dbe984f28f41ae8b791b052fb64c18bdb12063bdc0a78393147a0d745bc8bad17622fb400585ef05fe2e9478f8c2712063bdc0a78bed00162e945df82ff0bde2f6c1c98a3d06ba2de45d68bab196a36041528a6d0a1e368c4c48ea108162f444ff83e51b962b347284c2797522cc459d8f7916c6143c6d189891d42360c5d68bb1134e240c47c8c271ece290c51e8f2118a22e7a536c983147a240c77b814f07263c7c62888f9134e2eb41ae8b7916fe13b45db8bb1170a2c4c6c48b8f162a2ce446e8a471dbe3d9c7908c9f06862d145368f270a2e305476b4f21975611242058bd113fe0f947518f2117f2145c7944bdb9306240c77b8a3d17b62c4c5988ba906ba2de459a4b3d947a0d745bc8b34939f240c5d68bab08921f842288bf917262b1c48489ce9def260c77b8ba9147a0d745bc8b3491e3240c55b8a911ba217bc6194ef792062eb45d88b311ef22d8c55a8e1917be3bdc78988f1167a2e940058f911f023c740298d711e1e30bc10b8bec9f23260c4818b331df12cf64c18f7912062eb45988b631c323c4c77b850f17623bec5708a3d06ba2de46f08b3d1df23e446c14903930628f41ae8b791dee304c4818e3514be360a481c9831dee304c4ea8bad17623d0c5d48903134e28f41ae8b791dbe1af45c58c7d149a290c77c8f770c723de46538c3900223dd46174c7d93062eb45d88ef71e863b7c4c18ef718262ea463e8f7913aa2d3a5b3ca9501ae2d9a63ec9a9175a28f41ae8b79171231f44c18ef712063ddc77c8a3d06ba301c0738b9f121a260c5d68bb11206269c77b8ba916622d8c5ef8c131eee3be462986e11ae21d9c5398a9915822eac2248aef152a31dc4c18bad1762240c4d38ef717522cc45b18bdf18263ddc77c8c53083a04745398a3d14fa293c5d5844915ba2abc5fa8b271a3a2e9453385ff15d62aa40408bf911b2324a554c9831dee304c5d68bab1cb62ec448189a717522cc45b18bdf18a63534046841d1a2604743b388f7155225cc6324c77985e11bc63b808117f22af470b8acb1b0e1802603c9831dee304c5d68bab1cb62ec448189a717522cc45b18bdf1eee3be46298d4d011a1b846b8876714e631dc4878aeb18f531f662182a51b05361e6e98d0099272bcc4478c9304ea31427b8cb151dbe1af47b84aa99bc236ec6388bc8923f1b846bb811d1bc229d450d8c9915020a3c5e44f71962a2ce47b88ede9def28f41ae8b7916693b1e5488ec71ded240e4c18903182628f41ae8b791669))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1471b8c1f188229346bc4cd993aa30e466c8bad175610747158d73171224d477b8ac9006237746218a691de20ce46a584bd0dea28f41ae8b7916fe13b45db8b6b176224147a28cdf1bf924165d68bb1147a0d745bc8b7f09da2edc5208b891886011447c8905191e2c0450e4cd9883a3bc45d68b891bba310c6a58a3d06ba2de45bf84ed176e2dac5d88c5309ea378c3418ede9a9710745d68a3d06ba2de45bf84ed176e2e245d58bb11a9635cc5cc8e5b1726310c66c8ef110420dfc7288d3b17fa397a66ccbad1756352c6b98b9917262e2472d8c43147a0d745bc8b7f09da2edc5d88cd91756352c6b98b991cb62c0c280841d13aa240c5388d25175a2eac5cc8b931712396c621837f1dc134966018dad0c8e25742938db1122a240c4708a7d10c635145238cda99b33364410837f148234945e88e51175a2ec451e835d16f22dfc2768bb71482242469d895899b32eb45d58d7317322e4c5c48e5b188628f41ae8b79176233645398e511a762ff459d8b35175133665d58d731732396c581890311c2140420e8a7d1806191c293896b19b134ee56489090bfe11e45a486e91a75337e14a89091592399c2ff84790dd22d2469d4cd9949e291c66c8cdf17ea298a770ca3d06ba2de43418b351dc1352e47b8823083a27545d68a3d06ba2de45bf84ed176e2dac5c48bab176211247158ebd18862d0c410837f1a9636bc5108adf1d6a2ebc5848a291a9623ec47f88ed14fa2eac4818449197e2fe45408ebb1bb2293c6a84a299c3239b470a8a29175a37e43418b9294532fe414a8a29147a0d745bc8b7f09da2b6c46c8e7294532d445144cbf88160dfc4758a3d06ba2de45bf84ed197e2d8c7a08b44997f2eb45d88d891b2e2c5414a8edf085632fa7a0c40b06fe23ac7a08b6316622ea451e835d16f22cd27a0cbad176236246cb8b15052a1bc476f8cbf87f232fc6144d4b86fe23ac51e835d16f22dfc2768bad17562ec42248a7514e22fe46a58449175a2eac53a8bf914e229941bf882112063ad46928b9312ae0d5c5758c689a972f446a58d8917be365c58a840b052a3b7c1fc8c291e8210ac3e78b13193e22145a24d4b96c62cc45d48a3d06ba2de459a4d4788922eb45d58a7517f229945d88d891b2e2c5414a8edf18fe30a45b980069a4b2b1c5d68a3d06ba2de45bf84ed176e2dac5d88909140a397c14a8c7f000e2dcc5d38c29170a34925a1cbab120611246db8db5168603bc75a8b089d7b240c6f0884904063af2611c5f500222f5c51c8eb69a5318e435e8999194d37ae55c8e3e9a772eac4fa8caf1eba08d45678bd094a72fec59d491f96062eac4ef8d73123d2f9e55a89f705c62d045d28b5500160a446d586af195d25de64c897718d93a9e5d68bb116723a9c6c44acf959e1d945c34eff975a3ad44818b89175611244ab8eff17ce3b145fc8e7d1886294c7218a3d06ba2de45cf8d3b1206255c5d68eb506ae145463084f71a92208c2af8a3d06ba2de45d88b3517523d0c61781551bd6240c46f88cf1a1a34a44ab8a3d06ba23346f082011e963b7c486815318ae3b545678765167e2e5c6968e9511fe17bc4f782089bd737ac5d2800b1d2934ee59a8c1294a7240c4ab83570a2a318403f8d771a46157a73ec90312ae3ad41ab844917563b145fc851518c2157c4668de11cfa3ad42248bab1d8a2fe4481884911c223ac495895706ae1454630807f1aee157c4118a471e2e345c1478e47050e03e46974e7d919e34b44178551051e34ba762ceff1d6a240c4ab8be716c223c47214f4f92062eb45d88c6518f621242a88b8e930723346f080d9130523c646c88f1147a0d745bc8b3491e3304c5a08ba500163a52721ca3d06ba2de45898b31166a2ea25b0ca3d06ba2de455c8abd1f0e2c4a4c1c07b1a592f9e0778be6935326a44c18ae3157e2b1c4818a3d06ba2de45d68b89062e2d844fd8d6f1e2a23645898b351c853e0e0898f149c13260c7044f8793063e1a7b0c9831ec13d0e4c18f429e07260c7814ee193063b8277cc9831df12d6e5ad89a89893260c6244c43988626a25bfc98316fd331e4c18cc697e7260c5f94d039306340a4f0c98313c13bde5b089a89897260c6254ba993062ea2609c983182535be4818a3d06ba044c6204d839526392c034878b19213bfe48189571d6a0d5c77f8aeb16b93bfe03f8c211b65240e4d48bad1712240c77f8c431b06053c6b78da9051a17bc77b89ef159a394277bc9a91dee2eb45c48eff1886360c6b786e9172600e447c8bab08922c2453f89551f0601fc78b8c21035e37027c1c9a9175a2e2477f8c431ade1ba45c9844917562c244aa8ef700722bac43d8b5c93df27fc5c34d83947a0d745bc8d831352260c4f78903175a2e2477f8c431dee25fc4be8a3d06ba2ec46f0828d1f062ccc2f78cfd133a23c26b7ca3d06ba2de46c14f49829e36a2606cbe30efa3c8a4f7ca3d13de0d745bc8d8293df26a45d68b891dfe0a946214eff9dfe30844f78c0d1dee28f41ae8b79175a00e45c98f491add2f3e5988b63171d3bfe5d68a3d06ba2de46068ef71dfe00e45c98f49179e360a77fc9ef00fe2eb46f087ad1dfe2eb451e835d16f230346c08f4f0f5a01fc6f08ec515d639f27a7c59917253bfe6b78b931d8a2bac73e4f498b3236024f7cef7199e3ccc4f789831e9230344818bad1762) (ReplayFast.packedGroup 6 0x1c0459a8b9f121a314477c8a450e6a29cc62987671d6535c62248bab17f233644818de11af2047415086e11a9a34846b88d751aee31ac4ae8d1f01de2fd4264828f19ea2eb4481895d171233646f0891b1886352c5c988cd124a33646f08d1f051e13240778a7506ee243c489890b0342252448f8c85185a2a146568ca0924b346c2248bad1756240c4ae8b091712256c77b8acd124a291c51e835d12062a0c3b28c41147d31ae6bc8d4d08922eb45d58bf91712310c4818c6b1c0e23ac66c8d1312be366c6de8cd91e96240a6cdc77b1a9a33646868d0b12062334264828f19ea18cc5cb8d9b11be2bac1044e079d6a381c7bf8af5147a0d747a38a3d06ba2de459a4f47973e24345d68bb111f238245d48b3116c636247a182a1182a3d1c76f8f710d7a3d445b382011ef131ae6bc8449175a2eac5fc8b891886336448188cd1bc2346c6358f7b12022754608490192022b3477b88e1148e0c5c68a490192022eb46a58b931ef6240c4708cd91a1a2a0c1f28765163d31ae5d589031bc23ad468f85271c0d2fd64ea8c109b372e6c4814cb19a1e34445e0844d15da32c258fca3d06ba240c5758c4107092a0e4fb8ac311ee372c5c38dc9097e2a0c58f8d9b05c6172c6574b1f975a3942541ca3d06ba2de45898b31166a2ea2480cbad1a962e4c7bd89f71586240c47088f719b229f45c48af5149e309448b890114ce2a0c6e58dc91b363bda480cbad1a962e4c7bd89f715ea293c48080ef0dc235dc6a6811d14ea336453e8a63163e2fd457d884518d62bcc6768bad159a3942676cb870c3612fc6578afd19ea2bdc6464d9b9536271c37486831b3535e62248bab17f229d466c8903119a37846bc89df1b6e1dec68f8d1b12ba2a0447f8d189a9733645d58903119a378422489571a9613dc6be8d4d19da2b6c6a584f71a9a38ac481895719b229f45d68a3d06ba2de45bf84ed176e2ec452788df16b2309473289d514e200e47b18dae9ccb2e145898e651b122d144758c53162a289c59c8ab30b4e3a2476f8a91191628843824e659a9613dc6a688cf1cca3364527890312ae29f446f8c2515b6385446688cf1bc2346c47f8a471206237c4ab8a3d06ba2de45bf84ed176e2eac2248a5d14e234645c28b091b2e26a46a74e1581f236ba676cbf91af2277c3bd8d1f150233b429388cf1a3528866028d289ccb33644668de11cc92b6e6a584f71a9a33644668de1119e39946a584f716b2293c46788d9157a2b6c6a6890312ae33644668de1144225fc4be88d9157a23e46298e15052a38dc0038b731bee26d270acbad176228f41ae8b7916fe13b45db8b6b1b1638546838edf13322e52510cd1b148e28845d68bb1147a0d745bc8b7f09da2edc5b588cf119a378468d882111fe236455e8adb1756112452e8d1916122b1c5028d4716c62cc459a8ba8944320842af8bad09ee35347158bf519b229f451e835d16f22dfc2768bb716d62eac5d88daf1442347456f8baf14ce32fc5024e659cca2d0c68d4b5999b2293c481895714fa237c61288cf119a37840a98b5906fe0fa468d4b599a9a35245ac84b11b69352e481895710f62bac6344f59947a0d745d589030892299c5658ac7121a2c241dd8d1899b32eb45d58903104633645c9895717323d6457d887b18c13d6620e8bad175633645c98b991c563d646a58bb1147a0d745bc8b7f09da2edc5b58d8b1712351447c8c530ef62d2c73283e91ebe36bc6218a71165228f41ae8b79175a2ec414a8e37000e2dcc6fb8b351c112ca65128b391a0e2ca46c48edf05ae2e1410086bd13322c626a2cbad147a0d745bc8d4b17622e3c5b18b31166a2ea271bc295175a31fc5648e5099b33d644848d4b119e275453e8bab120623346f0844919b224545388e3701de1dec75a8cd11612237c4ae8d4510c636c271bccd914e2352c20e8bad17122eac6bc8daf1cb6310c71b8c531d4e337c7284e37975a28f41ae8b7917622e3c5b18b31166a2ea27accd4b119e107448188cd1bc235e43bd88f519a2293c46f8f589ebf28f41ae8b7916fe13b45d68bb1157e2acc7af4e89852a3a9a66ccbad147a0d745bc8d4b083a2ec466c8c53171e2d8c5988b35175133666a588cf14fa2eac48188cd1bc2112466c88db1d1203bc3bd8eb519a22c24527895d01f23512744ce89175a2e2471b8f57188610746bc8cdf1ca13d6653e89031bc203bc07c8f5919d13a2666c8bad1c6e352c4418bb1147a0d745bc8b7f09da2edc5b58e891bf933665d68b891c6e3d5c6218cd9147a0d745bc8b7f09da2edc6a5841d176224143bd8dad1af229946778295120a23e45d68a3d06ba2de45bf84ed176e2dac5d58bb10d063b7c7368e0b17a2097472c4905975a28f41ae8b7916fe13b45db8b6b1762378c3418ede9eaf352c467841d1756240c4668de11cb62d2c6db8db511ea29740778f569c6f33646a5841d175a28f41ae8b7916fe13b45db8b6b17122eac5d88e37120a352c66c8e37175a28f41ae8b7916fe13b45db84bd083a2ec457c80450ef635e45208cef19be3942482cc431cb62d2c6f18b8f1bfa3b7c5b18b8512fa25fc5a28abb16822e9471e8f77197135e65d5844917f235cc5ee4e37975a28f41ae8b7916fe13b45db8b6b119e2e245d88903119a378446d83e908662e3c66a8dfd18862d8c5c28b4515762d043e185a7174a)) (q (ReplayFast.packedGroup 6 0x29945b080391d892ebe5d68b89150e310c6b98a3d06ba2de45d58449175e3dec28a8bf914d62bec01c8cf9166a304a535cbaf1ef63bfc2248bad175614545fc8b89150e310c6b98a6b1a2933e66b98b61158e28f41ae890319f231fc7a58e2e91e33bfc5328d7311e134567bd8eff14ca35cc4788e4299f3001c5df8cf894d728f41ae8b79175a2ec45358a77166a2ea46098c2f1676169c14a8d1505962c747554d159206237c52d8a65147a0d746458a93188234525d7cde1175a347c5d58baf17122a1c6218d73126a3bdc4858039175a2eac5d78b89150e310c6b98de11a3e24d477b890b10f6240c4ab8f01184201fc5758b5c9f0f2efc6f5490b88922eac2e78bf9159228f41ae8b7912062d8446c890b001a38bc63f85ff000e2e945df8e3f1f0e2d04589490b88922eac2e78bf9121623646878d11147a0d744818d0d1836292c7b94d0d92de3434685890312ae23347b286430f022e5a485c8df1205306e7178c1a91b328f41ae8b7911b138be3068e2e98372b244858c1a95d3027c5744a879bc22a1c228832d1a3d2a1e481850d150e37842c48d1f119a233c4248d1b06ae255c76185511afa20bc679826d08922eac5848d4901b231ec73e88cd119e378448188491a36036428685891a3e255c761855f1a42296452b85a1184a1b1451b4e7d928a39f26a4ca87147a0d745bc8b35120614346f08bad0b12347c46688cf1092346c4ab8ec31a4213dc6a488f915ea2ec45d48e0916622d8c6c48f71166e3952690c8df12052a1e481850d12ae37845438d1f1d8613dc46788cd1a42346c4708c2b120623344678de11a42346c495850d12ae2a1c68f8ec31e2e23344678de11a42346c48188e10a1a255c5438d1f1d86157c1ab8d0d1a163d6c483894f0d3e03e46974907972e2e6c1044f5b919a233c6f08d211a3601ec481850d12ae2a1c68f8ec31afa157c69583571eb613dc2248bab1612342c6b98907172e1a7c57484b119e60a3c29089451dfe3c046a949079206255c2868d0d119a233c6f08d211a3623845cd82089857291c6154d21920614344ab8de1150e347c7618d7d04da157c6958d2106ae343468588cd105e15446318cf3120e25444a78ae903422e5c5cd891904112a1e54389030a1a255c68c887b18d235f4136807f1aea157c5448a811a1623346b78c651a56233c74e825b0566318c4c18ca29adf2e5c5cd8d6e950f240c4ab8d1914ba2a1c6f0850d10f63d6c58d89030a1a255c68c8a8710f631a46be826d0abe34ac6a08bad17123bdc2248bab15022fe45448a6714c2259c6858d73119e28f41ae88cd1bc22bec01c894716c2336c68d8e57172e35bc4fe8c6515e631fc2ff8c0118b92c6e60c8c691afa09b46a0844917562a045fc8a8914ce29844b38d73119e28f41ae8b79119a346c66d88d991b22cd45898ba9166130662308c189217392c4868b9e98cb31944858c729adf343446f820899b72d845d68b891dee2be46868d0b147a0d7448188cd11ee238466d807b1ade2e5c58d835d15e631cc3af8e5b0f9238ba58dcc7f0bfe001c23c8bbf163633ec75e8bad147a0d745bc8b7f1762240c7258ae7070a2b8c6488a9317ee294a75ec90d173d35be5d68b891dee34345d88a3d06ba2de45bf8903041210d44fe8ae318ba002c2ff8c7f1ade2cec6198bfa9cb731445cf4d73975a2eac4818d731cb63af41508b991a7a35cc66c88cf120623346f08d171a9a02343708d751a7a35e45818bab1ae6396c66c89031bc21dec12f8f7d1ae6097c0468d3d1756396c2a88aeb18c53df668f8f7d1d76298475883e1121e2bac6328e4f19453ac669e8bab1ae6396c5758c629a2f346c4708203148e345a5cccd7d172621ec7a94ebd975635cc72d8cd9119e23346f08b4b1d7a346a600c0691c5d34f66bc8909175635cc72d8cd9119e240c4668de108922bd42c486fd10922c2468f8d1b13ee3a9407785511696097c69e84bf08f204745798c01160234bc57e8cae9af32eac6b98e5b19b2233c48188cd1bc211245fc8d791a9a2e6468d877b1d62162468f85511a953ac66b98bab1cb611245fc88cf1af21dec6a68cd91d6215446a5c4c9051e33d2758cbab1206378475a8eb11a3d2e666b98cd9120623844248203148e345a6b9c8cf175a2e245d58c431ae62eac5cc8d4a9ae72e4c6b98bad1712310c4818bf511c223ac66c8a3d06ba2de45d58de10892242460a8a4717d23ab44108d170a4e337c5848479158e31fc55e8b1316622cd45d44be997ea291c4848bad1712310c48188e119b22ec45f48ba91e862cec55f8e370d0611e476f8cdf06fe345a6b9cd731ae1337e5d5890308922bd42938ea516112fa651e835d16f22cd260ac60d1206238451e835d148e310468a4bf5975a2e246218bab17ea35cc5cc8b93182a2eb45f48cdf1ca12fa65d68bb1119a233c66c8de11a362fa451e835d16f22dfc2768bb70ef6240c46d81011bbe29044848ef9167232d46c48b8516822e942ff8c6b1d6631fa60acbad17562e645c98bad1762305451e835d16f22cd260acf430d063b7a5fac8cd119e33646f08d1b0ef62eb45c48c431206237c5fa83e91b6a0a8460a8aeb1e6d2fd65d68d4b17262ec451e835d16f21a0c76f8b351e8531ae6878d11147a0d745d5890308922b2c563890d161200345258f729d670d745bc8af30c1a) (q (ReplayFast.packedGroup 6 0x2445194e8796262cc46258bfa9c8f2e345bc835d15e62eac5158bc716ea2f545ec8a2317d6391c5868e8713f62b345428af3175628ac5e38a3d061628b46ab8afb05c625dc5328a5b14f629e453a8b391b122e140068e2d1dd62bd47478dca9d0f2de41ae8bab14562f1c5ec8beb1c8e2f545868a23159a2dd451e8861025230444ef8e8715f636a45df86e918aa304c5d48c33156a3de2743cb7906ba2eac5158bc716ea2f545ec8beb161a28f443089df144627ec542830b145a25dc5328a6f14f62ce459d8d8917522d8c6258c5509da2fec5878b45042e3a1a6ebca2d167236244678bab14562f1c5ba8a85147a091c63789f715da05f462584ed176e2e1453c8915861624540da8ce518da0ecc6eb4bd1989613b45db8a45147a079c5168b13170a2cc46c48ba9119a003458a8bff18f2315447a855b121127de4fa82e3156a2f82484c2a51dbd240e6258bfa950f29d400f8b049f0b06d45898c4b1f09355e4fd8acd0dd215bc6e68d57139636425d6c5991dbd391e51e830b1cd6259c75c8bab14562f1c5d08b751c8e2c32515ca4b14552d8651e8bc714462b545ba4b0f959a0f945c34da993f606cc6e58d8d07ca36a2735cbab1cc22f1c5118e6b17a939465878e509de335cc4308ef09d8f26743508ec69ae735cc5b08ab9175a001c5df8c32975b2d8455c8bad150e2e4c4818b4912122eac4fb8bd11e3232045648e5093ef2d8455c89f712072d840058d73157230ca6b9cd73147a0d745bc8b35182527de5d68a8717262d8456389f71212240c5a48d63195e2e6c3578e51137e2ddc4e580071b9601945fc4f19975a2a1c5c98b611212282c72889f5195d2fe65d68a8717262d844848c7f159239425b0cbad150e2e4c6b98b6117f22ea46098f791e322ad468f4bf9947a0d745bc8b3496c32d840918449175630445fc4f19975a3c625b0cb61147a0d745bc8b09147a0d747628b61175a2a1c5c98d7318262ad47378e5096132c4c5988b351751274603489d096c311245d68bab17f2240c5b08b09182230840298b89150e2e4c7668c43147a0d745bc8bb1166a3d0c4904e6f9752347c1718f789d8b2de459a4ecd92ba3b325b0ca3d06ba2de45b081b5166a3b126d4c76513953ad65668a9b15863ad45c385ef1b513ad64db8cff0bde36a25bbcbbf1b512d865d68b8916c22ddc75a8a3d06ba2de47378c431a222adc6f08b35175134465b08d1112062eb45c48e6f18863a0c5d68eb50fc20a3c5bb8b61147a0d745bc8bb1173e2cd44868ba91d8a2cc46bd8c109bc32eb45d88b3116762d8c6f049bf98ba363c00584bf137d35ee5b187ad1af636246f087af1672348c50d8b33152630bc57988b70b4e28e46454e6f975a2a1c5c98a3d06ba2de43748b351d8a39bc6084b779ae628f41ae8b79166a304a6f0c7e1119e240c4668de116ee02041b38d7713061ae47b58f4f1a361bf46384b618246304451e835d16f22cd47624b778fc23612762cbad150e2e4c6b98ba918263de45f38e50950f2eac481844912ae2a1c4118ec51d6a2ddc4818ec51d6a255c543882316c22bac5174b7797f216947d24b619d8a2d846b98afb00722ddc5d48c131ef22d045d2800b1d293b16543882312062eb45c48bab08922c2476285cf0b4a2eba762cbf91d8a2eb45d58bd1150e048c6b98bb111b228f41ae8b79166923665d48c13157230cc45b8a3911b200e46678f33167630bc14a87d5161637dc70448d99572236468f4ec59886143443d8c0e975f2a1c411890312ae21ec6304d1f9752347a543c90312ae2eb45c48bab08922a1c6218baf1d8a346457d80390b4a2fe455c8cf917a22c2475f8da708922eac2d28bf90072240c4ab8cb51eb23e1a6d3cba91a3f3de45a08ba500163a5275fc3bb1d7d34665d7890312ae378468c8d1f06ae318403f8c2108922eac5848da717f223c460e8e429a333b142248bad1756369c5fc8b89150e310c5d7890312ae259c5e88d1914ba299c544887b18c201fc6108c191f0d346648189571a320c5c5284d1988922eb45d58da717f22e2477b8ac91206255c5d78d1907762bd44b38bd11d8a2ae45438c43147a0d747178c8d1c7d3e1e55c8a3d06ba38bc46c8c7f1f0e001a646cab9116e2c745be87ab186e28346464da7975e240c4ab8e11175a2e245438c431d8a2ebc4818957147a0d745d584491b4e2eb45c48a8718863b1451e835d16f22eac2248eff15ea233c5d58903119a37844b383bb0a4e2f4468d8f7b193201fc6bb8bad17122a1c6218baf147a0d745328a7b14de34ac5798a1b173e243410680a918a132665d7890307762a0453f807f1aee157c5438c85193215e469188cf00fe37546ba8c3f19413bfe5848eff14ba29e45dc8af51206255c51e835d175a2e2474a85ef173e3cbc5c38acf159a243477b825514a12ee65898b31166a2ea26d3cda716123bfc52e8a5b17723a542f78b9f1e5e2b3c486800d19612ee651e835d16f229e45898b31166a2ea26d3ca811a313cbe5d689fb1ca134ae7628bad11f228f41ae8b7916fe13b45db8bb11a562e145898f2f1b122d1459c87d50b4e2a446d34d2b8abe34ac5d68b89150e310c7628a3d06ba3a5458e87ab191a2bdc3cb81c315d621ec5cf8c5117720acc5744f7b80fe30846084ec59ae6304c51e835d16f22cd25bbca3d06ba2de45bb4b619ae6) (ReplayFast.packedGroup 6 0x2bac62b4bcf93021dec5e74f0793023d0c5d48f071f1e304c55b89b3141e26844c08d731e863b7c7838ba91f1e304c61c8c2f05ae169c62d8eab001617bc10b88b718b23bbc49d88d716622d8c48e8aa1156e3b945278c1d15f62bac59f8bcd171e195c362892b148e2db46708ccd12522b8c62e8ef716b60a5454049b39ef22cac5d2800b186524ee4c08d73141e2d2446b8937127626cc4f08ccd106627b43608a5b1bb62dd44eb8b92983b283c60e491d93422604604863d171d3e3e4c08edf06fe0fa45c78b3116c53c1e4c089a117522cec7a18edf16622d8c47f88d715d6315a79fcc891ae63cfc52188d7149e29ec63c82671f1e3c1a64ec9a11ae6291c46e8ccd149e24ac31e8cd718ae247464e4b0593022afc55e8b6f1bf92a065ba8b8891df260447788f31bc53b266448a431d912d5e6b988d71092291c5ab4beb92c610cc6c84c9795a2325a6e9cdd317a936164f489eb13ce3a8c6d480651955340651e8bd515f60b8c50d8a170a2a173c6e9cb11161933464fc8cae92cb259466849918016053c6d54c0b930235cc77d8b3b1ed23b7a51ec30b1ae526f63a38d729a8720246b94e61848e35ca63ac3d11ae5258e4308d7292c3166c6b94a0f825235ca644c1e71ae526863108d72933f267c4d08c88992b239c5314f55977e2cca4bdc11d01d6318c4bd8db493ff0df44ce8c3313fe3d542f749ff93fe26741be8c949c032ae46194f0d9e1a17ba63dcab518f626047008ab51b29380670d88970fca2fca63dc2ff186536565d2800b18653c1e495862118ae327466b86c519c2365478348ff930212442ad8b8e95c32adc6194b0792ae2c1a614cd29185238626e2c99d1b892b4e0038b73085628527b3c981149e35cc3108ee91b1224ac46e8b151dbe3d9c67086c519392f1631c8b5f1ae620241e8842b178a2a4c1c989af0016301465388e3138a2f8c45b8a3918521df45758af315a6233c4668af7177e23e456b8ae1170223fc5b18b31175232d463d8e01135e22dc51c8c2917c60e4c0058c050efa2e0431c8b5f1ae6202465389c513822bac579842b178a2b4c6b48d61177e23e456b8ae11db2283c477896112c631d4730834b107e103c5d18d4315fe0e1a507c14f0726288c1968e6b141e053c4e48571137a0d7451e8bd9124e2a6c5e38eb917aa27d4605800b0bde0bfc5df8c0516920b5c287898b132239046e98683193e2e043b88caf15f6279422a8df51a020d7451e830b14ca2adc6c28b0d0b0a2fac5c18a81112617345824d019a023b4c1ae8a3d061616145f58b8311262f0a769ca07161a3b646c24e019db22de44868e1d1b0238047698a2291ff26045c08d731012269c6fd8ee91b122c5447f8ed91446257c1968a2a98f731ec7d088ff11ca0d2a47fcc7b11fe31ca543cb8111263b645114a49996a2de44868e1d1b022a145244d3785b6144c69b4ad595922af46938897168218045d28b8713de17fc63f80651eb927be15d89ee99a735cc4308bd516ea277c5864bab9bea3a8c5114b1194022c4272ecd730e8e3972730ce6117553c465d58a651e2139de73b8baa9be737cc5d54e8180f63a026e4cac713fe0f946e44d9194ea36da638c55118e21bf463d4f8b9ae618844c08d8917be2c547c58b38992f01a464b4cb980d2363a7bbcb2b1eee2e9465c4f8b9e3a3b7a7c6c37d13dd3a4646b86a51d212c5e10b8b169dcb169c10b8ee51d55263e31c8a91133230cc00588b7180a28e44c78ca69987330c03e82051f19330e6618f8b1b2215746e449939ae621846294ba197b22e845f58bb3161936160948c1106161f846c289931672305c6694a7f9ae604a46d84e9396c635cc0948bb71d252db66b9812914f236c24b7cd7310c229cc4108cd712de36da515c9811b1237ec6b98e5117b237d45c48a17159211545ea89f5161a08d46578291097e1e6c5aa8cf71b1e2df470d8ae313962ce47b48edf13c63de47288ac908aa37ec5ec89f5046a32bc3cd8b7d052212fc6c48cf71b1e272c59c8bbf1bd62fac5158d7310c23c7c5c78c5318962fea515c68317013c7e52180ad00f6237466b4f49956603d464049e39ae604a45da49cb9cce044c4e54993851e0c2c2cd803114de30ec52a8c84932b26544c98cfe9ac717fc6b18b4908f2394456489f508aa32bc62e82351cd62b3c4e54c379572394456489c9153630cc2f788b7163a2df461b8c7f04ea1e0c4f18d871cd6267c751897d04ba3d2465e4df59bea2eaa7a4cf49029e0bfc1c98f1e945b23cc4778b03175628b4515826718962db46fe4cb992fa25fc65c4e4796f20d745d58a3d06162bcc161870107e208345c68a2b1ca22f1c5ba8a851c8e29fc4b38ad51cd63ae44fa8a8715e225bc5828a65046a10fc5f08e3f15f60bfc50d8b0114652bc63808af305862bc46eb870115e62eac5158bc716ea2a145788a3d048e29ec5228eeb18de23a4576817d08ee27dc48a8bd09baf292c6eb4a87947a0c2c5d58a2b178e2dd45428a8715aa3ae44fa8af1048e079c5168e87147a0c2c09481b514f231b44a88dc29d0f2ef46098e8705c62cbc4b78977145a29ec4818b3a92ef25dc5228eeb18de23a4576847718962fec4668efb001a2ffc63c8c5511ea156c4844977945a2cec6258bfa965f2a1451e830b145a2c145328a6f14f62cbc59c82351b1232bc5b181c9168a)))) (q (q (ReplayFast.packedGroup 6 0x32d65078c38999b33346b94e0f9c1e35ca66bccd71ae531166228e24921b243465a4c0392c6300a61dcd811c49315662a8e24989b31346b94bdf93022f7a681c9811a0533c66788d729823283c608496192c230ea644cb351c4936264c08d889b1726046c54e21930238826fec9811bf938464de8e1097ff32245ff4dff9a8637fa706cc751c1933866708d729c3b38747124e1f9c4a387c6b94c099342302259fc9a1167d2d465078b50985b283c5a84a3d947a30b250fc963143d303e4de8c0e976726f45d94bd39cc22f4a5a9ca0f16a52d3e5078b4e9b83283c6e04a3592c628d26d6c9631b6d36d64b18db49b67283c6d94daf92c636ba6f4cc751bd125e663a8642943728f450d4c85947a321263ccc8918f130f67308c3c98db28f46364c69937a31a2633c9bd18cd318e6a18c6298af268462b4c5f937a317a630c9bd18c12f364d08bcc9833283c01c8c189627258c2768b131ef225e45a24a6994d227f47284a6998aa38925d4c96317263e62609c9fb1ca126964c089f51a05332e11a8cca992f269464b49799c562fea5aec9bd18ce25e45ae4bc19cc2297452d8bc09e872fec7bc4f3d9e7a35ca65accb51c492e4e6f886b3172538964b189811c4a2b7c7a18c13175229a46d68b3b1ef226e44c08ba916763de47128f43059a2abc7048999172926e661789b913323bc24dcce0911f201544dc8ef1138a266c5da8ba516aa2c943828ccb040223e44e08ba71c723dbc76c856f1b9927066cb8b3116c52ed65958d9716622d8a59dc9811c4a3d0c5d48b3b141e30e259dcc2f059a38247ba8bb5167538967a18c13175229a471289c1122e3bc47bc87ef14fd3bc64c08ef11dc62cec4c98d9716622d8a48bcba9185e3d0c6098a691c4a245c4e08edd12da314c4c086bd1dea2f3c4108b3b0c72308c653496d92c635cc5348a4f14fa300c6db8dad179e25b452388dd1cd228d424b8f4d19c2339c6c988e7127a298a7c7caaf164d29a65348f8f185d38965d48c131c4a2a947128f4317522b642158f7711d63de256ccad91e862ea471286bd12ea2e245958e29061227c47824b8991d63de24bac9751712310c7a18ad91752389435e8db11ef22cac7bb8ba71c520c241618b691a62327c4e6803309f92a964c08ef11676264c6cb8b3116c536c650787ef1b612b665078ba915b2143c6d88f789edf2a947b74b89941e2ea47128b890a1e30e47bc4b8992c6283c7128c131c563bc45d48b89142e3c0c7a186bd182632cc4b189811e861af45d48c1313be2cc45408b631c2e2af43008309174a16645ca8cf716d217fc4e2899909fa38241e188f917e6365c4e58d269967374c4b3801f1502385c300830916d232cc27e4f0398723de25c4c9631c56068c38b8dd39ba62e22475ca0f187138965d4897518263d0c76e8c531302258c5078c2f01321dec77a8b3116c625b46db8d971c7a38947bc4bb5941e2ed2629c9631302304c5d48c2f1e862cc45b18c5312c626045d48b3116c6304c6d68c2f11d63c0c6cb8e3d1ef2283c6d9894914fd314e5c78ee918a62cec7bac6391a522a447ba801097932de4623835d03c62e024b6cd7301f2293c53e8bcf11ba33845238c2f01de16f44b68cd71792339c4738ce514ce03746664a67941e260449e8a670bc62bd44b689291b72364c54285eb1be630645598f79164e18041848ba5170e3d8450385ff1e9125d64b18d731752293c6098a7d1e863b746ee8c2f1f1e3b9c07780f9179e291c46e8e69040628d46708cd71b6e25d47a68ce71b26239c49e8ce49f1f26045398a7116763de471e8f769dcf258c7734c139302283c7a18ba918263e3c75489811bca3de4783863913c62cea783c981141e37947bc8f07116e316458e82ff09b6053c35e8ecb1bca3de44d38639156e25fc4be8d73025230cc2f788b718b228e467e8eb7187230ba765cb3b18723b2c6178ad906862ab464d8cb713e61c546604ea99c1226647898f791d52283c4c08f131ef226644e486391316262461c8b3b185e29dc55682171d56316c6d9800b0bde22dc5df8afb169231646278a9d1bb6331c4fa89c70b9632ba754cea9187230ba7c7ca0f18263d0c5d48f8f1bca3de47208ba91f1e3d0c6f28f791e0e22dc62c800b1ad6358458e814f0d7a0b5c1a18aad193633045068a9f138202ec27e8da511a12a7e4c082d71f1e0d0c556814f17523d0c6f28f791e0e22dc62c8c4f153e37b44f18b3a9c8330e46174f0b8c723c2a6edc8331bb536964f887f11b493e3e50789811f1e27247a186bd175238244cc8f131ef2390400585ef116e0bfc5df8c051ac2359c5098d6918b234a465389971676262c4c4898d14ee30e46d98c2f15f62ab410b8c9b189e2a745508a9f1ba234cc5068833141630c468184fd1746270c06b8f5c9a6726046b389971a6635a45098a071412097403b89c717463d742e58c31198e0e5c50c4e41941e3c4c7bc8eab187230ba783ca0f1e0d3e3e50789811e86266c35e8ba91f1e283c6f28f791e0e26046f28f7900163014720863913c62cea7c7ce091e263de47c7800b0bde22dc5df8c0518b234a46538b3b1316262453b8c391b6630bc57d8aad042e326c6278aa1153e374431f837d0aba341462e8833198d3e3e5078ba91e863c4c7bc8eab187230ba783ceab187230ba7a1c98113423d0c76f8f0711ae) (q (ReplayFast.packedGroup 6 0x365e62f8ede9cab21ec73a4b5791be2d5c3ec8e551301264e6658cae9a0302a468048f99b122ce447c899317bd29ce1bf83e9130123e66c48b39134e3ba452388dd11f229cc6cb896f1806374a6d9cc6d1b122c5476f8db314ab0fa46c88c0312d7007c6e94db397f636cc7bc4e9b92ae3a6c6e985151c2131b653c8a751e8529be53783b30062286c636896b14aa25846e94f138e1a11e463f8c810d622eea4f7c9ef1b1d33f64fa83811b19267e4cf8df719f93d863068b8c9e6b3d8479a4de592fe25f455a8de51e262c9c5ce8cbc986f25fc4be8ab715c2263c2f78bc519f926fe4fa89be9ab739445648d9d1572053c6d588b716fa356c5818d89162a2f145f18edf18be0a5461b840b1dca2d92525ca4b07762f4a582c4551ca12d4e5d285ff16a53a5e14a8b2b0c022e947b085ff16a731fc7a2cac91ca1389e53288d71c4e3d145a98b051d2d389e5328c2d15722af47bc8c4b17f52c161bf84f51609317e5c08e7718be3ae47b68cd11c4e27e45598ab9177a327474949f993f23942749ce9313423a42749ce93130127e673b8c5f1d723db46688e2713f2235c564845519860a4425f879b1b1e35645be8ae300d2320463f8e790d623de46558f5518962fea661c45513f232bc22a8ac9153627e42e582351cd62b0c6614cd193f22a644718abd168218045aa8b250522334472885cb1996349c5618ea50df633fa713cb810866389c6248bb7189613b2624cb85193a2e6a479c8f318912e6e6fd898118932f1c6f88b4a9edb2bac7b68c4909da2edc5b58c5f1d7239dc5c088d71caa327476489811bfa2d8c5988b9b11ae10cc62b4b9b97f63d544a28e509edb2e047b68b810fb23b2446b8e5517362d5c62f8eb91cee2ccc4918a1118723d544a28e50987337f45b58b6f176e30e42768bcd1daa305c5bf86570d8a311c6e78a7f1b8214c40058ec115f62d244948cae92472e043ec8b5711ae39544c08b631662312c5fd4945800e06cc564845513ea272c6c64b938226399c7284c5f97022bfc62f8b93128a171c64e88d71caa26045b18b3118962fea4a2cb810b8e327446b8e551cee25145c08c5f0b8e3b2457f8b931666235c72a8c9d130239dc619800b174a386c7808b85176e312c27649459302394444b8f01170a2edc62584ec98bf2e042e38ec911ae395464e898116c62cc473b8e51159221ec62f8c0f1ea631a457d8039128a248c5828d2d125e24b47d08c6315e610cc4c28d049a5b2e0446b8e55193a26045b18b311cee233c4668bd91a5a25ec46b8b811caa233c64e88cd11ea12245ec8dd31a36335473b8b031b76292c67a85fd199933d652588d7149e315c3e28433020633d41388c950cca32924bdcdd312f6260462584ed176e31ec5c2497b9a0a10cc4bd4985930a3802764c8d70f8a315a682cc4b17f539de5c08df51cee2bac6fa8b8111ae395468283f318963b22682c8d7170239546fa8beb18963b2273bceb90b8e39dc43d85a518bd284672882e313ea3cd43008ba516aa002c1488dab195e28445f38d049667327446b8e5516662ad45568ab7189a37f460b8c3916dd2cce4c08e2d177a2dac6fe8abb15623a4a764c4ed176e2dac7648c9d130237f45b18b3117f62ccc6d08c11170931365b58ab7193a37f26d0c7c31b42238e1718e5096672e940058b329cab1a9472a49eb9c062f1c6fa8a7513d63d146d6837f1bf9293646b8aeb18ad3bee7288d271be9234e52d88d511a6312c2768c8916f20d745db8b6b1b1608044678e311dbe3bec4778bfb17b229cc4c98de312de20846018dd294b7312c2768bb716d6362c3e18201119e302c52d8c4b09da2edc5b587c31b16233c52688df199a290c5238e311bfa2bac59f4a4d99122de41ae8201189613b45db8b6b1b16233c62a8a4d199a238c46b88dd1c623b7c6f18e2118f637d453d8c4d171a2a5440e8dc7163a3a5252dcbfb14b6235c46e8e311dbe264c6f14a5b9b161f0c4678ccd14b6290c5238e31122237f2526cc4b09da32245db8b6b1b161f0c5268a4b1486291c5c68a25133a20744ee49eb9bea334c00f8b10966b068c38b8dd29c4b2cd471249e993d227ac4f38a9b13b6272455c8c33001617bc45b82ff177e2e946af8d651aaa35645be8f35190231fc3588d851572279c4f58c33116e2df463f8c81139227a44bf8a9b0bde26540898f5d141a2a6c5488e231b0e03d46824a0d99fa2f8c5068d050aba3a8a6c2cd851a0a3d246c384e51eba2a5c65589a7133a2fc467f82a50e122a344e68d36937b26f45834d739c4a35cc5498dfb1012091c524835d170236045c08ceb1db2288a6c0cd81171a0a4c5438c729ceb26f473a4c719a8631c26c8c9631b213c7e78f8d7297bb258c5ee4e819d0235ca7d2c9bd1f492e864de8ba09c57258c715498193022e3a4efc96313bd3e866a18fa09697258c5a54e719ce235ca741ce611d053d4e4de8f529f33258c7cc4f1192c63c426fcc9bd1bf139e673c8d729223258c4d08910936326c46b94efb93023bea507ca0f1e653d864c08f609bbb258c6ee4ed19da235ca61cca0f18713db64d08f6c9e8b258c7a24f1d93423c7276ac9a11da93da67b48d729bc726046f14f1b93423c6a74bce971ae53c065078f009d833b046b94ec3937a3b0a6dbc9631b6d3a367468d729cab268472a4e859d0a35ca74dce9b1ae5) (ReplayFast.packedGroup 6 0x3b7c46b8f69127e3e2c78d8e51134e3a644c089fd1ece17bc66b8f3f12aa2bd45d54ec99bf62f644938d89162a3b2476f8e8114ca2ae45ff808115013a064b78a43148e249c4cd8e8112de249c6fd8bd913fe288c4aa8ec319113a0677488dd1d02335c6198ccd14d22bd40058ae31ab93b262e38ec892df25bc62a4a4792de31544938d89162a291c6fd8d89162a2d8476f8e23167228e46c4896f162a2d8476f89271bf62f1c5ea8bd914022c345d98d891c462ce478f8ae306fa26ac7284f1f9dd201ec1528b80976717bc7008aeb17662a0251cca2314722e0478f80d91301291e5238d891c462ce460782a51701291e76f88d71ed2317c59c8a471dd22a444ce86a11d3d303e06c8c0e9473362458a82a51dbd388e4cd86bd124e18e47858ca716be10fc45d8e191c4639aa5b0c9271bf6362447f8c5f16722adc61985ef16c2249c55b8c33116e28e47aa841f052a37dc7768e191376356c6458a9318892d8672889fd161e2d824b7ce0f1bf6249c5ec896f170221ec4ab8aeb1caa31a46448afb05c22e345408acb0c1a2ae44c24f79881639aa47cc94b1909249e6c48927167237ec6448b7906ba2f6447c8c4b17f63de46058ae319122de41ae8dfb17b224e45408d89124e2ce458a8e511a4e29327bcc9e31ef1349e55e8d27138a2e5249ccc8916f20d7449389391702362459c8b15149a37ec5ec8683142e37e45758ba0949b3b7c47f8a4c981737ec6448b7906ba2f6449388f918962fec49c8b811b122ce45218c0b199a237c1528c54927337ec6448b7906ba2f6449388f91272312c5fd49399272362458a8c8916f20d7457c8c5f1dbe249c59c8dfb17b226646c4892713c62ce24cccf7918aa26640088b251f2e385c7c78afb150230bc0408a6e9333266c1008ca697ff290c63c8bff181f01ec4c04ec395d6170c7618c471ba6184460749399bf632245bc835d17b2249c47c8d891672312c5fd89391bf632245bc835d17b236244938b391d02260406c8c7115022c5457c8c5f1dbe3ba44cc8ac11532394444b896f1c36285c3008b5513ea0a447c9493993c63de27c9ccff0b9632ba653c6bd194d249e6448b7906ba37ec4938bd91f262a045648abf12722f245c08a3b1b122c545ab8edf0c7225bc50b89f5160a166457f8a2b128a2a4c54889691a722dcc7ae8e191d6e3c4a57fc63919122de41ae8dfb124e2f647c98a8115922afc49c8d89162a2bfc4fa8b050b3230145158945022625a45b98f5d1e723c4a4b7c50d10f625bc4ab850d1d853e4e6448b7906ba37ec4938bc9170228ec5ec8d89162a3e4c7418dd314462e345498a1b15f6392c7b689df1dbe3e1431c8abb1d9e3ddc5d2842b0e0a307a50dcc8914762de41ae8bc917023a0c5c68a931bf62f647c98dd3051e1f8450d8af30b9a2e0c4358f4315622aec6088c8916f20d745e48b811bf62f6451d8f931ba61f846258b129e87322c6448a3b16f20d745e48b811bf63e4c5ec8dd318961c145d28b2b1822277c7a14e4b95262b342ab8e4b1b06093c3c58145192d2f266258dfb19122de41ae8bd91b122c545e48edf15a6299455d8abf150230b46c84ad395a632245bc835d1bf62f6451d8d89162a2f2476f8c4b1cf2362458a8bc91dbe32245bc835d1bf62f6451d892715a636a450b895702a626f45ae8dd30b9e3a5c5404e799cf22b4c6c48b1517923b7c51d81531ce939e650b8e791ef22fec79e89811b662a045828f149cf32de41ae8dfb124e27d446f8bd9185a39e47078a7915c62e347c18a809b53238c6d44ad399122de41ae8dfb17b2362458a8bc91dbe2bec5698a171cba2a044938a731b52312c51d8dfb19122de41ae8bd918da3e1479e8a55130136a64fa8b4116aa2c941488caf19962b346d44a739bf632245bc835d17b2299455d8a731f0936467bc8bfb14e729cc6c88c0312d5291e5238ccc9cbb37ec6448b7906ba2f645698a1715f628ec78ac295157e37ec49389f515922ff478a83811ac52b4e6448b7906ba37ec5ec8a3b1b122c545e48edf1896237c4be81530072394456987c318ae3de45398bfa979332245bc835d147637ec5ec8683142e394431c897d15a62be45758e5d179139d651d8957189632245bc835d1bf62f6473a8c6716ba25346e981a317f637047bc4ad395f616945408abf15920a5463f800708f22b4c5b9899e980b399c2ff8007180a2dcc6144f8395a22afc22a8f82947728ec62a4be597ca3a9251dcdfb19122de41ae8bd9178e362458a8a3b0a1e2cac55d89710f862e945aa8edf0e0a235c62f8ec71d2e38647748a810856291c50a8f6f199a2bcc7238ae3170639444fe8d011b1928ee6448c4b1bf62de41ae8bd91b122c5451d88f7152226744c08b9b0d4237146e88a39117634a476f8b6515020a547138df6973728ec47b8c8918962de41ae8d89162a2e0462f8b9b1dbe2fec7ba8f79196a30ba5b2cdfb19122de41ae8bd9182231b45b28f78947732246258dfb16f20d745ec8d89162a386477488dd1476362458a8ed119123ba446e8a029da30a9476f4a3b9702317c76f8a3b1c763b4450f8bfb18223de2768ca810b32044c50b8b8d1da2080c5fd8f79185e00e45074a0395d61c245018bcc96cb29545fd493f9b122c5476f8b391f163da44d3893f1ecd25867418b8c92df303c6e94c719f2602046e987e118e1))) (q (ReplayFast.packedGroup 6 0x2c145988c4b09da2edc728893715722fec6818b4f17092f9667d8be495732ae44e48e0f160a2c0c4ed8a9b159227d44df8be11cd6361c6e78b1d1321361e7898d871d4a1ed454b4991997a2b2c6fa8ab9029e26446d58ba50bde3cd467b8df518262ae44c88e51158e37d45828f011d7133de5c28bb7189613b2707ce0f1ca137f64798df11f3237f2707cacb1c1e2e0458289f519ee32bc11a87710b961abc7358eb5136e18047228d8f14ca2acc7168b511709363e5b18b0513ea33dc65782351cd61abc2e58eb51662363c5648b0513ea33dc65782351cd626dc23c8c81160231fc579896715d614c457e8e0f170237fc5e38bd91be2374c0778cf10d3e311c6444d8f98962fea67bccf7176e312c2764cf796c62b2c70084bf19ee1e6c5be8b05159227d46c789cb1c1e0a445aa8e1b170223dc5988b6b170a278c6fe88f318962fea700c291177e38024dbcea5136e33fa707ce0f160a394456489f51ac63d843068d571eba39ac25f8e7e9ec32b2c5648b0518fe2af45c28bb7189613b2707ce51182237d45828ac91ac62d445328c7f191231547078f60919b003446788cd1d0a104c4798bc1187a292c773893101de2592742c2031d0938b660b8e2c99ff39444fa8a9b046a172c7358ac319fd340e5b18abd1ca22b244fa8d9d1896340c2768e4d168a3c4c6ee8f5d170218346b18c7e9df7394477d8cfd1ca23bec57d8e5105c63ae44ab8e1095f72bec75c89f515a20fcc5c08c890a1e2b3c5a388d31daa187c6234ad194ea2b4453e8bdd1b5a237c4ae89df13a21ba45aa8b811b4216645f58bef1dbd277e4fa89df1ba62f64496893315c62d8c7158aaf168a312c2764ae3968218046c78ae315d637a246fc8df149e03e46704cfd9bea225c55e8cfd1d72386c4f48b810d6621ec7a94cfd957a225c67e8e1a95f7255c7084efb9ca23bec57d889705c637d46448eb901d229d45c6895718c22a1447c4efb91be3bec75c895713f626944fd8efb1d7239445a98c671df63ae47288d9d19122e340068e7114022be451149a59bea169407489a518c222cc4a58a3d19992d4e55e81a30e2e374c5ec8c89125a2e340068b41159227f43008b5313de2bcc5118931187927ee77d8eb91ca227ec4ab88df001a25e45e38bd91d3639c45ba8ad5144527ee5c68c889c2303a47084ad593f62b52738c1a31ce125e6496893312f13bee72889f51df625845aa8e1b1bea250c74186e91701250e5c68c889df7143c6448b8d001a296c5a3860116aa2c941488caf19962b347ae49619ca227d417186e913a20e045c08c8912c23bea633cb8118ce250c7a94cd399a636bc4aa8b109937326c5c68a851909319e4ab850d18cd2d2e5b18b3109da2fec5f58b4b1f32377450f8de31bfa2d1446788cd1dbe25f44bf8f751c7626b265ccad119712b3e3008b55164a2b3c4c949a592ae03a46334f13897e39fc7894cfd9592276c5aa8cfd1a0718045d285ff1a0626945648d8f1eba36240328c7e9b5f29d40748daf02b6318260bcddd182d326e58080a919361e445c14a01912e2af456489fd140237245878f13174a393257ccabd126224b461e8e1b15e62d4a58ac0ef1ba536263008b55164a3a944c9c291132527a63068b52958f2b1c4f48c5c997b25f44bf8cbc96c72d8c565cacb1b122c5457c8edf193a260446b8c0895f32b2c57c892716722adc31c8aeb1c322b846948b389c33386477483f916be3c245f1898f1e162c847918a9315ee27145df8af31ae62f141ae8e1e95c32ce44938195163a2b824c7c14f124d2b2e59c89271596065458e8ae095972b2c4c78b8106ba2b5c6218a17167218e44938ab7133634a42cc8aeb1c323ba47848be316423c8c6538a9315ee2efc57989c5121a35cc4ad8a81128a2d6a4cdcacb124e2ce431c8d29194e38644cd8c0d18762e045bd498f967218e44938ab7131e303470c4acb9b122c5476f8acb17be235c5758b3e949700345254acb9596383c46e4acb924e2ce45f18acb12ce3de41ae8b7919112b2e5658927167226bc2f78dfb18be288c7288c13161e3152565c35d16f2322246ecb39124e2f8c46e8acb12ce3de41ae48dd9672249c4d785ef1bf62b2c1ae8c5f1446304c56788dc9ef33de462f48dd971a3222565cb7919112ce66c48b1516722b2c77488dd11fe362459c8ad7124e3c747128a1715022ae452148ff9dbe23fc5758c569c4b37ec5ec835d16f2389278ecad71e3a285c7068d89167229ec0408bfe9c1b1a0c5c08b7b1c493c766fd8bd906ba2de46444acb9b122ce458a8acb11ee26046c48f1d16712b2e76f88f713022b2c6fd8e0d0b321a0c6448c5516f20d745ec8c711701383656b8a171c1931c606c8c709c1b37ec5ec835d16f23222565cad71596249c55c8df506ba2de47124acb9486285c6fd8bd906ba2de46444a43924e290c2cc8e2516f20d746fa8c55160a237c7078ccd171a2b8c56589bf1ca12b5e56b835d16f23222486cb791876243470e8e0c95af249c6c48ad71672291c61b86390d7a388c78d89271b122b5c59c8a47156e263a78dce191dd226bc5f1814f1e463c245df8af71e162bcc4e28aeb181a35ca523cd89162a3b7c46b89271b122b5c59c8a4718ae171c0478b811e362f7c6448be30212311a56bca471bf6249c6c48b1515ae290c4b78f691d922e04152896e9ed3) (q (ReplayFast.packedGroup 5 0x365c5e34f999702306475c8ab91f3223cc5c04f999f3236dc21982031bc62eb27cccacb156a29c45c28bb7189613b260ccacb156a30645c28bb7189613b260cca7118312ad65b18ab51662312c5fd8f991d7213b45db8b6b12e22ae42878a7513ca37d466980e9178e38ac4778b45054a3b7c4d889eb16563b1c71e4a7596c6143c55a8b3118962fec7cc8eb909da32245bc8ab914ea2d8c7cc8eb9189613b45db8b6b156a2cc45fd897115722af470d8e97174a2d542ff8dc919923d145a28e2b166a2f6415288ef1c0529d66fa8cd314ea16940748bdd1b5e2f1c7158adf12523c445a28e51168218041848cb917ae326a71ece3d173a32f27a2cf451e913e664b886e91571334e6fa85a519a5380e76f89b11c0525c66258b6317022ad45988bfb12e22f1c6f88bd91f3237d42768ddd168a2edc5b588f31572317c6688eb9146a378c6fe8edf1c763dda51aca35040629746da8e8d162925c65b18f991bea13b45db8b6b156a2cc45fd8b811572365c4b88cd11752380a7cccb6309da2edc5b58b81156a2cc45fd8ab907e63e645a58e0312e2365e4778d96956b2ad46ca89c91c36279644b8e50939339446fa8ab51572272417189e51d7232246fc8c33001617bc5d28b2b1e4a3c347c68b8d145a288a792cab51bea312c2768c3300162e947928a5b11aa26244c38b27163a17bc5db8b6b1b16233c65e814f1cee2ae472889fd161e3a842058e6a9cef2e0473b8edf1c62388453d807b010231e24e4cab91ca227f455a89c9153236ac55a800b174a2d026d5cdab1c7e0ca40a78e6b1b3e2b343008b25134626547c68cba95732b2c55c8eb914223bec6258c5509da255c5db8b6b170a3e945658efb1422312c2768bb7170a2ad462a8d9d126e39426cecd9d1ca22b2444b8b17177e01740038c7f19021ac45dd8deb001617bc5d28f349f4b37d42d28fa517b2395447781531bca3b7a77dcc551df6312c2764efb9df624dc7284efb959628445db8b8516c62cc477d8c4b17f53e9655c8eb90b4a3e9455f8dd294232ae47808eb8977f2efc5aa8a11156a3e8a508cb6316622fec77d89371ca12afe55c8df91d712ae662a8acb157237d46088abf14222e145db8c4b09d9284655a8a10957f2d8c5988abf15962ae46fa8c11160a394449b8efa960b2e145db8c4b09d92afe6258bfa9f330fcc7cc4ab99ca22d8c55c8abf160a2cc44ed8ac913ea25145df8bfd1702399c5fe8ab9128a2dcc4fa8ac9157e383c58285ff08f22df45a48c5d195e33fc6658a8f1d4a2f9405d8065190d399e7338b9315e632246258c551eba2e347898dcf119a2fea5fecab91ac62ff255ccb631596) (ReplayFast.packedGroup 2 0xc8916f20d745658c4b09da2edc5b18df5156a30445c24b6396c62e045988ab918962fea55ccab91e023ae47288e0119853c065658ab5189613b45db8f0117092e065c08c191d721ba455c4b8197022ad45b78a7116a12e0660c8eb9157216645c08f991be2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000020100040180010000008000040480000001040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000020100040180010000008000040480000001040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
    exact eq.mpr (j17.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b36 : plus l z d 36 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j20.mp) (eq.mp a))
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
  have b104 : plus l z d 104 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  exact peel_all [5,8,34,47,48,58,66,72,103,106,114,135,160,175,176,186,200,209,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b36,b51,b53,b57,b67,b80,b87,b88,b93,b100,b104,b117,b121,b128]) rfl
