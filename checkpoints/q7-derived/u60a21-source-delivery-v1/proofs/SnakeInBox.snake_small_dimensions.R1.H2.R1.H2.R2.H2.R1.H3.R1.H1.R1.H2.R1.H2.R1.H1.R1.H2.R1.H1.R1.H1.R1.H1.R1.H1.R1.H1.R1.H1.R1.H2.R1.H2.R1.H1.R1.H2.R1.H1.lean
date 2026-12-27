import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 451160662759)) (leaf 130)) (.fork (.fork (leaf 4571561) (leaf 1257824460501553204927940493436)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 4440491) (leaf 136905775440055)) (leaf 132505178546321)) (.fork (.fork (leaf 4243795) (leaf 113810124972175)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 1183547452611514839356069363806)) (leaf 141303956300021)) (.fork (.fork (leaf 4489697) (leaf 53331750395921)) (leaf 4227357))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 16084238292916330507)) (leaf 4407743)) (.fork (.fork (leaf 29138736029701) (leaf 4407695)) (leaf 4374825))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 55417431)) (leaf 4424149)) (.fork (.fork (leaf 44535523156041) (leaf 141303956299993)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 4424189) (leaf 137997233135739)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4325729) (leaf 125909316690019)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4473299)) (leaf 99517413531813)) (.fork (.fork (leaf 70927023349823) (leaf 1049843277800703140339202981928)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4358523)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (.fork (leaf 140204578824383) (leaf 4555257)) (leaf 4522487))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 62129856700463)) (leaf 70926084153425)) (.fork (.fork (leaf 138003407790235) (leaf 97318390276241)) (leaf 4555235))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4555249)) (leaf 52822711)) (.fork (.fork (leaf 53332689936415) (leaf 57629541)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 1134023806189564056888371396682)) (leaf 114912724033613)) (.fork (.fork (leaf 4571573) (leaf 141303956119769)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 57285435) (leaf 466060649233)) (leaf 454248047345)) (.fork (.fork (leaf 52212482138) (leaf 473711993635)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 103915996946493)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 4424177) (leaf 105014032031887)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 138004750229731)) (leaf 35737953542169)) (.fork (.fork (leaf 25840603750407) (leaf 112713163448397)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 467671458581)) (leaf 40134925950981)) (.fork (.fork (leaf 57662313) (leaf 112707257475149)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4440523) (leaf 57072417)) (leaf 101717107974313)) (.fork (leaf 83022322917507) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 30] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4391245)) (leaf 4473315)) (.fork (.fork (leaf 49796268086) (leaf 127008828350631)) (leaf 250))) (.fork (.fork (.fork (leaf 601) (leaf 53689057392)) (leaf 4440531)) (.fork (.fork (leaf 95115071037453) (leaf 66528037642313)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 472235418401)) (leaf 24740152582149)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4571575)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 55450203) (leaf 57809787)) (leaf 4407719)) (.fork (.fork (leaf 4309329) (leaf 85218258296859)) (leaf 4440517))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 87421577519247)) (leaf 35737953558581)) (.fork (.fork (leaf 53017886822) (leaf 42334217674757)) (leaf 4456865))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 42280214599)) (leaf 4587989)) (.fork (.fork (leaf 53332690018391) (leaf 130304812884013)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 69825498701903)) (leaf 457066963705)) (.fork (.fork (leaf 4276505) (leaf 117110136348821)) (leaf 54335955))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4374837)) (leaf 127005875314855)) (.fork (leaf 112711552868493) (leaf 55990941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 132506252353743)) (leaf 136905372803273)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 87421577420827)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 29139004497941)) (leaf 123710025179351)) (.fork (.fork (leaf 57105189) (leaf 140203907735783)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4211027)) (leaf 68726792233005)) (.fork (.fork (leaf 469013799703) (leaf 1109271653573455062323789299776)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 54352341) (leaf 4473337)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 18143888236565) (leaf 4489665)) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 476665144109)) (leaf 56531679)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 53332287299657)) (leaf 4456945))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 127004935774343)) (leaf 4456961)) (.fork (.fork (leaf 22541129293829) (leaf 1129071441495734758279226654792)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 48933703852041)) (leaf 4587977)) (.fork (.fork (leaf 99515801968661) (leaf 86322064891931)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 443375084243)) (leaf 103915996995637)) (.fork (leaf 48856629288) (leaf 121506840682651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 58384765)) (leaf 95111849844781)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 48932092846089)) (leaf 95111044505643))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4465183)) (leaf 58384717)) (.fork (.fork (leaf 44) (leaf 4268551)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 66528440148023)) (leaf 138004481663099)) (.fork (.fork (leaf 4276601) (leaf 70927023808609)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4325757) (leaf 95118293082253)) (leaf 4588001)) (.fork (.fork (leaf 448207512287) (leaf 7129)) (leaf 58384695))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 767577834835439091427274178582)) (leaf 100615985488007)) (.fork (.fork (leaf 4440533) (leaf 4292989)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4555259)) (leaf 58006419)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 137997098901595)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 128108474425541)) (leaf 127008023044231)) (.fork (.fork (leaf 44535388905489) (leaf 138005018534011)) (leaf 4243739))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 85222151577731)) (leaf 114912858317001)) (.fork (leaf 16079734143533146123) (leaf 140204578693311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(limitC h true)⟩,(endC h 26 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4342033)) (leaf 747768374289135386171611070478)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 107212249784323)) (leaf 599))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4407683)) (leaf 4555247)) (.fork (.fork (leaf 53330676293663) (leaf 99509896421429)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 133606166782051)) (leaf 66526426767385)) (.fork (.fork (leaf 92918464454791) (leaf 70926084202601)) (leaf 4506085))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 55531042054213)) (leaf 110512261111943)) (.fork (.fork (leaf 68727597867061) (leaf 109410601984131)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4456911)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 136903762043093)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4292893) (leaf 985452865374135659451705769998)) (leaf 123705863954577)) (.fork (.fork (leaf 128106594902153) (leaf 57432909)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 136905775325399)) (leaf 99509627953173)) (.fork (.fork (leaf 4530727) (leaf 141304358904033)) (leaf 55827081))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 136904835670185)) (leaf 926053502972486242928262037558)) (.fork (leaf 56908557) (leaf 4587993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 1267728283084220669928156954752)) (leaf 4276533)) (.fork (.fork (leaf 55220799) (leaf 66524279136309)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 42951385169)) (leaf 55253571)) (.fork (.fork (leaf 50601672770) (leaf 53762445)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 38521659407)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 47834058006599) (leaf 139104664461493)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 78624276406403)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 657)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4587991)) (leaf 68727329169461)) (.fork (.fork (leaf 31339772813353) (leaf 53221707)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 53598585) (leaf 70926620958809)) (leaf 4407783)) (.fork (.fork (leaf 127007083520135) (leaf 70927023824991)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 911196409186092210184164016176)) (leaf 4506061)) (.fork (.fork (leaf 53795217) (leaf 121510330736797)) (leaf 4342019))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 35736342749209)) (leaf 70927023743073)) (.fork (leaf 99517816021045) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4227453)) (leaf 141302345244833)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 447939044063)) (leaf 4424093))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 127008962797667)) (leaf 45501833335)) (.fork (.fork (leaf 4407767) (leaf 4571583)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4506027)) (leaf 54303183)) (.fork (.fork (leaf 4210971) (leaf 55040553)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4407723)) (leaf 123709622509769)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 4407779)) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 54628696190)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4374801) (leaf 2163392811492445440261135065858036871672676356)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 54696447) (leaf 140204578824415)) (leaf 136904835801289)) (.fork (.fork (leaf 4374813) (leaf 4260113)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 679)) (leaf 4391267)) (.fork (.fork (leaf 127008828317795) (leaf 4366867)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4424185) (leaf 57990033)) (leaf 52231030431771)) (.fork (leaf 935920755438411884356153589818) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4522489)) (leaf 841863304062539150880236142612)) (.fork (.fork (leaf 139105067229307) (leaf 4522453)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 4391291) (leaf 475188568873)) (leaf 48934106603603)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 123710025113807)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 29140078338053)) (leaf 72019286728707)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 53332287348821)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4374829) (leaf 55974555)) (leaf 46843117578)) (.fork (.fork (leaf 4325697) (leaf 123709085573321)) (leaf 141303956185305))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 69825364353055)) (leaf 52883652708)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4440571)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 72019286777859)) (leaf 136905775440087)) (.fork (.fork (leaf 113809185431687) (leaf 737863646672391243276268879882)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 124808731320451)) (leaf 141304358985975)) (.fork (.fork (leaf 4489679) (leaf 72018481422339)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 50064736314)) (leaf 1188499817268446144018875940960)) (.fork (leaf 85214097530891) (leaf 37933755179011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 139104127590573)) (leaf 48934106505241)) (.fork (.fork (leaf 112706183635021) (leaf 1267728283084220674327277469824)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 13745036271621)) (leaf 121509793849421)) (.fork (.fork (leaf 139103322218653) (leaf 53332555702301)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 140203907735759)) (leaf 122606352326811)) (.fork (.fork (leaf 623) (leaf 34636696870927)) (leaf 4309293))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1109252612881106658073752371264)) (leaf 629)) (.fork (.fork (leaf 437334549187) (leaf 4243805)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 113810124955783)) (leaf 80823433846787)) (.fork (.fork (leaf 22541129293831) (leaf 141304224686305)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 2698708711537573147103288501221146424141955106)) (leaf 114912455172233)) (.fork (.fork (leaf 31339638497305) (leaf 4292941)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 141304358969585)) (leaf 68725718556749)) (.fork (.fork (leaf 575) (leaf 12644987756547)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4538779) (leaf 1163730740281207899548793618518)) (leaf 111610833232003)) (.fork (leaf 1223161534422098876556561989742) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 470624609051)) (leaf 101716973494325)) (.fork (.fork (leaf 4506083) (leaf 55630449)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 43433863553039)) (leaf 124808194449539)) (.fork (.fork (leaf 70926889607261) (leaf 66524279119897)) (leaf 4571563)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4440499)) (leaf 69825364418591)) (.fork (.fork (leaf 4243837) (leaf 85221748859011)) (leaf 4571535))) (.fork (.fork (.fork (leaf 42145980485) (leaf 762606125262424593148619816980)) (leaf 130304007577645)) (.fork (.fork (leaf 130303739076653) (leaf 136904835899561)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 141304224751857)) (leaf 437603017411)) (.fork (.fork (leaf 55614063) (leaf 625)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 67627683438643)) (leaf 127008023060679)) (.fork (.fork (leaf 4211071) (leaf 34637770743847)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 432904823479)) (leaf 53778831)) (.fork (.fork (leaf 457201197817) (leaf 4440501)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 109411541508227)) (leaf 66526426882133)) (.fork (leaf 4211023) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 58384657)) (leaf 665)) (.fork (.fork (leaf 136905372803241) (leaf 46574649350)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4211043)) (leaf 56171187)) (.fork (.fork (leaf 141304358969569) (leaf 464584073995)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 58384719)) (leaf 139100905971885)) (.fork (.fork (leaf 62125695672361) (leaf 133606435217507)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 58384753)) (leaf 469282267927)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 49259331630)) (leaf 70922862583841))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4260121)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 120407060602907) (leaf 673482905652448238364382052364)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 4563499) (leaf 7147429601283)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4522497) (leaf 87421711769627)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 460154348287)) (leaf 464718308107)) (.fork (.fork (leaf 64328477483107) (leaf 1208304440598833875863278780520)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4374827) (leaf 140204444672215)) (leaf 99513654485013)) (.fork (leaf 123709085196433) (leaf 47830433718279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 70925010083873)) (leaf 4555201)) (.fork (.fork (leaf 4571585) (leaf 66528037642341)) (leaf 4456953))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 118210990497927)) (leaf 4489643)) (.fork (.fork (leaf 4276565) (leaf 4555261)) (leaf 4309291)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 139104933028021)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 58384665) (leaf 136904835915945)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 51809779796) (leaf 30239321546759)) (leaf 4276521)) (.fork (.fork (leaf 123709085556881) (leaf 1262776220732490710621275799678)) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 53328528777233)) (leaf 4391263)) (.fork (.fork (leaf 48930482233353) (leaf 4555237)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4391293)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 58022805) (leaf 4571559)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 452637237995)) (leaf 54494462076)) (.fork (.fork (leaf 141304358985951) (leaf 68727732084829)) (leaf 56351433))) (.fork (.fork (.fork (leaf 43756789853) (leaf 134702859460661)) (leaf 62128917192777)) (.fork (leaf 136901614297269) (leaf 4227433))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4456929)) (leaf 70926889525345)) (.fork (.fork (leaf 66526426882073) (leaf 123709622460617)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 673) (leaf 4424137)) (leaf 57088803)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 18144022454287)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4243755)) (leaf 35737416605737)) (.fork (.fork (leaf 53330676293661) (leaf 4522395)) (leaf 55433817))) (.fork (.fork (.fork (leaf 56367819) (leaf 990405230067978467210733617168)) (leaf 53330676293649)) (.fork (.fork (leaf 141303956250817) (leaf 56924943)) (leaf 138004481728683))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1242968575345848894931856703606)) (leaf 132507057627309)) (.fork (.fork (leaf 107211712913411) (leaf 4292891)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 4243787) (leaf 931005867666333557035696324664)) (leaf 106114751766673)) (.fork (.fork (leaf 4588017) (leaf 99517815234611)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 85218258280459)) (leaf 4497955)) (.fork (.fork (leaf 4440475) (leaf 4473303)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 45099130993)) (leaf 134705544077493)) (.fork (leaf 4424129) (leaf 4587979))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 136904298930389)) (leaf 91818818592899)) (.fork (.fork (leaf 40132468775) (leaf 4489713)) (leaf 4325755))) (.fork (.fork (.fork (leaf 4506095) (leaf 53614971)) (leaf 53332690001951)) (.fork (.fork (leaf 14844279480323) (leaf 69827109511223)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 1168690358751333830316596068440)) (leaf 434515632827)) (.fork (.fork (leaf 453979579121) (leaf 577)) (leaf 58384669))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 51132727140421)) (leaf 51944013910)) (.fork (.fork (leaf 48929945346057) (leaf 53975463)) (leaf 130305886822477))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 120406925860891)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 53565813) (leaf 130306155323469)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 136904298930391)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 53823291506) (leaf 633)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4588015)) (leaf 123705863938193)) (.fork (.fork (leaf 4587981) (leaf 35736342732825)) (leaf 61027123585039))) (.fork (.fork (.fork (leaf 4571523) (leaf 112705378295821)) (leaf 136905372803301)) (.fork (leaf 101716972740661) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4440549)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 35738356211743) (leaf 123709085556937)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4506029) (leaf 4309289)) (leaf 87420906365063)) (.fork (.fork (leaf 57729796874249) (leaf 47380054034)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 140204578791547)) (leaf 53331750395977)) (.fork (.fork (leaf 461496689413) (leaf 137996964618331)) (leaf 4391281))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 139105067032699)) (leaf 138004616012003)) (.fork (.fork (leaf 11545476112387) (leaf 140204577906811)) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 55810695)) (leaf 54532587)) (.fork (.fork (leaf 7194383321030331514884) (leaf 985462537371051437238592258062)) (leaf 4358451))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 85214097530899)) (leaf 120407194820635)) (.fork (.fork (leaf 120406926319643) (leaf 1105924)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 54155709)) (leaf 54876693)) (.fork (.fork (leaf 4292907) (leaf 69823216607263)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 58384741) (leaf 4489645)) (leaf 56892171)) (.fork (leaf 4424105) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(monoC true 8 5 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 139105066262651)) (leaf 4555177)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 61027123585067)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 4407763) (leaf 4571553)) (leaf 137997233119347)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 443777786579)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 440556167885)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 54663675) (leaf 58219437)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4489723) (leaf 132506789388489)) (leaf 133605897429091)) (.fork (.fork (leaf 4522431) (leaf 54499815)) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 24740957921293)) (leaf 69827243729007)) (.fork (.fork (leaf 4424097) (leaf 72019286745091)) (leaf 56138415))) (.fork (.fork (.fork (leaf 4538837) (leaf 58384687)) (leaf 53331750412361)) (.fork (.fork (leaf 45636067449) (leaf 54843921)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 70926889607277)) (leaf 58186665)) (.fork (.fork (leaf 444985893593) (leaf 58384737)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 124807791796355)) (leaf 4358463)) (.fork (.fork (leaf 70927023611969) (leaf 4473257)) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 817101480593356630685620125706)) (leaf 121506572230797)) (.fork (.fork (leaf 109411004637315) (leaf 67626072694811)) (leaf 4571537))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 123708011454623)) (leaf 35736342749201)) (.fork (.fork (leaf 65424633258023) (leaf 22541666164741)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 112705109844037)) (leaf 4309361)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4563499)) (leaf 4407803))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 47830836387863)) (leaf 135802505322675)) (.fork (.fork (leaf 631) (leaf 103916265447477)) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 5014111)) (leaf 123709622493385)) (.fork (.fork (leaf 57465681) (leaf 469148033815)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 140200686117023)) (leaf 140202833862815)) (.fork (.fork (leaf 641) (leaf 66528305913909)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 48933972287513)) (leaf 4407731)) (.fork (.fork (leaf 40133852274697) (leaf 88521357615247)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 66526963769429)) (leaf 653)) (.fork (leaf 4210975) (leaf 18143619719177))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1228113899115955198964373520496)) (leaf 4506001)) (.fork (.fork (leaf 55531042021381) (leaf 118209782145159)) (leaf 1054795642494563965795006758954))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 455858856691)) (leaf 70926889607285)) (.fork (.fork (leaf 4522451) (leaf 643)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 22541666230281)) (leaf 4522421)) (.fork (.fork (leaf 4292909) (leaf 649)) (leaf 4522465))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 39058595863)) (leaf 58384685)) (.fork (.fork (leaf 58384693) (leaf 4260201)) (leaf 128108608643239))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 57252663)) (leaf 123710025162959)) (.fork (.fork (leaf 135805190037703) (leaf 105015642841255)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 42817151055) (leaf 53385567)) (leaf 69827243532351)) (.fork (.fork (leaf 4489725) (leaf 141304224768237)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 123709890863261)) (leaf 645)) (.fork (.fork (leaf 132506789404841) (leaf 23641312026627)) (leaf 4506063))) (.fork (.fork (.fork (leaf 53926305) (leaf 139103322218709)) (leaf 58383297)) (.fork (leaf 53959077) (leaf 106115288703145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4260217)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 70926889525313) (leaf 14844950634499)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 54139323) (leaf 4456895)) (leaf 70926620958785)) (.fork (.fork (leaf 66526426865689) (leaf 120406926254107)) (leaf 8246941245443)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 1247918824308831417896466317432)) (leaf 4424169)) (.fork (.fork (leaf 141304224751841) (leaf 46734412161093)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 4587983) (leaf 1049828770395719859609753681960)) (leaf 122608365592731)) (.fork (.fork (leaf 138004481728715) (leaf 4276581)) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 141304358985967)) (leaf 4309265)) (.fork (.fork (leaf 130307497500845) (leaf 461630923525)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4227393) (leaf 478275953455)) (leaf 136904298930377)) (.fork (.fork (leaf 132503030833297) (leaf 132507057823917)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1208304440340565946931072008296)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 141300197695649) (leaf 68726792429613)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 450892194535) (leaf 62127843434573)) (leaf 861672762837928402911926845468)) (.fork (leaf 46734143692805) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 437737251523)) (leaf 4243835)) (.fork (.fork (leaf 4292987) (leaf 127007486189767)) (leaf 4391251))) (.fork (.fork (.fork (leaf 452503003883) (leaf 945862961526514563876414799934)) (leaf 98)) (.fork (.fork (leaf 4555179) (leaf 4211031)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 827006209981051255601953849358)) (leaf 4227373)) (.fork (.fork (leaf 136905775554777) (leaf 15971647750865510403)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 441898509007)) (leaf 448073278175)) (.fork (.fork (leaf 4358441) (leaf 53332287348761)) (leaf 141304224768245))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 53188935)) (leaf 455456154355)) (.fork (.fork (leaf 69827243728991) (leaf 114912724066501)) (leaf 4391287))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 1158785629216065251710269030484)) (leaf 4555181)) (.fork (.fork (leaf 136905775308983) (leaf 836910939368709853920291733522)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 116008879808643)) (leaf 62129453998121)) (.fork (.fork (leaf 58203051) (leaf 97318389293101)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 55237185)) (leaf 931005867666333555936184696888)) (.fork (leaf 132506789388457) (leaf 70926889590897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 792339658304644129070137147424)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 57056031) (leaf 4243741)) (leaf 4358453))) (.fork (.fork (.fork (leaf 4227425) (leaf 4342045)) (leaf 4522397)) (.fork (.fork (leaf 112713566101581) (leaf 4465183)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 54893079)) (leaf 141304358772929)) (.fork (.fork (leaf 53205321) (leaf 112706183602251)) (leaf 4522389))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 133605898084451)) (leaf 436126442177)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 112705378295877)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 62127843418185)) (leaf 69826572574767)) (.fork (.fork (leaf 4325683) (leaf 4292993)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 123709085573325)) (leaf 40134925950983)) (.fork (.fork (leaf 123709890896077) (leaf 141303419248833)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 70926084087873)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 34636696870935) (leaf 62125695688749)) (leaf 4555191))) (.fork (.fork (.fork (leaf 48453926946) (leaf 56154801)) (leaf 53332689952847)) (.fork (leaf 30238247673863) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276531)) (leaf 138003407855771)) (.fork (.fork (leaf 134702591025205) (leaf 140202833862863)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 66524816023605)) (leaf 134702322458677)) (.fork (.fork (leaf 51132995575877) (leaf 4440525)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 99513654517813)) (leaf 139103053652125)) (.fork (.fork (leaf 4473317) (leaf 40134926082057)) (leaf 4301323))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 708149458509379421723259224078)) (leaf 4358525)) (.fork (.fork (leaf 70927023825015) (leaf 33538661785629)) (leaf 713101823203226734181224775696))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 950815326183454880137596502112)) (leaf 4342093)) (.fork (.fork (leaf 140202833862871) (leaf 53328528744465)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4506097) (leaf 141303956250849)) (leaf 43432789811215)) (.fork (.fork (leaf 66527500738601) (leaf 135805726941411)) (leaf 106115691389111)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 112706183602245)) (leaf 138005018599603)) (.fork (.fork (leaf 55528894341157) (leaf 53025075)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 911196409186092210183895384112)) (leaf 85214231765019)) (.fork (leaf 583) (leaf 112711552966797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1119166712108022117865006071876)) (leaf 473846227747)) (.fork (.fork (leaf 44964896879) (leaf 4227369)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4522401) (leaf 54712833)) (leaf 69823350956063)) (.fork (.fork (leaf 68727060930605) (leaf 4309347)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4243797)) (leaf 4407759)) (.fork (.fork (leaf 4473321) (leaf 4358443)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 476933612333) (leaf 841863304062557166928214507588)) (leaf 4342043)) (.fork (.fork (leaf 58399683) (leaf 4456849)) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 132506789404873)) (leaf 4424161)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4260159)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 4260137) (leaf 70927023743041)) (leaf 4292939)) (.fork (.fork (leaf 4456905) (leaf 140200551833759)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 34638307647519)) (leaf 129208120270947)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 46173003905)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 76424849481731)) (leaf 4571547)) (.fork (leaf 4497955) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4456873)) (leaf 140204713140347)) (.fork (.fork (leaf 95111044505613) (leaf 69827243663455)) (leaf 55056939))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4571565)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 58384725) (leaf 58039191)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4538829)) (leaf 103915460059181)) (.fork (.fork (leaf 123709085573265) (leaf 140204578889967)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 43891023967)) (leaf 4260161)) (.fork (.fork (leaf 129207986053219) (leaf 931005867666333557036501762104)) (leaf 4506023))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 41743278143)) (leaf 131407143526567)) (.fork (.fork (leaf 139105067245789) (leaf 4358445)) (leaf 671))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 95118829920301)) (leaf 4538785)) (.fork (.fork (leaf 443643552467) (leaf 132506252353737)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 50467438656)) (leaf 4325759)) (.fork (.fork (leaf 70926621024345) (leaf 4342101)) (leaf 4260225))) (.fork (.fork (.fork (leaf 4571543) (leaf 4588003)) (leaf 445254361817)) (.fork (leaf 70926621089897) (leaf 66526963769431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(monoC true 29 11 (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 463107498759)) (leaf 4432411)) (.fork (.fork (leaf 4407791) (leaf 4374835)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 132504104607917)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 53008689) (leaf 4588033)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4407707)) (leaf 39033266823171)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 4407755)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4325659) (leaf 881482221023039860632889884708)) (leaf 4210999)) (.fork (.fork (leaf 121509793800269) (leaf 138003542139035)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 54319569)) (leaf 51129237069845)) (.fork (.fork (leaf 67626206978075) (leaf 62126769446957)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1188499817268455151218130681952)) (leaf 4530727)) (.fork (.fork (leaf 122609976598687) (leaf 1228113899115955198962762645616)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 26941189365801)) (leaf 569)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 53332287234073)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 70926621089889)) (leaf 53942691)) (.fork (leaf 88521223397517) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 13745036271623)) (leaf 593)) (.fork (.fork (leaf 4538769) (leaf 1084509830141125496230477217846)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 52828443) (leaf 1084492905179650891422031331382)) (leaf 98416693764227)) (.fork (.fork (leaf 117111747322053) (leaf 140202699514015)) (leaf 4325717)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 51132995575837)) (leaf 615)) (.fork (.fork (leaf 51407077454) (leaf 30239724216359)) (leaf 54680061))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4473305)) (leaf 4522491)) (.fork (.fork (leaf 4588027) (leaf 871577492225609516479219892256)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 26941055115281)) (leaf 121509793341517)) (.fork (.fork (leaf 17043571204103) (leaf 767577834835439091427274276902)) (leaf 4440493))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53332555735117)) (leaf 62129454227497)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 1158785629363652716749034913876)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 53328528793617)) (leaf 29140078370853)) (.fork (.fork (leaf 647) (leaf 5021876)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 52642485)) (leaf 140204578889919)) (.fork (leaf 473577759523) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4243757)) (leaf 35738356211759)) (.fork (.fork (leaf 136901614280873) (leaf 4538849)) (leaf 4456943))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4292929)) (leaf 4260193)) (.fork (.fork (leaf 35737416622125) (leaf 29139004465157)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 226)) (leaf 5014110)) (.fork (.fork (leaf 123709622509781) (leaf 990414902064898750246649167888)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 26)) (leaf 141304224555201)) (.fork (.fork (leaf 132505178595533) (leaf 55531042086981)) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 66527500509225)) (leaf 80814775779332)) (.fork (.fork (leaf 56548065) (leaf 140200686117047)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 48934106603545)) (leaf 4325661)) (.fork (.fork (leaf 4432411) (leaf 56515293)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4292961)) (leaf 46732801122309)) (.fork (.fork (leaf 48051224604) (leaf 106115557138605)) (leaf 40134926016521))) (.fork (.fork (.fork (leaf 4342099) (leaf 4489633)) (leaf 4596271)) (.fork (leaf 55073325) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 64328208916533)) (leaf 55530505150469)) (.fork (.fork (leaf 4391269) (leaf 53286355050)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 66527500738633)) (leaf 140204578857083)) (.fork (.fork (leaf 140204578660475) (leaf 61027123585063)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 123708011454621)) (leaf 55401045)) (.fork (.fork (leaf 130303739125805) (leaf 457335431929)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4588005) (leaf 1030033819615609698665949691936)) (leaf 114912724066449)) (.fork (.fork (leaf 137997098901619) (leaf 70926889590881)) (leaf 70927023825007))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4334095)) (leaf 635)) (.fork (.fork (leaf 4587973) (leaf 454113813233)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 135805324288227)) (leaf 4440573)) (.fork (.fork (leaf 4235779) (leaf 58384705)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 134702322327605)) (leaf 136905372803303)) (.fork (.fork (leaf 4391295) (leaf 125908377215173)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4407775) (leaf 40266702889)) (leaf 4407799)) (.fork (leaf 655) (leaf 136904835899593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4505999)) (leaf 85214231748619)) (.fork (.fork (leaf 4456959) (leaf 4211019)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 56695539)) (leaf 66526426865737)) (.fork (.fork (leaf 4571549) (leaf 4506057)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 132506252353681)) (leaf 4538839)) (.fork (.fork (leaf 4358513) (leaf 56875785)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 451026428647)) (leaf 67627683438675)) (.fork (.fork (leaf 76425118900227) (leaf 47832447000599)) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 125906229502117)) (leaf 86322065793051)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 16084304263614980227)) (leaf 53582199))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4456951)) (leaf 53332555767885)) (.fork (.fork (leaf 57613155) (leaf 51129505521691)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 62129722662957)) (leaf 52229017165851)) (.fork (.fork (leaf 464852542219) (leaf 950815326183454880137059500096)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 35738356146207)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4227429) (leaf 1223161534459014884901141201006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 1129071441200555326253214793800)) (leaf 4342047)) (.fork (.fork (leaf 4325685) (leaf 22541666164743)) (leaf 4596271))) (.fork (.fork (.fork (leaf 467537224469) (leaf 1138976170883411369896697168012)) (leaf 139103322218701)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 138005287166179)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4505987)) (leaf 35736342732817)) (.fork (.fork (leaf 42334217707533) (leaf 99509359386645)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 88521223397525)) (leaf 131407277777123)) (.fork (.fork (leaf 4424133) (leaf 1030033818471898054197563752480)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 56335047)) (leaf 57449295)) (.fork (.fork (leaf 4227361) (leaf 67627817787491)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4374811)) (leaf 639)) (.fork (.fork (leaf 4473319) (leaf 437468783299)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4538781)) (leaf 57645927)) (.fork (.fork (leaf 136905641205941) (leaf 4260209)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4440477)) (leaf 55958169)) (.fork (leaf 4522457) (leaf 1030033819615609698666218192928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 4440469)) (leaf 61026049810471)) (.fork (.fork (leaf 131406606491791) (leaf 4325753)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 132506252353741)) (leaf 443509318355)) (.fork (.fork (leaf 56187573) (leaf 4374849)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 95115071168557)) (leaf 135805189939383)) (.fork (.fork (leaf 124802288099427) (leaf 1247920940039705221737177874552)) (leaf 57269049))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 119311441764563)) (leaf 461765157637)) (.fork (.fork (leaf 53332287348809) (leaf 841863304062557166928214392852)) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 43354087511)) (leaf 114912858284177)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 445120127705)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 58384681) (leaf 119311441666247)) (leaf 45631544647683)) (.fork (.fork (leaf 464449839883) (leaf 1188490447982663666200514658400)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1143923699357457876775989264462)) (leaf 4210987)) (.fork (.fork (leaf 137997233119323) (leaf 141302345474265)) (leaf 4538755))) (.fork (.fork (.fork (leaf 122) (leaf 846815668756377456688769843222)) (leaf 30238650343447)) (.fork (leaf 58384761) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16126f8c1170a42275c6df8bc5146a32d465b8585167a1ca41d2884a9bdf2f245e68ded96fa36fc51a8deb91aa275a6f4c34d0876137a6f3c5b511c1379626a83d30266219c5c1869701e62ae408589c49bc7135467a8cef1bc5376e4f086bf14c623846ed4de3973a00ec3788de18e0e300417b4ddf893a16126eec1a10a5a1cc42da8ddb888a35241284dd98e0e37446798b5f0b0a0aac04a4dd7855a01c26e9cad71ba537563918dd390c612da6e8cdd11802302417b8ceb167937463838ce919e20bdc6018b3c9b9f36446cb8dcd899a321c43c4dcb991232346e4c4cd1b1e21e26e3cdc71aae283a6e3c35d1912283c6c984cc9b8b2c1c6e1ca831b832e241dd4dbf8f661a3a6dec7c90c2136ee1e086109b7325e43084db78bae18426dac1bf0c2136ce54386109b631b6c3084daf859a18426d6c8730c2136ae26286109b53091c3084da7808a18426d2cb530c21368e3c586109b430a443084d9f8c2212240ff4d9d8c222b240ff4d9b8c220c3c0ff4d998c2222f40ff4d978c22143c0ff4d958c2226f40ff4d938c22185c0ff4d918c2208140ff4d8f8c22101c0ff4d8d8c22136c45b4d8b8c22035445b4d898c222c7c45b4d878c221d9c45b4d858d0a1c4a6c1c2730e25360641287129aff11b43894d7d80d21c4a6bdcb730e2535e645b87ad0c2135de45b83b30c2135d645b89610c2135ce45b85bd0c2135c650888b69adf198445b4d6d84a622da6b5c447116d35a602788b69acf2d6c45b4d658f2622da6b1c94f116d35862cf88b69abf232445b4d5d8ffa22da6adc8b71356142a6acc8b703de142a6abc8b7156a142a6aac8b705f2142a6a9c8b71152142a6a8c8b709f6142a6a7c8b71682142a6a6c8b70efe142a6a5c8b7070e142a6a4c8b71272142a6a3c611044203fa6a2c611083603fa6a1c611003a03fa6a0c611174e03fa69fc8b7118a100269ec8b70a2a100269dc8b7020e100269cc8b71386100269bcaf70e2534d61b987129a67249c3894d318ada1c4a697c1630e2534b651087129a5719dc3894d29887a1c4a693c71300860c22692c71316a20c22691c713072a0c22690c713128e0c2268fc7130b2a0c2268ec71303020c2268dc7130d420c2268cc713051e0c2268bc713090e0c2268ac5b301fd344e0cf80fe9a23298407f4d0f90a203fa686c4a501fd342e04e80fe9a132b8c07f4d078e5e03fa682c42301fd340e01080fe9a031fc407f4cff87ce03fa67ec99f01fd33ee27980fe99f303fc59989b699ef03fc1be89b699eb03fc2be89b699e703fc51889b699e303fc34389b699df03fc13a89b699db03fc23789b699d703fc03589b699d303fc5ba89b699cf03fc465840099cb03fc28b840099c703fc084840099c303fc4e4840099bf1f6c3894cdd87a21c4a66dc9890e25336620085e501fd335e20081d101fd33562008a9501fd334e20086ef01fd334608a8400999f27542004ccd8c5e1002665c2230801332620e8400998f2ea42004cc58fd61002661c3e1080133064cc8400997f10045148000997b10041368000997710042328000997310040318000996f10043d58000996b10041d780009967154c0ff4cb1828a07fa657ca0703fd32b632e81fe9957092c0ff4ca9888607fa653c04903fd32965ac81fe99471e3c0ff4ca1873607fa64fcacd03fd327618a81fe9937230c0ff4c998a2607fa64bc1ff177a184264ac1ff10061842649c3f903fd32460ff8abd0c21323e0ff82ff0c2132360ff85030c21322e0ff8b490c2132260ff838f0c21321e0ff89410c2132160ff89550a15320e0ff85af0a1532060ff819d0a1531fe0ff8a5f0a1531f6258830898f702ac1844c7995e60c2263bc73f061131d619d830898e723bc1844c718e0a142a637c2f50a1531b62858583116d31ae285868d116d31a613d850a98cf142c15f88b698cb07fc0b289b698c707fc51189b698c307fc33c89b698bf07fc13389b698bb2e6c1844c5b834a0c2262cca670611315e361830898ab0ad41844c5390ae0c22628c4ad0611313e5758308989b1ce41844c4b866e0c22624c8e70611311e18480830e2531161848acb0e25310e38c830898830c241888712987f0c2445f8712987b0c2430c871298770c24103871298730c242048712986f0c240048712986b0c24304871298670c2407a87129863135c1844c2f8bf226da616c1df136d30ae55289b698531c044db4c2785d626da612c4ef136d308e07389b698432cb44db4c1f88ce26da60ecb6f136d306e1d889b6983326dc42e80fe982f26dc05480fe982b26dc57880fe98271cf44db4c11936e23b407f4c0f936e049c07f4c0d936e18fc07f4c0b936e10bc07f4c09936e00ac07f4c07936e2e4407f4c05936e0f1407f4c03936e25f407f4c01936e176c07f4bff936e15fc0004bfd936e05bc0004bfb936e28cc0004bf9936e1a2c0004bf783260c225faca5106112fce357830897e30a7c1844bef90860c225f6c49106112fae000808f136d2fa60008ad3136d2f9e000871f136d2f96000831d136d2f8e253800097c302840004bdf95ca00025eec73300012f6e3e2800097b30ef40004bd792ea00025eac00113f610025e9c0010caa10025e8c24500012f3e000894508012f360008a4308012f2e000869f08012f26000848508012f1e000807f08012f160008ac50801) (q (ReplayFast.packedGroup 6 0x149a7b2c70b1ec72d0c1418f618f7212e46f64f5f96fa28d27aecd57141d3d6e775853f10ce2e0c34b80f31572042c42082550cca1ab428c88cd07ee181c45584fd127605e423e807503621b44581834700761f7426a8b1902b219bc6e88a591bbe2cf45af82ab1e560c627acc9eb13093d5e2fb82009eab24241bd4f5387f628727a8c56702b53cb666e8f2c9e9f39cc0fd4f4d938a084446689ae9e8b3d145e28a350a4237d429f886717061a5c0798ab9021627127a5cc9509193d264ed8c3d065937f66f88dfd0fba2cf467887069e8f183c66283049e8b36fc4eb81171bea14fc4338b830d2e03cc55c810b13893d0e77d8b3c9e83219c4e28b8302161a5c55c80f29e7f32d42c24f3d96be381c79dc66f11060bda79ccb830d2e03cc55c8f3782162712783cf0717853cd62018f2903e13cce7918a1c9e632a8c4434def881a05d451b4ddf979e377c6f74f2f9cba0ca447584789ba30f4c3cc84550cde2c6444187dd1ba13cb63c181f09e5732e465e8df69e532a8c10b4f2799ba361428f838d123d3c9678a891e9e470fec5e14f2192122c6a78fc15b0ace1a4a78ec22913be2cac41685c49e371ffc78cc42709753c5e551840c9e2b2c6c4848bba9e2717dc3114f118f06247a787c37b1e1b24241244f0b905a28dc5958aa313be10341148e810e053c263b88f0787f60052782c4130ace0032781cbc307f62ec2700ccbf197a2cf45e78c091bde1614700849d1ba229643ee8eff0f313c065af8b3c9c0f30046018707167a1f747034eff963219ba77ecdf10bce14fc0f54efb96be0aaa6f6c1eb13e2074c6f64ef99a9e3554222825114c6047a6e3ca0f1aae364c6cc8dc71dda21e46438c8d1ded371e3f0854905961b5c1a6843b1b8d3bde266835d1b823bd61a6843a9de73bb443c4de79a9e35546f34ef185960d3421d84df08be19cc5908a0f1742364c777c5490dae1332776cb890f8537066e081ba9b87370c05c4eeb931637b26f8c0d11be13ba63d98a789dcf02d457d4ee58e8e0d0a771c8f90a713b8609689ec9dbf191c11d4edd886a00da76dcb990fad3b661e789869daf178c0e64ed595261bb2769c2d710fd3b4626980ce9d9f2c4c3ae4ecd86c62462765c55f02a53b2622780529d8f2d743ca4ec587462542761c5a503293b0652a86b09d7f0a944234ebd892e024275dc111139d3ae6314821c9d6f105c00c4eb587b6264a759ca9d0df53ac617288989d5f139c0704ead8bda374a755c1d71ba53aa654c8dd29d4f1bcc6e94ea585be374a751c88d1ba53a863d9883a9d3f374c25a87129d3b374c05887129a6f34dc6e94e9b846e374a74cc0331ba53a5e3e98dd29d2b0f346e94e938bc2374a748c1c91ba53a3e18f8dd29d1b374c4678dd49d17374c28d8dd49d13374c0868dd49d0f374c4e68dd49d0b374c3138dd49d07374c10d8dd49d03374c20a8dd49cff374c00b8dd49cfb374c5d18dd49cf7374c3f28dd49cf3374c1ec8dd49cef374c2f88dd49ceb374c43787129ce7374c26087129ce31ecc0464e6f95a2374a736c7b30aea1002735c80f1ba939a622c8dd49ccf01646ea4e6596c63752731c79f1ba939861d48dd49cbf375401c830898bb31746ea4e5d9baa1f641844e5b962a375272cc75f1ba9395e1b28dd49cab246c6ea4e538ac23752728c1551ba9393e50c8dd49c9b19ac6ea4e4b84b23752724c4511ba9391e6e987e71ba939166e983dd1ba9390e4ca8dd49c8337542fa8dd29c7f37540ed8dd29c7b375454f8dd29c77375437e8dd29c73375444d8dd29c6f374c2748dd49c6b37540718dd29c6737545948dd29c6337545b68dd29c5f375416d83089c5b37544428308986330c46ea4e2b9baa0bc46e94e2989ee3752713c0ef1ba9389659b8dd49c471ddc6ea4e218702375270fc9311ba93876589875d01f137966f281589c37244c18c4e19891a13326e2cdc51b822e240208653069a0d7416581bb0f86372a6ebc8eb1baa317462c8dd69c030f4c65f8cbd197237f44418b3d0cde2f3c6f787991c02161270acded1be2179c4c58b1901a219bc5af8dd09c2f356450787750bfa38346ad8d551a9e19cc26f8e171b822e246e28d5b1aaa0b2c0dd8e090f860e846e584f506ba0fa4329852d05c2057c70a4e17869a010421d82e106ba057c6338de7888a379c1284e158b6a0942706c9e11aaa3832709c2d710fe34ec69f89e49c230ac41284e0f93c2383653182509c1337045c48c8f19160b2c0dd87c31b91382e6f88c0f181a301c7058c0d180e37f417b8ce919da38243834e0b967a33ac67882f70e0e1f740684e099bee1f741558e07963238163378b5e9c0736fc4eb8b7d1822303c0378477146a161459e88d508aa380652c849c9bff2f841424dfd9be20f4c06888830fba19bc3838b5f19e60aac6fb4dfb8d7e19cc26f8c67008210ec170835d02be354c2da82509bf32a7437d82fa9bef2b6c6fb8bc5178e28d42c280950a4137de6df89d7022e235404a8a35179616126eccdc117120b2c0dd87c31b9d37d66f68df11bea179c58c866f131603446e88b5f055602546ec8585180233b417b4dd98ec2179c58c866f01a2262c6ec4df59be237b44c585e701a230146058df385ee33a43834ded8ec237c612e895305562b6c6f78df1178e2f2c6f64df19be20c9c4258953074a0aac59e80951976) (ReplayFast.packedGroup 6 0x377c22a8b3c9e6334a448f8f310a95383635f852d07d203b413b81ad067e00c43748a15122621f418c87d11c1a14d42fe86cd0eea11c2846c1170a42275c51a8bc51b7d422e63390899de2372e6f48ef29b9f372c6e75087909e11ca842c665053937265c188669c13152462f8c631916323c7048dc90e960c1c0618e650405420e46683472103181c7becf7d0da1331e7638b71198e1a0a83fc9ef20c53f56266887912e63f526f9c3d31632220c3ee8df29fd339d438d808a9bcf379c7f48e0ca0fb31d4216811aa0f734dc76089a4a0f334f469c8d850e4e247a83bc6ad04aa031c4c289eb10be2ddc59a83a11deb32447048ef506b941d612a86aca0e732e47a281ea9c0b34dc760815d1561381e67c8cf719ea33bc1e98dd11c0e296417b8ddf1106381459e507180f238e44b64dcd9b3636546e0c2cb1b823bb46e64f7382163dca837c567082541b678389b2a0d7141c7418abea0c73b0472e9062a0d337fc833cb2304f941960528d7f1d6632f465c83ed001a0ddc1748b810826056c55b8b671d62229453e506393b2394c34850619ce626cc7838df8a0bf412c7848df89e5310347948df8a0bb2f7c1ab505b9da234fc69c8f8516fe3f0e7e18248a0b33ae42415057949e231a82ad02d0319414e165874aa0a307144b88ac0a09f14b47fe8d5104a1413669b870302e22692825cd391a7609c2805ca3d2015412674f851f1b0a2802823c1c5208b0ddc5dc8d5ca08734dc255896303d141060d88b029f2f0fec4d84e1b87423e8c13b81ad067e00c43748a151c3621f470b8f969bd3363c6cb8d99099a37a41ae503f88e640f642783849ea73d4c4d84de79ab6379c1ae503b89fa162a81ccf51001940de29f8eeb0e0d3fae017871b16e137766338ddc9bf737ec7f5500b9d8234dc2db851f20153d767ae8c871de140d634d830ca00707148014f7b9b3e283c6ce86731ef6137a819cecd14e93eae27e8fab07e140c621380ca9ef7366c7bd8c87191240be43c835d1dda3ef621d82cb06993dee7de8f7aa05b39a45df4e119c2208aa814c5d320513d567aa8b1aa057152426190298dae25cc6e64ef99ab2283c6ad8d5504561f8426f86731df13da65318f689df33be41ae8ba104a22c84813c8150561409642f81289bb7376c2fe5023869e002c649502193c217f27ffcd391a76207a7aecdcf09be117c3398b211eba283c7ff835ca03f3b442024f6b8e363daa80ecc671bba0fa43ba84f50bfa0e847de8ddaa0373b445df50199742036280bcc6919261de434d820aa02b17dc10650138b42231a808ce0d0bf93e767ce8318a01f3b8c436500d8d9a23d414b4fb79f6e283a805c5c51bde1c0a804c9c5119a181a803c0c3099a37043a5500580e610e45bf4f6b9d4a1f3c7b5500386b20192800c65b07f6034a7ffcba11b32371e2a4887912e6130a6e7c5d305960d343f0843b0a920d7426186d712e6373a7f5c52d1bb21afc2228d4b1a9a3faa7f2cef10d7e14b41f4877509ea17f41d089e11fca214a7eeced11fb93d963128f649ec707cc7b14f6194723d827d0cfa1004537166e286f49bdb0b0c6f64ddd9b8e37727d1cfa305dd37666ec87309ffb371c2da4ffb86ba244421d88909ff31dc41fd82809b93174c6e44fdf9fbe27e277ccc671df1379e6e38c671bcd3e065908ba106b93ce612a86ad0a320fdc455893b08fa171c79c8f81068e2104337866506323cac77d8e009fef0c647fac66510813fce6c38d8b07313fc61fd865a9fdf159c0014f8d8fa215cc7c64fed9db61f5465282389fd70d745078fe988763eda7f3cee70cf53f966ca8d9d1b3e13341ae8a0f0dae20542a48ba116413e762388f9c9fc726142684fb39f6620f27f0c5bf11e93f7e43c897310e13f7663f8c8300093f6e0748fd982ea100a7bbcecf1eed3ce679c8dec9faf0fec3b84fbd991a36546cd8d9f099a21e47de8a0e9fab21c459089f91321372e2e984c30dae25cc6e54fd38a92372626186d712e637227e8cb69056209427e7c2e90e9d3dae73a8f6a9f9b3b244114fbb87f62bb2778cef106ba36447ae86731f7613327e5c89112213f261a387dc9f8f063404485bf05aa14d43e84f7b9b3a3dec1ae4fc58b7e14d27e1c90910593f063e88f8c9f7f0ba45974fbd9dda19cc7ddc6d709be15243f04fb9902a214a7dbc4df0ce53cde79b8ab89f6b3a7c5004fb3921219c27d8c42706713ebe1a381791f5b01d43684fab82f23ea603a8a7e9bab3af46ea4fa79da604fa7d2cb3516ed375624c88491baa059c6e94fa3975a3e861988dd98342371e6e382e11b8b01046e28dd906993e2606389851f1227aa7cfcedd0dc53e76366814d0a6a3e6e3e8887c9f3313541e983471eff3dfc3684f978fa23e562388f938d9a14d27c8cf530ee13e3e3e884311f19383e70789a100993e3616a80889b8710ec6e180c29f172a8c4904f898d9a29cc29a818d0fa23e1416a831701113e1e74b83049f0b2d5c746878c9f0722ac49d4f819632179c29f8a7f1eff01d44e28179119a181c27e4f7d89fa05e403a4f7b9b2a367c2668de9941e37046f486729e733ce41614f799d3e34dc1344f7799ce34fc6a28d8b04113dd608f8aae9ee72ae47b8c86701e61a5c5c14f6f91c217f26e3c26302be371c26f4f6d8e0e3d6c4e24f6b81162dc47aa883c9ed3047c2224f679dc2))) (q (q (ReplayFast.packedGroup 6 0x210402887590bbe190c05787af19de413c1d0837f1ab2283c6e0834d1bce268402685fd166a2ddc42f89eb130a031c12a8a4f0d5a0af45578ef90e9615246ad8da10d460ddc22083ed1d3a3cac65f8cbd218241cc12a8a4f0d5a3be42a484c31d3a33a47958cbf197a3bb44b986d7060e13343b5863d171e271446380c31a663a6485b87031da2035c0f58f991eb60564383908f1812302c3bd81211c464154008881704f9430643c8c8715120f0c26680c3118e1b5c74c90b71a66174c381856f15863adc06b81eb1f320564847877b150204847f650b9a17232342ec8ffaa17321e477686d7099a32242168ffa9c3341cc42080510eb2177c32180af0f5e33bc82783a106fe35645078dc1069a379c4d0804d0bfa2cd45bb885f13d6261406382bd155e3be42a48d5b1b421a8c1bb84410ec6386485c90c104aa1ab477c854919d23cac65f8cbd190e13344e286d70ba62b0c0f58f991eb60564383908f0e4242ec3bd8cdb1e21430643c8eed1bf61b5c63e84cc9c3341cc42080510eb2177c32180af0f5e33bc82783a106fe35645078dc1069a379c4d0804d0bfa2cd45bb885f13d6261406382bd155e3be42a48d551c2220546ad8da10d460ddc22090b9217e386443c4f119a7a34e478850bf9ab63bb46fd86d7099a322463a8ffaa17b3b9c85e8ed7217142f685e8ee720e6210402887590bbe190c05787af19de413c1d0837f1ab2283c6e0834d155e3be42a484c31aaa353c70888151ab642fc6ad8d5919de3b9c85e9073108201443ac85df0c8602bc3d7904f07420dfc5078dc1069a379c4d0804d0bfa2cd45bb885f13d626140638aaf1df215246aa8e11102a33a465f8cbd190e3234266835d138a1b5c21d85d311222b0c48881eb1eb61c1c39086d50c8a02f401a50bf90f23bb44b986d7101213346448e5f06ba10ec26f88910ce6244463a8f4b1cce111408f8a6304a142de69f8d39031a39bc75385989bf7130c69f8d391dda25cc36b8809099a397c7a58e471cd2063473785989c333be42a48d59141e3554708881519d2356c65f8cbd190e3234266835d138a1b5c21d85d311222b0c48886d503d63d6c38387210c8a02f401a50bd9dce41cc42080510eb2177c32180af0f5e33bc82783a106fe35645078dc1069a379c4d0804d0bfa2cd45bb885f13d6261406384d1057a2abc77c874b0a92356c6d086a306ee11044968ce9197e32f485e8ee720e6210402887590bbe190c05787af19de413c1d0837f1ab2283c6e0834d1bce268402685fd166a2ddc42f89eb130a134406382bd155e3be43a585490986356c6d086a306ee24b46748ed715b2063470c8ef90a9232fc65e8c87099a271436b85d3158607ac7ad87070e423b5c77386bb1bf63b5408c84329c3321e477689730dae20242668e5f1cd231f470c50bda17242f4839884100a21d642ef8643015e1ebc677904f07420dfc5578d59141e37041a68d5b1df2152477686d7099a07ac6f385fd166a2ddc42f89eb130a031c12a86ad138a233430384fd02f201d436883471e560aac7008b5f0cde3e6465e8cbf02b2423c72f84c312e620245a78ee7149e26843a58da10d460ddc3b18c151a7a34e466f8d7f123e31f43c190b71c321dec4638e391c16315c03850bd90f2321c26689c50dae174c56181eb1eb61c1c39081191dce34fc69c803508663b3476a8dfb1f0a063285dc8d7150200d285cd073108201443ac85df0c8602bc3d78cef209e0e841bf8d59141e37041a68de7134201342fe8b3516ee217c4f58985018e095435682bd155e3be42a48d5b1b421a8c1bb84410c723a746748c151e5634fc69c8cbf197a1dac4ab856f099a063436b8f851cde174c7768ed5158621e44e281eb1f323d6c0ac8707211e1c845cb8eb711ae08a466d877a9bf73b9c69d8d391bf618ec4f18089018602b43414dfb823210ca827cce919161334839884100a21d642ef8643015e1ebc64789c510f2413c7768aaf0dae152477c504f99de33b4675892f06fe2ddc1d0885f181a07ac4f58707130a031c7ad4ddd8a5a37748278dfb141d41b675d8e731d6641b44d650b79dce397c1d68b6b01860134730876b1e9542d638e83f6a11332446478c8b2111378675e8a569dd73b9c42d4df19be20bda7d9ce5d025e312c13f4fe982fa3fa47d983aa9dfb07ac67a8cef0a7e3bf47758de0a16711ac29350b1989639744bd846b11b209fc81ed03d09453d8e0858f62a15f3b947208e37170d42b666e8d7f1a6a1e0c0f883ab21573e2c10b50a9982a09ba79ecd411a8e247a6e8c3d309aa05646e8908d064e1adc0cb8df7197633b46798f3d1679429e4338b830d2e03cc55c810b0d5a293c46688c70c0e39447d550a598ca317c63b86030b61428e5af86b69e030dec6634dfd978e2f3c5ea8c0518162df46f98df71bfa19bc1558ceb1e0137f66028c0b1bfa0bda850cb09106e310a84fc06f08ee2df4774509d8d36163284dcebd0d6542664978b76a12f217c4f5509598620a12841ce5d1ca201c4291849f1be5370e6e1835c9c1718c46f94f59818e217c7ac4bd38eea11c436685350fa221f46cd8bd3063205340f586ad1e8a210433280c7130a27ac42f8b77166a0e8470590831389424e7658d3b1a7a0d22788cd7f1e2142466028c0b1be604cc4338b830d2e03cc55c810b1389423e02a85ab032e) (ReplayFast.packedGroup 6 0x100277ccef9205200043728400a05326dc1e480fe9df303fc0d58400a09f00ec4414de79dca0c0a6efcf2b055632fc65e879916be29646ef8b3c9b8335645078dc1069a379c2fe9073108201443ac85df0c8602bc3d78d5b19de36843518a4506ee2cac499904f07420dfc5578ef90a921d2c59a8b7710be0af44f58985018e134481490bd1e72095435689c5119a181c27e817900ea1b440f583471e560aac7008b5f0cde32e46748cbd197e3d6c3838c091ba237f46828a7f10ce2e0c2c5888f07fe20d43b183ed1d3a305469e8d3920fe423c6228d1d1a3e34c43bd8bb5029e2fc4469891f1c1640ca847cee71812415474b83f1143e2c8c13e507f938a223c76083ed1d3a33a483f8b6b1a664154558875b1d7e11d283fc2550d5a34147958cbf197a233483f8607211e13f40ac817909aa01d41e986d1068e07aa83fc2550d5a233430384fd02f201d444783ed1d3a29fc83f8e990f4a41546958d3107e2224c3bd507f87da095435688cd0c0e13f40bc807514fe41fc6ac8a0f1aaa384440a84b308820ff40618f871ab634fc69c8eed1cca0ccc2e587bd018232047fd4eed831a044c7c28e6f0b323b542318e470b9621dc0444f8787e239cc6958eaf1f0e35546a78d3f1a723b7457a9083031a044c2318f849e7342f4839884100a21d642ef8643015e1ebc677904f07420dfc5578ef90a9240a440483ff169e0a3441a8d59141e37041a68de70bfa2cd45bb885f13d626140638255149e1ab42688129057a01b43a58d551c2220546ad8da10d460ddc23d844119d232e48468df51e5632fc65e88c71e7241cc12a8a4f118e1ab477c85491ab2283c6aa8e11102a33a465c908d1bea3cac6ad8cbf197a3bb436b84cd19120d744e2843b119a137c303867309fa07ac29f8f991eb6219c0ac87071706423c2c58e191bf63b9c01490b89bf7234c77c85491dda1b5c2668d551a9e34fc69c8c7d1bf6327c272818d216e3e140618ed508c639542e5808904a2243c7b44e199ab63bb436b84cd19120d7421d88911cba34fc69c8911046631d470c90bf193e13940c690b71f0a030c76a84631caa172c58880889e7321e4646835d138a10ec44881eb0a7e3e647ad81590e0e423c79c86ad138a233430384fd10ce2e0c2c59073149e231c773897b038242e44884f399ca614ec72e89d91055341665c908d1bea14fc0f550839cca0ccc2e550c39dba2bd283fd07f0f4a396c061507f9c8a223c74e90551a56395c1f850b98186234c85b8e53217213743bd8c5720fe2ed285cd0b91daa25742ce89d91c46268c1ab50b99db61edc2e28b051d9a22bc14b877b0ab6148c62b8bf114e9386676b81131e9639a40c650bda0e6210402887590bbe190c05787af19de413c1d0837f155e3be42a4902910122d3c6ac8a0f1b820d346f385fd166a2ddc42f89eb130a031c12a8a4f13421d2c6aa8e11102a356c6d086a306ee0fb474e8ce9197e32f402690bd1c323b5c68090b92186420c6ac8cef141e41cc42080510eb2177c32180af0f5e413c1d0837f155e3be42a48dc1069a379c2fe8b3516ee217c4f58985018e095481486ad1e5632fc65e8d05211e05647cc81ea9a0b430c6ad8e9d1ab233bc6d086a306ee0fb45078d5520e6210402887590bbe190c05787af209e0e841bf8aaf1c22205477c85491b821d2c1a68de70bfa2cd45bb885f13d626140638255149e268402690bd1c32340485c8d05057a33a465f8cbd169e2b0c4048f39099a1b5c7768879191a0d7421d8891122207ac7b68cb9211a37d429f8ed7138a1c8483388d7214e34c43bd50679dae1b5401a5083918e3974841907304aa293c4638d59141e355470888151ab632fc65e8c8d06ba271421d8891122231640f58f5b0e0e14ec797508390f23bb436b84cd19120d744e2843b1122244463a8c5903d63d2c7ad8e390e0e0ca40385029a052130a79cced71912397c1ae843b1122244463a8f4b1cd22b640c650c39ab63a746ac8cef1b421a8c1bb83ed141e3554839884100a21d642ef8643015e1ebc82783a106fe2abc70888151df215246e0874b069a379c2fe8b3516ee217c4f58985018e095452789a1009a42f470c8d012172341476b86ad057a130c6748cb9211a37d479582ab197e32f48619073018e095452786ad197242346fa8f2b055632fc65e85d31dda2d3c5618879138a233430384fd02f207ac03a853f1f323d6c79c86d102b21c1c1a3908f1c022d7c3379083214d430e36b84cd190e21e44e28973119a2d3c404860709fa05e40f580750a7e3e647ad8f390da205643838347211e30246058e0116be19bc84190c320aa3a5c1f88a1f20cd430e4e28e5f1dae231c19490c3187a3d2c7348ad90319430e35688cd10ce2e0c30384fd0b1611e44f78bb4a1830ca462b8479185e42ea841cc451a5e34d469983f10ef6420c46350a78e42429c82a8e99018604640518432a14f1c8483980c704aa293c420805109a2231c72e83290a7611e421980351056315c76a8a711d9a429c3bd80890f2e417a82acec10e0542e685c90550c7a2e3c8605055899a1b5c776887915120f0c86050b99b820d3485c50c1918e030c6998e990e053866839884100a21d642ef8643015e1ebc677904f07420dfc6ac8a0f1b820d346f389a1009a2abc77c85491aaa384440a8d5b1c3242e470c90bd20e6)) (q (ReplayFast.packedGroup 6 0x2d32905c61f1205482630f81c6a40f187c34a52058c3e2a427b4c427004a3da2901c4270d463682900c4270ab2052a8ffc427114e33ea8fec4270b9d47ee2138226a3f3109c0e751f7884e040a8fac427154d47ce2138580a3e3109c2c851ef884e2e02863c75106aa431a8f6c751126a31a2864c75107c643228f5c7510572304a8f4c7510079479e3a88b0aa3cb1d441ea51e38ea228ba8f0c7511161477e3a885a6a3bb1a9c2058c92a3b71a9c00d8e42a3b31a9c3648c12a3af1a9c14a8f4aa3ab1a9c51590a8a3a71a9c5d251d18d4e22ea8e7c6a70601473635387a0a3971a9c0b650a3967a1dec22a8196a11b2cf43bd90a3211947264848a451b41471e48480131ab947164848ad51d1d470e48486571a51470648482ed19f546fe484876f1cd946f64848510a37724240f051b992121e428dbc2cf218d46d626390c6a36725347a551b194923d2a8d7c1891e9546b641c8f4aa35720247a551a9820a324a8d3c61d1925469627c8c68a347087c72151a18726390a8cfc293188546762458c42a337164c6215199883e43228cbc169215146562bb90a8a32724ac85451918d0242a28c7c69d215146365368c12a317069c60951898b76304a8c3c22f1ed146160c18da0a3070e5c6d051818b2e36828bfc0c5029545f64e38d5ca2f7124c747517993fa34a28bbc1e519f545d65568cfaa2e71bfc736517193222c828b7cb6910a545b61158aaea2d7261406351698a320fda8b3c9cb0c0d459626a8158a2c722ac1c44ded970637b28afc5ab22bd458652c915f893a36fa8aeceb3125a1dc41bb84ed114e0054302856909ba33ea82fcec720bd40b676386e71dca0dec30680651ada2afa805cedb201541a675d9068a1773b6c85d505b9db6416a7f5cec71fd53dae7638c6b1b063daa841cee5210541f6770907ca00b3b6c8024ed19da240b2769ced313fd456e769854ca2b33b4400251579daa13aa8aaced51139454e7708b66a2a33b84409514f9dc21e8a8a6cee108b9452e7738268a2933b6c03951479db60ed2765cecb069145167658540a2873b2c47f51419daa0b9a89fceb70fbd44f67598604a2773acc55b51399d661c2289bceb3135944d676e8740a2673b3403d51319d6e1e6a897cee715dd3af675e8150a25b3adc2f7512b9d6e00fa894ced3004d449e75e8a16a24b3af433451239dca172a890ced10b31447e74e8228a23b3b94459511b9da2252a88cced1030d445e7688398a22b3b6c3db51139db6259a888cedb0b89443e76d8b7ea21b3b4c4f2510b9da610aa884ced30245441e7698230a20b3b1c23451039d8e2dc2880cec704e143fe7638064a1fb3b1c34150fb9dca2e1a87ccebd054d43de772870ea1eb3b9407d50f39d6e2e7a878ceb7131d43be76d8b96a1db3b6c11c50eb9db61912874cedb0865439e7688202a1cb3b941dc50e39dca1ef2870cee10235437e7708632a1bb3b9c23050db9dce017a86ccee71449435e7738818a1ab3b6c3ea50d39db600d2868cec70d95433e77088d8a19b31ac4d350cb9d6629d2864cc171335431e64b890aa18b3b2c44550a79cea022a833cec7103d3db6770805aa17f3acc0f84f69992e2e327fdce5d1ff542de66a8eb112d1415669b9054993f350c76c88809f673b047d94e059a623812854cc5d215138267688e08a12b3aec84a4fff9d8e3ffa825cec720954136760904c9ef33b9c7bc4ff39da23fca6ebcec11bad3e167688f84a0d73b948354e7199c239c27a5ce5f1e9541c67729070a1733b444dd8e410c293d267708f489fcb40747f24ef99df211da6fdcee1075538667988e8b209141a66188e5720d13cc674f8d59197a34f469c8d851e4e0e3466e851f05ba3cc430f8c330e2a184a7e7c18d14e627aa824cc951a7a34e479390491f9e13627ccc5670da53fee760807105821a42840cedd11e537ce6ef866f1be60d1c0f54faf9ab635548074e079d7a245a6f1cd350f0633746fc504f9d7a157283fd07f07ee22ac49d847d036207ac5818ddf0cde33d46778c0518160bdc82787069bd73dcc42089c504aa19943568deb1bc6233415581590c0e381c27e8faf03d5378e4e28de3119a420447e4eed93de312c8314f8785660cd46e04e118b3a27ac413885ea06733ac6768df920be1ffc705ce6d084e24a2847c7ff1776109c48489b90cae34a466b8c330c253cfe76581349ebf335c3094fe99a66260c7708d8318d63aa40d18fe8a11b1ca41938521211a2f2c5e38f5ea11b3cfc8465041915624ec23e90409e7300c419f8dcd835a377613b8fa39f4603b41f48ddd069a37342968f390d7d41fe706871d13893d967b289c49bfb0fa427a4f73938a3dcc77e4dd18f5e3d6e0578e018c86386e2ef87591fe938360c88e159c2a38348448e1a9e7342241d04e159ef638327fac1eb1fea123c10c8ab901e61a5c5c188670a7e38541558deb138a3d94225848e9feb0144420844b1fe93d167a288410cca32fc18c4df583d632dc6fa4f4583d632dc7a24ff5a0e60c626e7c7e11b9e15226f5cf2b06312f565ea8ff51bd52f5665e83189df707ac65a8df5a11a14fc6fa4deb83d632d47a24dbf9bd636fa80ecc8919224072848d0bd212219ba85ed0bd1df62f545e39028a17b2f3c77c8b3ca0532df46fb4ef99df240a407f8a6f080140a681489b7130203fa814c0011516) (ReplayFast.packedGroup 6 0x4a4298fc6f91e954c7673592ae9ed33da423d9112a63710b48d5502b8ba640aa98ccc67262f49647ba53159dde323477953139ffa495a988d1591da21414939530f9e6e3dc2986d16b26054c2e5a785d324463bbc82980291cc246ca767cd8b1d9d45be9728c91191e322c8b78fb924c2364c6cc8fdea5cb4b946488c8f191645c47c08d911b2e3f7a984cc5f18c243b440690eaa60f319462f8c770b614c166069037180e33a49328df0a60709547fb86ad26033dfc97452ff9bbe471a97ecfcb1f7a4bd697a8ef6a5f7301c6f892f1181a497c79d8ddf1f363f243568f7ea5df3df47cd92eea5f3323c64592f7a0a6401c97acd8f1de54bce29988eb1b863f2a65dd01320123df46068c071dfe4b9e9738fc8a11b423465d877b0f32065a65dccb7197637da978d0b520814bbe3569008a5db352c6c1908ea5d73a5c93d52e9981a301c6f952e7a4ce33a479d4ee99822303c77c827d1dd14b966478c8b0ba63f4a971d2e3181e303460392671f9233cc6788ce920523cec7a152e3981e301c77f8df119da33ac7a19028a5c333743dd8df8a5bf34ac6988fab1df637d485190289e3b305474e8f1ca2bf01bc2c28a35167a1dec16c891d1016457a860cec11db64302785cec11a6e3c2a774cb7d00de3ba2830cd2d1d76418296ecec70b5233442c7881ea2c301bc2c28a35167a11548b052db80de161451a877b00aa457a96cce5d1d8210dc34850038b523b1c80150cd9c5e213c00790cca5af30cc427870d16894b56717869b17664332969ce310d36206c3d34fb5992a05d45868fb4a5a335e42b388b91ebd4b3e71880f1144e1e9a966cc3301e207d45a252cb9c622be433e87a6a59330cc57c8abb1689447e60a861f065e447a963cd8d084e138c06e52c59af2109c4dc8f5ea58738c43a880610f4d4b06619875109fe2d1295fce2f0d4e1fe486652bd98661a9c4568b44a5773254484854f1f694ae66c68909112a037295bcd79121204047af52b5982a24244ef911ea56738bc10790cca56338bc1f790cca55f38bc0fe90cca55b38c413587a6a55730cc17e8b44a55332540a08fb4a54f32541a98fb4a54b325405d8fb4a54732543a78fb4a54335e42868f5ea53f305446f911ea53b3054295911ea107396c84150a590d62fd48524f359a5a3aec74d8cdd1ce63acc3cb858f13d23cd418250519ce63aec2d49050a0873b0449190429d6b338c75a8756a01f3624807529b9b123b8c0db4dff98623aec6ff4f2f98b23b047974fcd98ca3f3294ccc5f1dae17ca94bcc811dc617a294acebf016d4a4e72e8ec110554a4672e8ec100e14a3e72e8ec108f14a3672e8ec104fd4a2e72e8ec10d214a2676f8d75003d3b3e7678d450c354a1e7608d370c014a167608d3715614a0e75f8474a5033b0469b81e8a4ff3b7c6ba83e4a4fb3ac466a8a7ca4f739cc75d89b29e9f3aec7a752799ce63aec5604f479d7639cc7a352779d7639cc18252759d7639cc3074f2d9a6a3acc7964ec99a7a3b246a388a0a4e73b3c5ff8b4aa4e301bc2c28a350f324582738ce2b121220fc738526f9c561aac7384e1d97fe3872750cec31a723a826dfcb7d146a2b6c6df50a798d605d452690a6a4db31ac2b386a9214d49ae63583fb0536429a6f6cc6b121220f48534fa998d6063c8534e0d938a0844706871d10013d8e4e28f63042142d64e28e0d2169458e5da83f122c63ea281dcbb507e240ec6f64fad976a458c7d64dc9976a40ec6e44f61976a03cc7b04f8387e23e0c23e85c6a4d30fc46f680f30d2d3f260f58fc90e0d40de81b81eaa08341040f5526783d60d1c1e9526583d614fc2f3526385ee1bc40ac501986ba40644884fbd9f7a0d72930c35d07ae0dba6ecc445009a23844d04dfd888a0e846ec8dfc9ecb11140268dd90fe53dbe7b784449eeb3dd42224f5b874216747ad8b3500d93e861d0804d1f4213d2812c3a10a5a37f27d2cfa5074137466e8837f07413f860c682971bba3f82700ce01057a06327e2c18d1bba3f126e6cdcd0e860a5a70dc297204a386a79cc31901123ce4547814ca10b0c6446390851ec93e6e18c8f9b0299497e01d8706a4bb133406186d712093f7e7ef84cca0a7414c0614fa39f461a242ce4ff5904e16727f1c0891fc63fd2813ca0f204e09426e2ca0f122237143394fb99f72283a92dca0f00ba027a92cca6304a13ff67fe8250a4af013429687f29c2b01344f089a0a02738548094c69909e2cec6344c43909e1a946215255909e0e42929c84f09454946427893c9c871a6c20c8e42a49f1a6c144524d8d3600b2925c69b05a136860ba89491b4135760ba86211ab934a60ba854b1a5149260ba876ca48f05d45e0524582ea1baa921c5670eaa052a920c567042a357291fc567027a34a2736c567113e39b291ec567023948ee2b3804aa473159c3c352378ace20ba91ac56709b148ce1fd835f029548c61fd84111ab948be1fd80e51cd948b61fd82baa4570fec4cb522987f62302913c0f113a2390a912c0f1030a310a609c0f112be304a854c0f106f242a2911c0f1167d48860788780a43f03c413c4c9395f22704649521d95f218ac721521b95f2291c6214f4b95f2166c7a5521995f20aba90bcaf90ef9485657c838a9d1f187c1508e8ea427187c4838d2899f7187c2fd8cfaa423187c0ee8e6ca41f187c59c520d8c3e)))) (q (q (q (ReplayFast.packedGroup 6 0x5cc1c292171c5a4b04621874527ed430686587b110522de490f921701664a448608e3527f32b8499f53f795c2434a9facc6118be434a9f9cfdb24ed4fc69cb938925ca4f729f7c5d30c7a0f0c7e953ed9ab23edc6e788351a0a4b1c6e453eb9ab635647db8fbd1b9e26d45618b4f2112315c85a8f7d20121ab412a916b212e3e949f09291251e4c847228e551ca23bdc6f48f831de632cc65890d31b0a2b849f390e11b894fa66ac8fb71b9e20d468292c71b914f9e77b8dc310aa3a8c11a92bb0c1a43d29efd3e1202235546a7853b185e434c3b593dea7cb4f848088ac3169e35546a7928f0a7630bc869876b21163ff47b753e1a02235546a793e0a7c74f745a78c4b19de35546a789ef20124a3c356825522d6425c7d29011275e4f8631e83c327bf422c7fe8f6ea7bb33bc6ac8dcf1f6e402480893db8d5a4f667d28f599eb20952978d3972712377c60692f119764b9492f883522ca4f1c62b93d717da205c70153d7a19624945ee8e02a7a34f4c9e8900922ca4f567be9266a7a733a46ef8eff1f9240247be53d198ae341480493cf1052485c7768dc8a79f302c6048cbf19722fc48658925279b2f748b053bd99de4ef412a916b212e3e949de825522d635647db8dcf169e33bc70b8471182a3b546aa8d3f1a72353c9e08f7d26c2394c9e488e31f9e3e1450292352796371462c8ffb252208cc8458ffd1edd4f2e69e8d391afe24fc48f53c99ca645ac84b90b51ab23edc6778e1708e23e4c76a8d3b1a7e34f469c8fc1147a4efc5028f89066625dc7fa93c518b231446e28f831afe190448f8f5521f94f1e65f8f2b19724b6e8518bc9179a2f3c96d53c58d26373c5a787e11ff64a44773914904b637047798d8520a64f0e75192a2a78332fc7958cb924ce37cc8b28c091816428c492881722c14efe51e93aca77b41cc9dcc6ad2772415a9ddccef20e63e949d3909722d609543569057277204849cd53a1a4ce40247be53b9982a32fc6ac8f2b1f6e40246e78f7d106a2d3c9338df322ca30248518c5717e2418c61590caa75333fc67e8d01111e035c9d48d0519de42249dc93af1f4a425c8b582550d5a402460a8f7d1be6499c8b28d591f6e373c41a8f2b197e302485193a11b914e8e633939f9ffa37629dccd591f6e373c41a87e1211233bc70b8c151daa356c65f8d3f1a723cac57381211716028c9da8dc327723e147538a05273e3fd484b916b1fc609549d686ad20123df49338df322ca302485185c902fa2fc49d153b99ab23edc0908dcf106a33bc70b8471182a341465f8f2b1f9e45ac12a86ad20123df49338df322ca302485193a11b914e8e9d18e1aa76f05f49d653b599de355469f8d391a9e319c6448c8d1ffa4bdc7b793a71eb64e969d28f84a767319c9d8cffd1edd4ebe6aa9312a75745ac5f893aaa75b3efc757904aa75735647db8dcf106a17240be900d27474e8c6e253a999de40449cd93192752356c9cb93891f0233bc70b8ed520e634fc69c8f8527564c0c8b58b8b0146425c97c93a51fe94eae76a8d391a7e3e145028c1519de3e9484b916b04aa1ab48048f7d24ce37cc8b28ae71716028c7f18f5b274a3cac6048cbf21463efc91a8d5b272e4e247c08d3d1a72370c82985d3106a2fc49d58a5d1d5e412a9d5c91f0b9205f470d93a31f954ea609093a6a0eb45ac83a9008a74f385c23890731c023f3c986d30d1f494e96753939ea747156c62d90caa743302c6048cbf19724b1c5f68d23902e4582963cc4d029e432a98cd3971aaa353c98c539f88823ec40a192471fe2154474e8cbf1d324e7c1a589f51b821b049538d23258d4e7e74c93831bce36bc9cec6c11b814e6e9cb8d5524b238529cccc550996437a9cbd0732132374484b930ca72b484c9c9cc331af2187c38a8f5ea72334fc69c8eab22414b1e7478e31258d4e3e6058c0913b2394c711938da0ba4e2e06d827ca71345b46aa8d59204d4e1e7c989b522d63f04806814903da3d2495780671cce422a9c2cd83010e49b29c1cd3f1a7644229c0c62d12d645229bfccf319e246fa9becd491edd4dee80e8de90d7d4de684486bea6ef315462c93611f554dd61d384a122914cde751872714d24aec99b537396fa01bc77c9210a6e31dac31e91aaa6df3a6c93a536d9ae63edc6c28ef6a6d733b46758e6ca6d335247fe53679aa63ff29b2cc07181a3f246f85363886e4a329b0d01320114d7e6d68db9228d4d766de8db1228d37d667a92029df7341477d8df5237d4d6e87a8f531bf54d66932903719d22b746f8535792f608cc6e54f25855234b41c68cdd1b3e367479590611bf225c46648bbb002a471c7918f251abe49da792ceb31a8e35046c18cdd071a3c944d653559fc6425c3ba8fa508e237ac9a9cf931f814d467e48df0a69f34b41548e9b172a37e49a6cf0724ed4d2e3168a3d062e44047c2890d1eed3f1e932903719d237c26eecddd04261fec7e353499f023ee29a3ce6926214d1628e90e8a6873f3c7f153418e4243a299fd2c10136428299eceff22ce3df499d8ce91f914cee9338f3aa67331dc8cd53378c1a379a99ac523093e4cc2999cc0318124cc692f8f3aa65f3a6c7a3532da06e49946008df0a65745945ce925f1802498a994cbc9179a4c9e5be92709ba342646e89097264b45ac6f55323941a4aba990cb4f18fa1dac2d691ab1c72) (ReplayFast.packedGroup 6 0x4ebc2b494351e76497c7768faca84b377c99d8e1f17ee463aa21d3a91daa4e5c9c48d5b1a7e34e480893190eea3e042388f93288640443ba84711f264ea4a128d41288a509476b8d41275241cc6838d0d02ba4ffc808877508e23e4c6ad939727124c647c08ed520e6508c7d2901318c23bd498192e515ce2e2c0518ac31f823fd497c90d31c2623ac05393bb1f954ffe84b916b04aa415c8b582550d5a41cc9818d5b272e4e2498c8f8120223b546ef8d051ca604845738b8b01464e9c9aa8f5b1c26029c39d84af1f7e3c3492394011dba4ffc8b582550d5a356c9cb93891f0234145a7902f288e1e5ca15863d07864bdaa23cd3b1a72163c88053ff8ba6414c80493ff205e3df47d58385267631449288c03180a41a2a22d2fb26023e947be909722d609543569008a8874e6c1fa81d90ad24bec9808f7d286e4d848048e530d5a09548b590971f4a350c6ca8d9b285240ac5a7943b1de63bbca2092911dce00a48a490530d2620b47df8f0d1f0a3f3c4719355280210c4a1954419a7e34e461e943901a63c847f8882d1f0a45247e78ee7287f1394a1ece69235550ee7298ed5272e4e2469f8d39190e3fec62c94391f96034c7908ff1105a3e148a48fcf12b60ccc8035439a72e4e2462c8fcb19ba501aa19cd5b272e4e24a198f80a86f15a49808f7d0eea11c47c992fb1a823e9484b916b04aa1ab480454359c3e2fdc8c75433a5223fec7798fbd1dde08cc7e5543198fa46aaa17ca1f164609f2a16ce37231d40bea008d051a7e34e475393ff0862446c740942b272e4e246ad8ee711d60f0c6f38fcb13ea40baa15d29118a240247d553bb9f7e48262189400a84b40443ba8ed51a7e34e4a12825522d6425c9048cf51a0e34340908b8b274e4eec7fa5209a84a09548b5909720224ea43ba84711f264bec7d28d9b1a86356c9cb938926323e0476a8d3f1a7232e4904942504aa45ac9d48c871d69482677981211716028c7e78ff52412414a75ad09720221dd42388f9325f63e946ca8d431ab64e5c9c493191f023b5469f8d39197204845c580a31f9e3fd480392099f0a154422092091f624e0c709834b1d6950a66cd8d95284f50747de5425a0224ea43569423212e45ac80893a91daa32fc69f8cbd1a7237aca12815d02424e9c7c28cfb0aa1509680894251a0e34349de54259bd63b6c9d48cbf197a47fc121913ea83b507477b53019bbe508477f5417a0124f54a0b5423a84633d49808fa4a847377c77f90091efa50867e48c012675507e8039053283b321c779541b9802497aa0ccc4920d1505e6ef8f3b1c3e50565fb8b25231d504e62589ef251d4ee631e83c327433bcc777541191d63cbca07cc2f21a54f7e63b90dea77b41cc9818deb1daa34fc69c812117164e9c7ad93bb9f0a384c7d88440a7534e5c9c48d5b19de30546808cff27524eec26e940b1efa4d849f88ac3277a3df485a8cef1c2e11c46ac90891f6e4024356825522d6425c7d293af28124bcc6288f8327be3164069940ea77b404498c939b1f024ef470b84711f263b549cb93891ab634ec69f8d3922d6425c7d28c6118be3bd4869812115ce028c47593a71f824be47e58f850a0210c4a088a04a77b09543569008a7774ea467492f1275233fc6808cef20e64eec9de90111f4a425c8b582550d5a415c9e893c7274245929ddd3a919de385c2388d0119d23b548398d3f1a7243c43288f0d1f0a4eec80893af02422b9c7c48255277150467df90fca81f3c446e253dfa2d63e4c76a8d5b1a7e34e47eb8ff11f0a3f3c31d89e31f824ffc6e152f399de422480486ad04aa45ac84b8fa5275e4f849f88b4f1ca64a42a05ced520e634146ac92e91be63024605940b25d2385c2388f931daa41cc6ac812115ce028c979940326aa3f0480882551f6e415c6e78e5327c22d3c56193df25254bce6058c09272e4e248398d051ab634fc69c92f31a0a41cc6ac8fb71b9e2d3ca078d591f6e373c0bf8c0b1812385c2388f931a0a34ec69f8d3922d63f0484b8fcf1f4a3e145028fbf282215943cb90fd1dba41a47d593e526c150462c7904aa81f0954356905720123bb46e452f3a0224c647d293a726aa3e0484b8f8522d6281412a8fbf0d5a415c8048e5327fa500476e90691f5627a4320905325e6174c5a79290a8174e6c9d78fb71f4a373c84b817f22d6095435690572012394ca0593550b1e50346e2940701a63f5ca008edd0c823eac6289068a81b35649cd8fb71b9e2d3c9cb8d551a9e31647fd92910466422c7fe8dd8a81735647db8dcf169e394c7d2909722d6095435687e11daa34147b88d3f1a7212a44718425274e3d6c7c28a05028648d49238f111b8a31648318ffb252208f477382331e9a4bdc74a834b1d4e379aa01ce1708e241cc6ad8d591a7e34f469c940320223edca048dc3281650041bd8f211e1a3e147e7916b04aa415c62c8dc50b1e5012a01d2e920e6341469d8d3f1a723e949d390971f0a45ac50282551f7e1ab482b900918a23eac2c79402a81734146ac89e908624ddc6e254099aaa353c9d954079a7a34e4a02cd7f123d500e3cb9100a80334ec69c91050aca43f29ffcd3b1a721e5c4f49104a7fb05fc84e93ef126e4a429fdcc7710423d9a787cf0f22014fde3b4867522c143066058bf118ae39748608c0b18122fc462b8e5d185630b412b928f04fa)) (q (ReplayFast.packedGroup 6 0x5092a36d42b278e315c5f793cd10522de4a35d217180e387c72991d525223fec64e8c92a8a7356c6ac8fb71f7a4a447fd9452a8d34d5c94854618c5a3e12a33d3a91bbe4cec7be94672752510ca1593b7173a498c9e3916b212e42d4a3090b527524ef4a21942b276e377c99d8b9d24c64f1c76a945920215186a308cf528ca3e92a33c2550d5a4022a32cc11181e518e492881704f951869db8d5b272e4e247c08ddf26763df4a0b88351e76314c92f545f9816302465f8cb904ca0dc48b0545da1123dec7d2545b98ae4f92a2ccf7b1c2e11c47c98d5b1ab23edc7de8eaf18ae4e5c9c48f811efa505c5a78e5305c6224c7fd92911f823e0ca29cef326ae37a46e280291a5e19046e18e9b289d4ede85a9040a77b4ef47be93b728a5314e7d68bf1258d515633a876904f9514e12a86ad20114ede9d48ed51a7e34e48b59097276e356c9cb93892752510ca158f81277a3df4a0b88351daa32fc6ac8cb920223dec70b90b526c211c47c99453278e3abca2a8c03180a4f346228c5318b63e0c6e28e97124a458433a94591f8151567579443278e4ea480890b520823dec70b84711f2645ac76a8ddf1e76515c9d78ae71f8251549d553b78eea508c9db8471202630648448f9325f6341c6868923273604845738b8b274e3f047fa8e13014e1cec9d68f0d0d763e129dbd16b212e356c9cb93892752510ca158f81277a3df4a0b88351daa377ca118fa5202633d46a08d431ef650a485a9041173a4edc85a90411ab64e5c9c493a9288650ac7c08f7d282e20d4600925f22ca4f1c9e68c4d1f594ede79d926324be4edc9e38835272e4e2421c93cf18b63f2c171893f26aa45249df8692a76f4edc9cd54598c82513a9d5d0b520823dec70b84711a7632fc65e8d3922ea497c7df93ab2201515e65f8cb91246497c6048c0b1a47249469154559c2e11c484b8ed51a7e34e46838d0d02422e2c7e78ff51c26029c39d93ad1e1a1aec7c25453a75242d48208b9d22ca498c600925f12464ebc70f9414a8a3176421689e725ed513e69d8d3927e64412a26c82121c14edea2193c727523b549cb9389279e2b9c8798c5b26aa04ec9db8fcaa82f4e5c9c48d591b9e4b947db900920221ab412a916b212e3e946ca8d9b20554ef66ad939727124ea4a21942b1f023b548398ddf1ab24ba4933933b2602459467a8d0b1a0e34349e38bef277a4ea4980944324ce45949e38ddf26764ba4a158ed5106a4f3462d92091c3e50529dec5d31b9e3edc8088fa5212e45ac12a905712464e6c70f8b8b01464ef47ad90531dae384c74c91d510b22de480a93cd188a316c94383ad1f95482667a8e1708e241cc6ad8d591a7e34e49049011275e3edc6e289231afe415c12a943527fe45ac76b88971dee3f3c7558a65282d482667a90731ab6356469f8d391f4a425c8b5825520ae248c9cd943527fe3edc6e28ed7112e3bdc6bf93a71d56068ca0bcf851fe24a9aa15d39720e6377c6aa8d591a9e3244633931928123ff47bd8fb71f4a373c84b883522d6095435690091efa499c99d930122ca4f1c9e68c5720ae387c49194151bb14f365f78c05180632fc65c90cb124a4f32a21d3a9272e35546ac8d4f288642247bd8fb71b9e50ac63394091ffa3e9484b916b04aa1ab48048f7d260215a4a0b8dd8a857510c6ac8fb71ef6385c23890892752356c7de942b1bd23bdc77992091efa4024356825522d6425c7d2944d28864ea4a1593e6a89b4d840ec93af024241e47e7544b98ee3d9a83cccdd22d6425c70b84711f263b5465f8d3f197a34e43938f85140a1544220923519f63ec483c8d071a1a163c7098fc1077e3fd29f3d0891ef635647db8d5b1dee3ef46f48ef324123df480486ad04aa45ac84b8fa5216a373c5a78e1708e23b547298ffb18b231446e28f831b0a51249d7812101463f3c6e187271d364f9aa24ccbf197a34f469c85691e4e48d48ba52099ab23edc6e78b4f1ef63b546ef8d3f1a724cec9808e1f0ad205749048e531ff630ec62c918f1b8a3b5c44b8cdd164a1e0ca0393af01a64e9c7f88f84a413387c839901320ae09548b59097284650549d7542b9ab63564a218fb71f7a373c7bd90892752321c779902f2856373c6ef92091efa4ffc99d542b9b8a511c63a8f7d20e6377c6aa8d4f26764c042b4815d2026415c12a916b212e508c9d780df2636399c9d854479c2e11c476a8d5b197e32f480493610d5a05740ec825522ee45ac92390971f4a4ebc0908b8b01463f3c7fa8dc31d4e27d474c87371bcd50967098ff4a413385c2388f931daa356c65f8cbd20124d84356815d03b209548ba916b1f7e425c7d293af15ce028c7e092091b8540be6ac8fb71b9e377c8178c4b27fe511499d502f9ab23edc6e78b4f205e3b5ca1292911c7231f48d5502f9ab635647db8fbd1b9e2d3c8178e5325224d5c3c18dc4a05f356c6ac8fb71f7a321c7798dcf169e3dec70b84711daa32fc69f8cbd1a7240bca238dcf169e18f47299290a88f4ebc2b4930123fe3df4220847b1ca640247c292910d5a3b9c12a914922d6096c84b8fcf12ee3fd2817cd591f6e373c5a78f7b2112377c7d2909722d6095435690091efa4cec7298e1f252232745fb918ea7ff1be4a1a5445a16a3eb2a12cd591f6e373c7bd90890c7a42d48208b4f1bbe50947be90090d5a09548b590971f4a) (ReplayFast.packedGroup 6 0x1ab4804507982ba4beaa23cddf26763df483a8d5b1ab242247bd8fb72012385c7de944726c21ab42388ef303b20954643916b1dee425c7d293af024241e47e75403a76e2e749dd926328e2377c99d8f7d27524e5c9c48d5b1f02505c5a7940320221dd42388f9327b24bec2b490b52736394c0e5929118963eb29ecd3d9280640446ef93bb26763df47d2909722d609543569008a8834eec6ef933b20123df29ecd4031bbe4eec99d8f7d1ab64e5c9c48f81282e2d3c9db8f3b275233d492f90b527b237ac8b593b71bbe4eec6ad94291b3636546a18d41280640443ba847126763df49cb93891f02505c5a78b9d24c651c49d48ecd1daa394ca1d8ef319ba3bbca20929128663b9ca158f10a7b34e6c0e594131f5950ae8a493a59e4220b2a01d3b7173a4eec9319471205e4f9a9ddd3a9272e41cc6aa8d591a9e33bc6808cff27763244633931928123ff47d28fb7212e373c8b58b4f04aa1ab48048f7d24ce4594a3884dd01ae376482b8a710396500c9aa53bb99de41cc6ef93bb20224e949dd90111ab64e5c9c48f8119fe340467793a91d9a50ac26e939b14e2072c9ec8ed5272e4e246ad8d3f1a723bd49728b4f1ca604849489439274d4f667d29355212e45ac12a86ad280240247be53a5a74a51c406b905719764f62a00c1cb22d6095435694011b9e2d3c8048f7d2805500676a9397271234fc69c9403169e048405185d3274e414c7c28a051f7e500436a84311f9550e6a1c9479a0023e129ddccef1c2e11c47c98d0127523b548398d5b1ab234fc69c90891f6e4eec6ac8fb71b9e2d3c67f8d0119de4ea4682942b09ba4ed412a86ad20123df46f98eed1b914eee9d2947109ba035c82b825522d6425c7d293af14e204840518fc11f9e370c36a8f851b8a4eec50253b59ab23edc6e78b4f2112385c2388f93216a45ac84b8fa5275e29c40e58fc12806072c6ac8fb71b9e2d3c729929118963eb2a01cec11daa394c09080a328064a429d2d16524ce3df476a8d5b1ab233bc6748d0119fa42d49b09041111e497c60690090d5a09548b590971f4a4044a0493af1f6e04845c580a3274a370aa38cddf275250ac9e394711e7641cc9da9479276a4044a388ed522d6425ca11901328da2a049cd547984aa415c9db93c727522a04a2b939aa0eb4c64a04945d212e41d2a36d16b212e1dd42388f931d9a248c21c92fb1f4a35046a191490d264eb41649354a76b377ca38933b1efa42247bd900926c21ab412a916b212e3e948258a81275d412e70b84711f263b3476a8cbf197a248c8ba93ad05923f02a38ced5272e41cc6aa8d591a9e340467e947121123edc82587e118ce50247fe945d212e45ac12a9057111e37640908b8b01464ed2825cd0119de41cc8258d591f6e4224677916b212e3e948b5909719de385c2388f931a023b3476a8d5b1a7e34e41648a81026e3f049d7900d275a28143498f851f9e0ccc4bb8dc328da3fd2825c25520ae223c9e45471a0e651c48088cef1bbe45ac84b8fa51976223c540939aa8e3095482b888f15024e6a9ded3bd01a54f167eb90fca74b33bc70b84711a7e34e484b8fcf274a3fd29e4cd591f6e42247668ed51ab634ec69f8d39036a0b245408dc5275e51749aa93ad140a20147c28e01066625dc6e18f5b1d320eb421890fd20d643d41bd89f51d464722a15d42b26325024a2e909722d6095435690091efa499c8b29467278d50ae9db8b9d2856498c8b29267216a4f246258faca793356c6ac8cef276e4594674925f181a499c7be90090d5a09548b590971f4a40447db8fbd27e22d3c9d493c9275e072c066928f252218d429d8e392356372aa15cddf28564cec9e2947120221dd42388f9328563b049d48ecd1daa412ca388ed52752514c9e3504b9d5e23c47e0904b09e2482c89553c584aa1ab48048f7ca793356c6ac8cef276e4594674925f181a499c7be90090d5a09548b590971f4a40447db8fbd27e22d3c70b8cff1a024ea47668ed51ca64a449e49357084a12a46e28ff5280e48d49e25477836a3f2aa3ac97b28e708cc9d054539a1234348b590110eea11c47c98ecd1a7634f469c82c9026e514c7e054719bbe50ac99d8f7d278e4ea47668ed5197e32f47bd90091c2e1ab423882551f2651c47bd8ddf26763df480486ad04aa385c23893a91daa51baa38d1751f7e3abc478904b1f8151be6848d0d22d63e4c7668d3b1a7a34e416481371f82514e8069425a2860b149decfd71d5e4402a15d3c7285633bc70b84711f2633fc68093c727523b3476a916b212e3abc4788fc120960dec79081b5277a4044a328fa4a857095435690091efa37cc6048c0b28c551b67c384532291519e6f98c0b1812518a9decd59280e3712a21ca1b1b814ea69d49443277a519ca3690b528ce30146008c03180e4ea4a21942b276e4ef46ad939727123e0476a8d3f22ca499c92f8f7d19ea505c8048e17169e1ab423882551f2645ac84b8fa5202250949db94671802459492f8cf5180e45ac84b8fa528a645ac84b93b728ce30048b2925f19ea385c2388d0d1a0e3b5469f8d3911c610947e78ff51c261cec7869460a8a72b9c9d754259f8250947578e1f1ca650bc7c194531876463c76b8897277e28147c45425a752510c9db94671802459492f8cf5180e3e9470b8d0d1a0e4ef47608ed5275e44b44fb8b8b1f76))) (q (q (ReplayFast.packedGroup 6 0x35648088fb71b9e2d3ca048d5b1f7a315c9478cb31de64c846f454379d8240447bd8cbf197a50dc9dd8d0119fe50948088f7d20121ab412a916b1ef6385c2388f931a0e3ad47e093b7173a32fc65c944722ca497c6048c0b05c6036c0b0915e9a0f4044a048f7d20121ab412a916b1ef6385c2388f931ab23edc6e78b4f1ab63ef46838d5920223edc6e78b4f051a3dec70b84711ab650247de93b71a7e34e4a23916524be394c9c78fcf1f0a281491a94409a0f3f047298a3d277a5102a1bd1ff048644aa75ad0971ab240447db8dcf169e0a347bd8e1708e2356ca048fbd276e15cc2dc84631b863fd47e78e5522d2315c9e3916524be268c7118356a2d339547fd92911de600a46f453a99812302ca2a5441a796371462c9468a88f0b8c9e35425a4ce519ca1253bba0e64eec6038c15288e51049d48f59260245a483a8f7ca2d345a4a2094472776305482551699ab64e5c9c48f81277630549808f7d282e45a49d493bb182a301c8b590971f4a51746a0939b27fe3ad28b4c2550d5a40227acccf502ba3d629d4d3a927763054a2394412022412c9d780cd1ab23edca1a8dcea09707642b493611efa4c02a20d44727763054603939720e635546a7944118ce502483a8ffd1efa4c0482591691bb151069dd8c0727525104a1b8d071efa3eec7be8c0118064edc65f8f2b24be4594851946d04aa1ab48044d07a86e5104a2393bb182a301c9d48ecd1daa41cc933930122ca33d46838d0d1f4a425c8b5825520ae4f249cd8a7117164d547ad93ad014e384a7ddccf527cf3e94804946fa12e51bc356546da2d6425ca2e8a8127354f2670f8c031e5632fc8518bef1ab23edc6e7918f1dae4f22a1bd4411ab64e5c9c48f81288e4eec60a8c011806301c9d48ecd1daa4edc8398cbf1a7e34e4795904b2602497c7be9165282e428c5f7943722d651b484b9013284550de6f58fa51c3e463c76b88f126aa4eb45028f85112e3802825ccf512463d667d28f5920ad51be8b58254a8834eec60a93a91d9a3b548088f7b1c2e11c47c9944120223deca2393bb182a30049d493b728de3df480493610d5a248c12a925f20965092a37d447277630546019073197e3cac933930122ca248c851905728de0952a20d3af14e245a47be90090d5a09548b58fc1212e51046838d0d275a029c7098b8b1fe951067bd8ecd197e32f49d69174a2d34ea49dd8c03197e3cac93391651502428aa12d165278d511e9dd8c1518ba4ea49cb8d551ab2353ca238c7f18ce321498c90751ffa3edc7be8dcf26022d3ca1285691c3e394c6ec91a1039630dc9485425a88e41d47be926722ca4eec60a930126325024a2e8c03180e4ea465f8f2b214623c49aa8ecd1daa509409b8e1aa88f511c12a86ad22d24eec60394411bd63e949d4943727ce4e6c0e58d5b272e4e247c08c151d9a193470d8fbb1efa505c5a794151c6e4a446258fac9f773b5469d8d3d2602341c6868d091716450c7ad82c51f76384aa23d3bb180e51049d4943727ce4e6c0e5877508e2511c6ad939727123e047668ed522d6425c7d28d411b2a366ca14902b169e505469f8d391c6e389c94894391f9d4f9ea2393bb182a40bc9f35437a8821dd423894471ab64e5c9c48f812776305460393a91d9a15a4a1b93011efa505c8048b4f0d5a09548b590971f4a350c6ca8d9b285250ec77993ff1ddd5106a2393bb182a404481793e6a88f4eec603944728824ea4a158deb1f4a305412a86ad27aa51ec9aa8c031e5632fc8518ecd1daa04dc70d9425260240247be547d9dae18b48c78e271c01509669d8d3d1a7234346849424a8f723c49d453d5a2ca40249ea542b8eea11c46ad939727123e046008c03180e3b549db8cbf1e5645ac84b8fa519ea35046a18d951b36497c8159165214623c4a15939b03960334a16542b97de3b3469f8225285a463c7738e2722923f0c7c45441a88e4eec60a8c03180e4ea47668ed51a7632fc69e8f2b28ba425c8b582550d5a40247be9267260245946868d09214623c49aa93d9125a3c648a181371c354f6669d8d391d5e4402a23d3bb275235648088f7b1f6e385c6e784711f26511c9d78a7103960334a1693c722ca499c7be90090d5a51849dd93a9288e3b0460a8ecd1daa44b49d6813aa8c33f0412a542d969e315c5f7942d2521511e80893bb288e40447bd8e1708e23e4c9dd8c0127523b3476a93b71a7e34e48b5909728e2497c6838d0d28c23434683916b212e40447bd8e1708e23b5469f8d3911c610947e78ff51c261cec786862d1f0951867e093ad140a029c7098ff512ee51847e7544784aa1ab48048f7d24ce51c2a37d0111ef6385c23893a91daa51baa01ced70c5a463c7138fcea77b34ec69c93bca8e335647db8dcf169e356c7de8c03197e3cac8b290a31c3e394c62b8bef231e4a447fd8c9d1b954eee9db8b9d1bbe4eec99d92631efa51c483a9403288e40443ba84711f264f6483c8cbaa7b34ea49dd93b7173a498ca388ddf26763df483a9403288e4f649dd93b7173a498ca388ddf26763df483a940303b2404ca2053d9a7364f64538944720224d543ba84711ab64e5c9c48ddf26763df483a8f811daa34fc69c94231f4a404c67a8d411b3637aca14916b1d6a04840518c871f9e3bcc7c286d520a6050c7e58e99075a3a9c923843121e94f6684b916b04aa) (ReplayFast.packedGroup 6 0x3ef49dd90731a0a3df46f98c091816511c77393e120ae09548b5943721da3fb41908ef3201a37a4757942f085a2e3c7d58dc51b8634b474d8235114a1a64a299276a8cb4cec79d8f7d24be4d8477694449c2708d493b54539e66453aa1bcee720223dec70b84711ab650246ac8fb71f7a1dac2b78de91dee3f3c7798eab272217640a18dc51afa3ed2a23d0ef21aa1c84a23546793d24fca9e4d3c928ce301ca1b8cf51f4a425c8b582550d5a4f549e38c051806348a5fdce27112e463a9e4d46718024edc92f9165278e30049db925f22ca30146018d22a8cf50dc9dd93972712377c6ad9209278e519c67a8ce926763df483a8f81289e505c56193c91bbe519c674933b1efa356c9cb938920ea3e04a0b9437289e33d490493c70eea11c47c993bb17f62a04164939b1ca64024356825522d63f04a29909708c63e947e78c0f1822384a5fdcddf19d24cec7be8d5b272e4e2483a8f81282e0a3441a8bf124124eec5fd53c9a7924e6c54094811f4a425c8b582550d5a4022a44c56f20352fee62b8e5328562fec5fc8356a8cf50dc90493c7276e377ca33948919de52149e986ad04aa45ac84b94651f49522679d925f1812302c69154679efa519aa42ccef290950ee7f89390a903318462f90eca847377c974933b19de3e9265dd0731bbe404c82b8cbb04aa45ac84b8fa519de508aa27d45d28de4022904d3b7173a4594931926719de33a47be925f290b30349f35457a01a150c7e05437a86e515c8088d591f6e373c1129434a77b387ca0a5437a8ae50dc9de8d5920223edc6e794851c3e5052a42d48520223dec70b84711f2635647db8dcf106a50248449073275e248c809905727aa09549e6916b18b60b8ca1a92091f82225ca2753bda8ae3004a1b90111ab23edc6e793b7278e45949ea925f2026248c9d78e1f2829513e2318fcea90b30048088d591f6e373c41a90b5276e377c77f925f1f9245949e68c4d1f594eae0be9486a8af50dc9dd93b7173a377ca2b93af275633a499d92631efa4f1c9b08a81205d4eaea2b93af27764edc5ce8ddf2756515c9d79485150250dc9db93c722ca499c92f8f7d26c240449e3916524ce3df480486ad04aa302c6048ecd1ef6385c2388f93216a34ec6ac8d390daa12f46e28fc11a663abca178f831d2e1904a41548599fe3404a2b93af286e40447bd8e1708e23e4c9dd93b7290a4594933925f1efa40249b086ad04aa513c9d48fc11efa4024356825522d62fc4a1c93bca89f4044a048f7d20121ab412a916b181630247bd8e1708e23e4c6ac8fb71b9e0ffc561828d216a356ca3d8fc128723abca178f831a563a5ca278edd0c8227a46e28dc31cb6279c8779481224552169e38cff1a02515c9d7943720223dec70b84711f2635647db8dcf106a502485a93bb1ab62fc4a428f7d20124d84356825522d60b8c7e093bd287650ac6268faca90b37cc6048c0b1a454eae79d9263278e2a049db925f260240447be90090d5a09548b58f7b1c2e11c47c993a91f8250e475793aaa05f40447be90090d5a09547bd8e1708e23e4c85a8d5905c63f0475788931f0634ac74b902f18b65214a438dc4a05f40447bd8e1708e23e4ca048f7d20121ab412a8d591f6e373c1718fc117e245ac41a8d5b285650ec81754878c824fce9f98ffea90b356462d817d1b89520e93b8fdb9fb6419aa40cc2928ff39041ab5439a12e35648088fb71b9e2b0c6ad94091f7a3dec70b9438a8f7302c60493b7173a32fc65c816101b6457aa15d0cb17ce348aa1dcdcf060e0a345fd8bff17f20d5c71c8e5b1b8619fc7e7856f21cd4ef68088d59205e316c6e2817d277a501a817cd5920223edc6e7828d106a502485a8d5b21963abc40b892511262f9c13e8f8317f62fe46958e97289e0d5c4f48e5b1b8550e6a1c87210a3a3bcc7fa8de90f521dac6e18b8f21a950e66ac90111f6e373c5618f7b1c2e11c46ad94091f7a43b4877876b0ade37a47e78ef30cfe2a246e14d23997e32e469153c18af20eb46fd5457a86e4f24a2b9437111e4d847be93c0a8af50dc9db8b9d1bbe4c0479d92631efa4f1ca2b93609c270a34711892520ba09f29e4cddf19d2248c99d912da6c23df2a36c4630b7251062b98fcf1fea370c71189a31cb60d5aa1bd0111ef6385c2388d591f6e373c56193bb1a7634f4760943719d234346849441275e4f84a368b2521aa43a4a168ecd0bd64f1c9ea86ad04aa45ac80691430366482c896546da8824ebca1b8ce9276e2e7493193c715024044a048d591f6e373c5a793e118ae356c7de928f15864eec8778cb31de64c846f45441a7765104a1b8ce9276e2e746ef933b24c651649e35441a0225024a3892671efa40243568255180a300c7bd8e1708e23e4c6ac8fb71b9e0a349db8b9d197e32e470f8e5320ba51648af8bd701b6463c7e08ed720225024a3892671efa4024356825522d63dec70b84711a7e34e444b8fcf08c63e149df8a04a8b335648088fb71ab650247de8dcf169e315c8b48dc31efa402435682551ef6385c2388f93216a0b8c7c69458a86f4044a0493b7286e300492f9470a86f50dc9d793e11ab240447db8dcf169e42d49dd93b7271e2a049e3916524ce497ca098faca71f4ebc9f08d5920223edc6e78ac31ab650247de93b721aa43bc68393c722ca497c39094479de61dac6f44d07a7c2)) (q (ReplayFast.packedGroup 6 0x2fcc06d918f26aa3b5c280864127e63ffc7408e8306f63c348908897274d50ee6e78fb726324e6c7c093ef292f394c70f8c01164a2fdc8c990a923aa485ca4b8af90b85525e059844d10ea384c94990d521d20d5c659864d292e2ebc94a54979db231841515465a61a4034992548ba0121ab412a916b212e3e946ca948aa0974bcc6ac90111f6e373c8258e1f282952665a794151c8238dc9489293187a32cca22d3711b95412e8088d591f6e373c5a7828d1ab650247de92f3182a30146008c0327924eec6ef8eff275e15a48258fc91c3e394ca22905d189609f47fd8bf31de6463ca50c6f91bd14bce6ef92f326763df4a50916b29324e5c9c48d5b1bbe4bcc99d8f7d20ea51943ba84711f264f24a4b8cbb02ba4bec84b8fa528523f2c6cd8d9527763e04a0b93b71e76497c83b90b51f063a5c698944f28764e6c56186d529224d543cb858f27e627a4a28949aa94309543569008a93f527436a949aa93b176421693a0a93743bc86a87210ed64e82a4ccddf25e64cec9db8f3b27925194a4b8cbb02ba497c83b877508e23e4c97d90b51f06302c604949326aa058406d827ca92b02940d183ad283d41de6058c09285d524e2808d311d2e524aa48cc0b1812058406d827ca92f51946ef92f326763df483a944f28764e6c6ad939727123e04a0b8b4f1e764eeca4b94911bbe4bcc85a8fad2675525ea4b8cf51ca64bf49488c591f9641dc80454979ab64e5c9c490751f02505c5618b4f0eea11c47c993b725f6497ca4b8d5b272e4e247c08d951b3650a49dc9494a92f3e9484b916b04aa1ab480452fda72e4e246ad83c311d618f497e54959f963cbc61786d521dd52466ef92f3276e4f2479d949124be394c85a8cf528ca4cec7be9075289e50ec9cd8d5b272e4e247c0941715862d3c3ba84711f264eec62592d91ff64a44299863d2012383497b86ad1d2a09548b590971f4a303c60893091d9a34d4a1784bd1f063f04a49c797290d524676092f328764f2465f8cbd1a72305c89f813b048648d466e87831afe3cf48ff548b9b364ee2a1dd2f328ca4f242b48ddf26763df46ad9397271241d47c0941703b232ec9db8f3b24be2d3c77690b51f595236a1493e6a847302c604816101b609f2a47cfd720cd4bcea3293c901ae32ec67793972712356c979948f28461b5425e8ecd291a3df4a1d90b527e23eb2a1dcfcb1dea4f9aa46d4231d9a4bcc25e86d51ab64e5c9c4948f26323e04a3293c901ae32ec67f8d011a0a4ba46f99355290a52346828dc91ca6312c9fe943b06f63c84a03548d9f96373c5a78eed1b914c363ba847120e6386c806930ca7e334d47be94851ca64fc45a78d5b272e4e2498c8f81216a33bc3ba84711f26312c96c92911ff64f4c299863d0d5a4bdc12a8e0d22d63f0474a909708623e946078c11285e3e0c3cb93f2a8474bcca328cef2776508c7be93f1158652047d2909722d609543569008a847356c9cb9389291e4c647c092f328ca4f2406b8cbb277637cca11909722d60954356947f291a4fbaa3fce531be64ba4686943725224a4c8778c3d0a76309c095874511ee408c925876b28fe3d2a686c173242e1d1487790d50e421dac811548fa8ca35647db945d1b9e425c8b582550d5a40247be8df3291b4f246829009169e035c65d8eed1b914bcea3293c901ae32ec26e8d051ab24e6c7db945d1b9e425c5a7916b04aa1ab48048f7d1be63bb46e454659bbe5194979933b1e7640447be90090d5a09548b58ecd1ef6385c2388f931ab23edc6e78b4f02fe42d49e48d3b1a7a523476d86d50c9a12f46e2900d1f82523c6868d0902ba450c9b081b327c2394c789929118a23e0c3cb8f2ca91f34d485a93b7197e32f48ba917723fe497c7a88243227e35fca47948b1f59523e6ad8d591eda37ec45281a31b4152366ac90111f6e373c5a793c9276e4ebc2b4904b24be3bb4a22548b9816302476e864128323e0aa1dcc0b1812341469d8d391d5e419c76e864128323eaa979d3c909ba4ebc06b9465202235647db8dcf15862d3c85a93bb12ae4bcc9b093e121d250dc729929118963eb2979d0111ab251949e484dd275e1b546e284bd1d9a3dec70b84711f263edc6e78b4f02fe3df46f98d051b92302c60493c91a6a035c67f8d011d3a41cc6828d3b1a723bb482b82551f823abca038d7f05ba034c9ca8fd71ce6419c7d58edd2831514e4ab8d591f6e373c56190e9169e356c7de9341185e3bcc94986351bd238e49b854379be630bc72992929c27312c7299290a8cb35648088fb71b9e2b0c5a78d5b28123ef49e493bb1bbe5194674815d0ad24cec9d78f7d26c2394c9f090ef21aa4a4c3b58cb31b9551966ac90111f6e373c5619409216a356c7de8f7b27924eec9db8ddf197e32f4a3280d71a62076499d8f3b22ea45dc9d78f7d24be3fbca2390091812302c356825522d6384c7738d5b281235648088fb71f7a3b5c3b594371bd23bdc7468ef31f6a17646be8dc49c273fb47798de91d5e50bc2168b8f1f0637146e18e971c2551966ac90111f6e373c5a793b71bbe51946ac90111f6e373c5618f7b1c2e11c4a0493c92776356c6808cfd19fe13749d7945320124d8435692f327c2095462c90d522d637143b5856f1e223bdc7e7943b01a5514e9e484dd275e33f46808d5920223edc6e78ac31ef6385c2388d5b2812) (ReplayFast.packedGroup 6 0x46ac819935726c1537699d8f7d29ba53249b094591f59537680894091bbe4cec7be8d591f6e356c7de93c929ba371466e838d29c24044a048d591f6e373c5a78d5b28d23ef2a70d3611a62538470c8ef7190e3bcc4b19285001a41bc7578df8a9c3377c79d933b202242d47bd93c9276e32fc65e917724be3c5c82a8e9720ee3e0aa6fca6515d25072a2ccee71ab240447db8dcf169e356ca048fbd189645a49478dc3025e0cd477954dda02250246ef933b1efa35647db8d5b1f7a4f2469a94dd202242d46ef933b27923eb44578d351efa402435682551ab2356c7bd8cbf197a536c34991751c3246042b19459222553769b094dd1c323bdc6438ef312c64a14006906f1d5e378aa6ecd7f19ba22bc69a90111ef6356c65f8d59197a34f469c8cb922ea45dc83792351ea248dc89d8f2722a649f44528da0a9b741bc7578de2a9b308fc93e54d7a98a0b72a6acc771ab240447db8dcf136a35546a78c4f1ffa3dbc5068e63255e437c867899d08d646ac84554d398ee40447bd8e1708e23e4c6ac8fb71b9e2d3c6ad94091f7a4d5c62c91691b8615cc7e094b590d652d2a68ca0d2761533e7328c7709ca53363e591aaa8b33b548b590111ef6385c2388f931ab23edc6e78307169e356ca048fbd1896384c72991691ff6370c779881d0ae637a47e78fc1193a521e71194bf95663b42a20cf971bcd2f7669a8cdb1d3a234c6bf94a517ba3c4275acd051b924ebc469949b071a4044a048d591f6e373c5a78eb51b8a356c7de8ddf1efa51a46748eff1f92302c6048cdb279241cc6828d3d1a7232e4a0c8fab1a5a510412a9057298a3c2c74b82dd228e4154793800d1b8241bc91b8a1b24fa44eaa0ccd5920223edc6e7817f1aaa353ca539418a9773c1482a54b79b6a444a75ad49b19b63a749d793c91a7a34e469a88af11a635fca52891f17bb3a249ca82dca0673c2c888544199d2377c77f8f7d1f92336c9d790111ef6385c2388f931ab23edc6e7828d28124f246ad916b212e52447e08eaf20be510466d8cb91d8e16e407b9032a8833b542319440a8db39bc0898f1ca997243c9d8549ba75e526c6ac90111f6e373c5a78d5b28123ef49db8b9d1bbe532ca4d8d5920223edc6e78b4f1ab650247de946d28764c946e2946926c151b680894092936402435682551ef6385c2388f931ab23edc6e789b5169e20d485a8d5b1f7a4f24a368bf117ba526ca368ce91d3a404480486ad04aa45ac7bd8e1708e23e4c9e48cdf11a635fc49f94a5280e3a2416e8f21272a20b4699911105c64d8476a8eb51f812f766e28c7718b606d4a3482e321964d847e08be717ba3abc492889304fa3024a5b8df2a9974cec93193c7299652ec6e29469297e4d82a65d3c72022502480486ad04aa3dec70b84711f2635647db8dcf136a2d3c85a8d5b1f7a4f24a6593c72022402435682551ef6385c2388f93216a24fc1718fc1290e51649e35487a90e4d82a65cdc518ee51a462d81b526c20b8c7e08eaf112652daa64d4bf1f79531e2188dfb1f2243f2a62d015223e530e7409054a98331cc0a48f66a97f12ac2db941ca90f34cca4354b79f063a5c6959055001a3fbc93b8edd13d23d9c86f8dc3194652daa31cc091816518aa43ceaf11263e0c74b9486a8db33a4808940920121ab412a916b212e3dec70b84711f2635647db8dcf051a4f249db8d5b278e459492f88d328da4edc67493c722ca497c8088f7b1c2e11c47c98a3d28f63f02a36d46d276e33a49e3916528f6497aa36cfc128da52f69df8693222151a662c9468a8db3b54a3654bb9ab240447db8dcf169e356ca048fbd16d6256c9b08dc318ae45a2a5cc6df296f1f2c6e554b59ab240447db8dcf136a35546a790df296705249d854b19e6649daa57cc5922d152b67fc9110a95737a427291aaa9533f0437b8f82a94f155c9d854a599be234c9e594a3a46a4a72a4dcf7d24ce4594a2493c6a64b12ac2db8dc0a8933df46ef9449267550ee5328ae91b813d6674b9054a8933df46ef8eff19d23f24604926722ca302c69152f3a02a41529e4d3972712356c9e492f328923d647be90751f02513ca0b943b197607649cd8e1f2829525e3b29070a8cf4024356825522d6425c7d28d951b364e829ddd0090d5a09548b590971f4a36546cd949ca87750ec9cb93891ab64bcc60394491eb23df483a948d1f963e04a0b8b4f051a513c85a8c0518064f249dd8c591c3e394ca17905d1bae4a447fd8eaf1f0609f49cd8125046634b406d83f525ee4d5474d94669eb35124a1d92f3182a301c9e493bb272e4e2483993010ad23d64729949726494bf66ac88eb25fa371498c54979c3e5054a4b8dcf11d63f2a992cd59273650346e2504b8bb210b46e554699ca651a2a24cd5920223edc6e78d5b28123dec9798c152792387c9ff94151dee51249d7543ba7764bcc70f8c03180a50ec6ad9397271241d47c09417051a50bc825944f0eea11c460390b5279234d46008ddf1dfe34fc69c9415286a225c9cd8ed707ea07642b48cbb1f92394c7c1905d1d5e09f406d93550c824fcc7ff8e811d060dec7869121274e3f3c992543ba5e6412c9e48c15180e4eec9cb938920e6356c6ac8f7d260215a47ac943b25e6301c8258c151efa4c0467a907327923d647298e1f1a6a301460193bb1a0a34fc69c828d285e41747d58eaf04fa))))) (q (q (q (ReplayFast.packedGroup 6 0x373c5618d5b28123ef49e4943922363f3c09090ed1db214741908ff5201a4e0ca54502f9b86526c6f48ef315121c84869547b99b63b5c2b78f1128d33f3c16e8e6f223d52a67f68ef2a70727d49c188a5014e3e64849511b9cde2b64a54911aa9eb028ca2353e39f6a4a7aa54d11f0aa150e68b594e720223dec70b84711f263b54a1c94911f8153eea738d5b281235648088fb71f7a373c62593e129a653ec0978e391de637a43b59430a8b340446ac94e729f237147db8dcf28b2387ca0a5459a0225024a2c8f7d20121ab412a916b29ce3dec70b84711f2635647db8dcf106a42d46ad93c9276e2e746bf94a91afe4044a0490090d5a0954a738d591f6e373c9e48d5b19be4f8c9b08d3329ea34cc674916b29ce35648088fb71b9e20d47bd8e1708e24f2465c8e9920aa00343fb9235246e3e6478690b728d23f0c806864d28f62fc462694f2a8f73b54674916b29ce40447bd8e1708e23e4c9db93c722ca497ca1c947b1f8151a67a8916b29ce40447bd8e1708e23e4c6ac8fb71b9e20d488d8fcf28d22fc46268a812196245480683b7275a0b8c7e05469a9ce15bc6748d7f1ab240447db8dcf15863dec70b8471276e4f1c8b2925f28d24edc67493c722ca497c8088f7b1c2e11c47c9843128f63f02a34cdfb1d9a53c2a7acdc329363bdc24d94c5254a3a0c74694f520a952a693193c717e2313454090cb122a40341db94a9189a539c6ad94091ab240447db8fbd1b9e4f84a6993211bd251a2a54d3612952370c051902ea9f7539c6ac90111f6e373c5a78c4b27c24a42a7ccd5920223edc6e789b51ab650247de8d551a9e1b548258c4f18ee438486f846b1ffa3bcc7b78de918de53de3b591aaa95334cc74c9055001a3d446fd8431046a52a2a7acf17253d53ce48a90ca9f87337c6bf8d3b1a7a34e41db9145123e2294a76c49b1b8153c68b58f9302fa0edc7e0900d0c760c8487654d3a9ce35648088fb71b9e2d3c9f0928ea807497c8b2549b8ed631f45c7949aa23734fc69c8e6f1d4e446a9f1cce929ce3b6c6ac90111f6e373c5a78d5b28123ef484493b727c6312c9f0925f251e459409793c71de64c846f45459a9ce35648088fb71b9e20d49339165278e37cc5f88a81258d539e6ac90111f6e373c5a78d5b28123ef468293af29ce5324a6f8dc528b2538c6e194af26c23722a71d4e31f79526e73091aaa8b3356ca048d5920223edc9d794e7299241cca2c905704aa45aca6f8dc529363dec70b84711b9e34fc69c8bf717f652e4a0194d31f9e370c7c28335056636840a154e7a9364ebc8088f7b1c2e11c46ac8fb71b9e3414a738dc529e253b45fd8fc329e635648088fb71b9e50246ad881d1b86538477b8eab209153ce7e7916b04aa1ab48048dc89f87526ca7690b529d23eb493354e198ee1be4a66ce61299953b6a7890111ab2539c6e2949b275e356ca048fb71f7a373c9e48d3d1a722feca7694a129a634c4a5c8dc31d32415400692351e4e4ffc77b54b99ab650246ac90111f6e3ef4a5c94d4a9e33414a7893af29c240446ac94e71b8a526c6ad94091f6e3ef46e790731f8645ac12a94a120ae34c470c93ff1ded53c67e1916b04aa1ab48048dc8a9df3c4c2c454a197ee313c5a7935725224a3c71b812f231e528477954e1a0223564a738dc529363edc6e788351f8645ac12a86ad27aa4f369e38c5b036a4f327e1cd5920223edc6e7949b17f62fdc60a93af1ef6385c23893c91ab632fc69f8cbd1a723f0ca018fcf14ba3e142a881431e1a33ec41691150ac636847558fb4a9cf526c9d79011281235647db8dcf1ab6539c69a8e1927fe3bdaa73d4e7293642d4a748fad24cd539ea7393af293635648088fb71b9e356ca0494ed1a6a38649ff8ef6a74b337449f8f11274a451aa76cd5920223edc6e7949b17f620d47bd8e1708e253b476a949b180a300c9d790111ef6385c2388f931ab23edc6e7828d28124edc5ce8d5b197e32e440e84631b8653a49338f7d20121ab412a8fc11c3e396c82e82e329c153b67e7916b04aa1ab49ea8eb5044a50d2a75d3c705923ad2a74cc051806459469193c6a9cf4ebc49f949b202234147e1916b04aa1ab48048dc9281240449d7949b1ab23edc6e78d5b29ce34d470c93ff1ded539e80893af293624fc7e1916b04aa1ab46ac8fb71b9e20d49ea8eb5044a50d2a72ced728693f0e6ac8fb71b9e2fec5fb8f7b1c2e11c49e48d3f1a72500c7e18fcea9c70cd4159941ca9bf537c7de5469825e3bcaa69ced52936301460193af20223dec70b84711f2635647db8dcf051a50248398d5b20ae09548b58fcf103a118c6e18fc11cb6387c9c64fc3a2223f0c7c254e181b6457a5fdcbf717f53ad69e38c4d29bb4f349e3549ba75e502480890b51ab635647db8ddf293653749d78d5920223edc6e78b4f1ab650247de8eb51f0e50ec9928dc31b8a52bc9b090112812356c6ac8fb71f0e370ca1d8dc51dce53546e48d049d6b526c66d8ce9275e40446ac93c91a7a34e465c8eb520121ab412a94e129364ebc9e48bdca9c337141c688d329c2534c9b08d311e1653148a382dd1e4e37049ae8a1b250a0034837923724fa44eaa70d3af11a60e3463b901128124024356825522d6336c7bd8e1708e2356c6ac8fb71f7a373c69e8d391e3a44447468e6f0d2641247e792351dee247c73484e51a3e) (q (ReplayFast.packedGroup 6 0x9548b58c2d29ce499c8b293c71502516c12a916b281240446748ddf1dfe3f24a2c8ee71ab23edc6e78ac31ab63ef4a238cdf1ef6385c23893c92a124e0ca344c2d9b8a31dc6168c5b1b86534486f5469a1a63b5c2b79469280d4e0e84b8ed51ef6385c2388d5b1ab23edc7de8dcf1db20d4419087211fea403477993831bd2526c6e15459a8b242d47d694e72a1640446ac950f12ae3edc6e78ddf286a4ceaa87d0111ab2539ca8586d51b8a35fc7db8dcf28124f246ad8cdf2a1e34cca7f94ed20aa3a047418e991b86526c77b849b27c553fea2c94e72a162a0485a93c722ca3eb4933550fa8b242d47d694e728b2542c8088cdf1502543c8b293c729fe4f846748edb1ef6385c23894091bbe3bfc6828fc91b924024a2986ad04aa45ac0908fcf15b24ed2a1bd43721d153fe68293611b91543ea2c90b51f5a499aa85d459216a3eb4a87950aaa072344779550faa1e42d4a2c8facaa1f543ca2c947b1a6233a4a738d5920223edc6e78ac31ef6385c2388d5b28123ef49e48ddf1dfe34147e4950329ce35648088fb71b9e2b0c6ad94091f7a530c0519446aa07370c74c905529da371482594472a06095435690091b91511619090d2a9db003491a8d3119d2337477094eca8f742d47d68d5920223414a3d8dc529a64d846e4547b99d2377c77f8fc91a0a51ec12a86ad20123722a87d4591ab240447db8dcf106a42d4a878dc5288a3eb49f2cddf24ce4cec8b293cca88b51648088d592a1e371485a8fad19d240446ac8fb71b9e20d46ef8eff24ce3f248b293c718b64f3aa69cc7720225024a738d5b1ab23edc7de904b1b9e26d45a78c5929a64a448708e3919625112616ccdf19d24044a0494e71ab635647db8fbd2096373c56188351ef6385c23893c91bbe3bfc9338fc922ca511c9e38ed517e2316c88d90cb1f9e30b42b790d2aa1f5164a738d5920223edc6e790b51bbe3eb4a87901128123414a2c8dc920121ab412a916b216a3eb49339165278e35fca738f7b1c2e11c46ac8fb71b9e4f246ef8eff1ab633a466f8fc927ca404c69994ff20223414a2c8dc9201242d47d6926722ca4f1c6ef8eff19d23f249f290131a66337c356825522d635fca738f7b1c2e11c47c98d591f6e373c56193c919723a6482a800d0fee48d47a892371f3252a485b94391f8654048068fcf064253c48768dfb15ce3e3aa7fcdc3293653fc77b8ed70ade5314896550fa6762c94a1a512da54a3aac7e753e5a9ce35648088fb71b9e315c9f253a9a4c64f1aa85cd5920223edc6e794e71bbe4cec70f9414aa13539c76d90111ef6385c2388f93281235647db8d5b02fa1aec0cd950919d2516ca8582551b863f0439a93a9271e44b2a84d4e720223dec70b84711f2635647db8dcf1586356ca048fbd276e2e74a8482551f82543c7be936127c2543493193c727d6315c9908ed529a637a48778cb31de5543e6ef9267267645946018c0528aa4f1aa86cac3164a5264869550ba0223dec70b84711f26516c12a916b1f8233a4a738edb20223dec70b847127924ea47be9361271e3b5431d950aa8b733a4a738d5920223edc6e78ddf1dfe41cc356905720123df49338fc922ca516c9e3550ba2363f3a9d4cddf1dfe499c7e4916527524f1aa2bcf9328ae45aaa84d4e720e6377c356905720124f847be9509164a4ceaa84cd5920223edc6e790731bbe1ab482b900927aa3df49e3942d2675541e8379136aa0b163c82f5503a2d6336c76a911b02423f3aa80ccdf1a7e34e456c94c50aa23e12a61cb8f1512372aa7ecf7d1be55166a738d5920223edc6e794591c3e5052832c67f21f9535e6be902f9d464aeaa2cd4fb20223564a7394f91b8a51647bd8e1708e23e4c7db8dcf07fe502485a8d5b1f7a4f246ef8d551a9e40bc99d8f7d20124d84356825529ae12f47e094931f0641946e1949b1cb237a47fe8ef31ede2a241ad8e630146448aa6bd0112812377c817933b1efa4024356825522d653ec9b08d5929ce53e46e294591a6a3dec70b84711ab63edc7de8dcf2792535c80894fb1bbe40bc99d8f7d26c23564a7394f91b8a516469a93c91d324154006906f29f9535e6e1949b1bd23bdc7798d7d29ae3b5c2b78fcf1d563ed49528143202a530c9c850659a6a3a6482a800d20de53f2a6bd4e7202235647db8dcf1586028c7f654fd9d5e378a817d0111ab2539ca7c8dc528b234d46ad94091f6e373c9e48cdb205e53f476694d719b633a469a8e9920aa003491a9064a9af370ca4d8ef70936535c78854fda05e516466d90111ab2539ca7c8dc51a6a3edc6e794092792356ca7e902f28b2336c67490111ab2539ca7c8dc51a6a4f2474c9055001a48d4a7654fd9b86526c77b8d7d29fe3b5ca7e94c5254a1fdc7419054a9ff539c6ad94091ab240447db8fbd1b9e526c6f48ef31586028c7f654ed8f064196788906529d953f676b876b256a3bdc7468d7d257552a676b856f256a39bc7e7502f99d253eca2c90111ab2539ca7c8dc51ef6385c2388f931f6e373ca0493c91bbe3bfc8398d5b1aaa353c82b936104aa3df47e4947b097a2eac31a8fc1205e3b742188dc31ffa3dbc73192aea05f1e0c6bf8d351bf60db47898eaf1bc551ee9e490111ef6385c23894e722d651ec6ac8fb71b9e2b0c6ad94091f7a40bc3c1916b212e336ca7390111ef6385c2388d591f6e) (ReplayFast.packedGroup 6 0x4e5c9c48d5b1f0e50ec7e58dcf1b862d3ca84ce552521534ea6993191ab23edc6e78b4f20ea3df4674945919765424a8553e997e24fa2a69d459182a48246748cbb272e4e246ef8eff29a64af476d88eb0daa43049e3903f25ca4f747be8fc9252a502c68652bda8b232eca698c771ab64e5c9c48f8119de4f2495e942313e60894986940d27c24d142e98e8d1cde41249d38eef1cd208cc8eb8e530b0e514aa11cc5918ee356c9cb93891f0233a46ef8eff1a0a3564a1193e12819508e2e98dcf25ca4f747db8f7d27363f24729945302e60e14683925321be47b4506855720a63eac6969422a57b5164a698c1524124f1c0da93d0a52b51649cb938925ca33a46ef8eff27ba3df47e494132a1540fe36a88eb18b231dc6ad939727123e04a2c8b4f158626d4948928f21c238e46589371207e3df49fa9466a07f31dc62c88eb169e4a4471c93710daa26d4870928f196238d45618e5d1bbe3bfc9748fc92352302ca099411259a026c8cd50c18daa23ac63b8ce9272e4e246ef8eff17e230ac97293dd1efa3f2486092c7207e3bb2615cc591cba20d45a789b521964a4494790e117ce38d47248c2b19621b748cd9295257a29eaa29c5d318b24a447fd82331fa55036729940ca7c3356c9cb93891f025164a85838d169e337c62c90b519d251649e495091efa394c7098ffb04660494a3392f7181e3044a178f831a5a4f8428490a502c23ba29f0d38f0ae653fa9f1cab3217153fe3cb905ea68b0e344698cdf1a7a34e495a929d105a48d4a21d1471e4e510a9f8d4132a15341e119897b20454f46a2c8c1524124f1c6748cef27a232eaa87c93724960d5aa52d3971aaa353c14380f7261a4e3c41094c1262d534e6ad939727123e046748cef28b232ec9e48ddf1dfe3564a698fb71f9652949cd92f11a6a1e0c9e99383274e543c5d584bd271e542c68393f125ca4fbc7e4950902e6161c90b812123c247443a290b9268a49caa87d3972712534c7e594a51ab23edc9cd92f11ab63e0460a94591976509497293dd27de51faa85d0b519d2377c77f8d051b923eb4a68d4851f9151fe7be940b28fd5096a2c939b0f0642d465d8b4f158650947d694591efa394c6258e1327e23fec31e8ae72902519a9c1ce6f15b2528aa12cb4f19d2516465d8ddf1dfe34147e49509290a37229e9ccef28b24f2476b856f294639bc9d3540b99be305467794592816048456c93a6a947337ca518f10a5e3516460a920919d233bc9e38a8125e23e9484b916b04aa1ab49e994851efa5092a52d3972712534c7e58d7f19be516460a920919d233bc65d93c917ba5294469893f278e3a349e588871e423ed44168dc1228e286c986813727a34bc47d2946f27a1341e62590b519d233bca2c8b4f2a123df4a4293d30d5a0954729916b25b2425c7068fa5181e3044a178f830c821e5c74993f2a71f1dd42388f9320e63f049819354a8d331f498555099bbe3bfc7768fc8a9a7516465d94591ab63bd4a4694d31a0953d66ad8ef528b252347be8c15284952666e78cef1ab6126c56c8ef7274e31f47349370a5eb3ef41e1863d25e9534ea698dc8a847234c1c68cdb2792508c888869320de3abc6fc5423a8b215cca119354a9a733a46ef8eff1ab63bd4a2c948d1efa3f246e78b4f1dd953ee6288e511ff5539e7de81a3014a5072a3dce81256951666ac90111f6e356ca04945928f654346e18ee729ce373c4da8ac31f7a4e5c9c48f811aaa353ca7d8dcf03464c84a4a54fb9b8a31dc36a949b1bd23bcc7fe8f6f141a398c9918f4911b632bc869550d9f7a1cdc360941ca79b377c8b293cd1e754c86a4d8ef6a73b1cdc9ce545b834602946e0547ba8f6516ca739011216a377c6ac93211d9a1b544ab84bd1b8a5434a7d863529a63374a2c8ee729ce35648088fb71b9e0ffc5618b4f1ef6385c2388d5b28123ef469d8d39282a2feca4c8e411c5638dc87491ab25263b546f48ef71de6369c42a8cad1e22370c87d80d31dba3f5c7f890fd27224d0aa69cfad26755436a73932112ae516c8088d591f6e373c6ef93611efa50d499d5321a02250246ef945b1ab23edc6e78d5b1f7a539ca2c8ee72642543499d90b529f63eb2990d45b29ce35648088fb71b9e377c9b08f7d2676387ca0a547ba8b6539c6ac90111f6e373c9db8b9d28f62a044ab93c7286a498aa3dd45b28b23b9ca738d5920223edc6e78b4f1ab650247de93b7173a51ec7be93612a1a498c9e38c5722d24c846e18ef710aa534aa3dd45b29ce35648088fb71b9e377c99d8b252869534ea698dc4a8b7516c66d8e9d28b2539c8088d5b281235647db8dcf279251ec36a8dc5185a34d46e1949b1dee369c6d28f1105ba4e54744911ea8f7516c67494591dce539c8088d591f6e373c5618d5b28123ef46ef8eff28f653e4a7d8dc526c230b47be8dc329ea3f22a2dcce928b23b9ca738d5920223edc6e78b4f1ab650247de93b728b63df49b0950915021b549e38dc522ca497c6168dc3293639546f4944725255426a2d8f7d20224d8466f90090d5a09548b594591dce539c6ac8fb71b9e2b0c7bd8e1708e24f24a698dc52a1251a48088d5929a6371467494e71db64e3ca0493b71a0e4e0ca0193c6a88f14ec7794c2d90aa23946e0545ba8b23b9ca738d5920223edc6e789b52812356c6aa8d4f24ce45949e38a8128b6))) (q (q (ReplayFast.packedGroup 6 0x4f246ef8f7d25d24cec9f28c03180a2fdc5fd93a728fa51fc76a8463271e387c9c6ce53271951fe1c68cf51ab6356469f8d3d1a723e1482d8a051fe2158c91a8f27230950de4da8b4f28b232ec62c8c7729a639743ba84711f264edc6ef92fb26023df4a1d9413251e4a44870925f1c6a280c79d8bf7233550ee119897b28cd51ae6ad939727123e04a6994591976377c6828d5928d650eca1b9400a8d7373ca0b8fb71f963df49cd933b260237246ad939727123e049e98cf517ee505c7be926722ca4b942e99459279251ac88d8d35115e35fc70c902b1dde158c37c8c7d274a18b49d38e271cd2464c8548f4b0102182c014931120a62acc9c785730862444c78f8dfaa81f225c71391d4a7a72ba4532902aa8d7312c5fb882928d62de2a00d0b519ea5164a008fad295f4ba49f354019b923412a1bd43b19ea356c9cb93891f025164a1b8c2d289e4e6ca4c8fcb280234d4a2c8cbb189642d467a8307169e534c6ef94db267550dea2c8cbb1896534ca1d8cf527b620d49ee93c71efa2fc494a942aa803301c9f354db9ca64b6470690090d5a09548b590971f4a303c60894db285e4e3c7c187971d264eaaa6dcc8b191e54146478c8b18be318c4578d3519ea51649e48e191dde3bcc2b193a50c5a4e9c55990b91daa444ca6d8692aa0b2ba453293a0a9333bd4a464c2da8b232ec62594d31bbe3df499d8c2d19ea51645fd93a718964f249cb938919ba18b4a4c8b4f27fe5412a4ccfcb27960b747898eaf1bc530b69cd93ff1ab23edc6ad8b4f1f7a37a47798e531ff54fa6783927aaa0b356c7de8ef71b1e3bcc7298ffaa52b303c9f353dba76e2e7493193d5180e4f6a9eecddf24ce4cec8b28eb4a877356c9cb93891f02534ca2c877508e23e4c97d9301216a3df4a27948d27363f2ca1d8faca2374f1c62b94dca18351647d2909722d609543569008a5e3534c85a8fad260150eea6994590eea11c47c992fb169e20d465d93c9276e377c625943b28b232ec5a78eeca877497c8b28f3b17ee3ad4a3e94d91dce256c574928f252204bc72a8ef320a551f66a08fa528f9536666e8d351afe24fc65c93cb274a0b744438f13240e3e2c89d94d922a53f4e2e9823312f63f4aa69cce919de516465d93c91bbe3bfc6ac94d31dce50ec9788c590daa43046448c8d263241d47db8f7d0fc2373c7e48b4f15864a44947941119be3954617856f25ee43bc9d38ed52235430636a8c5918ee516460a920919d24f249cb93891bbe3bfc68290c1278e336c81f92e527ba4a547be8173070a3f249298d0d21be3b548f6855702923eac9c78d2d0f2e5412978d43b29a63b9ca2c8ce91976377c77f8d5925e24fa498c90751f6e3df46e78fc9169e504ca8553e9a8b230549048a81278e33bc4ab8ee719d24f249cb93891bbe3bfc6ad8f810c6a4fa4a2c86351ab64e5c9c48f8112ae3b9c6168ac3169e356c9cb93891f02516460a920915024f1c66d84bd271e255c6778ef529323e94a4690971efa5004a1b4c2d9f9630b4a858c4b295d4fa62e98dcf25ca4f747e58f7d185a4e0c7e490532a164e9ca0989e31cca161c90b922323ae1d149a091a8a5e350eca698ee728b230549048ce91976377c77f8d5925e23224646931920ea3edc6e28f7d0fc2373c6168fc9169e2b0c97b93e91caa4f1c94993d3281d4bc6a1d94d31dce33a4677945919764f249cb93891bbe3bfc6ad8f8125e251fc649947f28b232eca69943b25e2356c9cb93891f023b6c7738ce91ab2511c7db94251f95324e2e98dcf25ca4f748298fcb1efa39549e993831f924e9c4f18e6521aa34343a29291252630f429d8f4b1925511e5a794591bbe3bfc6ad8ef51f7a370ca46949b1caa3df477b92931f92363ca23537198fa4dc2a3fd4591976534ca1d92f11db63b9c60a93972712356c6168fcb1dea5234a3f52f1a5e250eea699459197650eca0694591976534ca1d93d118b254249f88d5b272e4e247c08c771dc23b9c6748ddf1dfe3e1ca858225295e174c97293dd252a414c7be8173261639547e48d8f13de371c8f68a0d216152be5a79291251e38e472a812f23564bdaa84cee7272e35546ac8d4f18ce322464693191ffa3edc6ec87e11b9e3e1c5a7950925ed4fc6a1d8ee719d251646ef8eff1ab24fc46ad939727123e0462c8c771dce33bc7c3838d11a652bc6d785d3252a414c0b9838524a645a486f53f1a7363edca278dcf1efa2d3c9f88fc89b5f316463b8ee728b24f249cb8d551a9e2d3c4da9291251e438486f8e391caa32c497b90531de649648d58daf1eea13940a493a7271e53d6231905aa95f356c6ac8fb71b9e3ef46e18b4f295d45a650691eca7a3516465d94d32876305490493c7036a4f42a1dcee719d233bca2c93c91bbe3bfc6ad8d59287645a4a7a9449044a18d49cd8fb7289e37146e78fbd1efa30b49c18b4f1f92370c9d38e551cca4a4c8d5853b1b9553d6a1d9459182a48246ac93c729ea315c7db92bd273545a6a1d8ee728b230549048ce919de4f246ef8eff1ab635648b48c5727d945a69e3944927363edca278dc51b9e3ef47be8c2d27062d3c7e48dc3274e45a472a8e65187a4a4c29d94ab1de55126a2c92bd1896542aa1dd3971aaa35646a78c6726323ff46e2943b1bb14fb660a8bf127da41d4a2453eda8b2305495e939b289e4fb4a7e52bd9dce) (ReplayFast.packedGroup 6 0x36143e58eeea7af302c60494549be7302c6049459147a51549c754019ab64e5c9c48f8129425164a0d93c7276e377c41a9401106a356c9cb93891f025284a2c941b278e33bc60a94711be63df4a4c8fcb18b62fc49eb93e6a8034c0485a8f7d29323f2c62d94dd1e76314c92f5471a8b2506c9e3947117e24b1aa38d4592a154f66a2a938ea9434fd49808f7d282e4fd485a9301106a3eb4a2c941b278e4edc6ef94031e76497c5f892c6a7eb534c69993c92797337c46994c505ba4f2aa0dd3b722ca506c904503f9f7e0032839d4f51f9d50b671a8e332335500e9db8c0128063ad29c6ce6923ad50f66e7943d1ded446e1b68dfa985b35046a19146a8d73ccc6fd54d3a9a64e5c6ef8d551ab2353ca358c67263241d47fe8fb71efa373c99d8c2d1ab251ac98c8fb71b9e20d4a6990751efa4c046ef933b28b23dec9ed8cbb22365164a3593191ef635647db8dcf1bbe534c83a8f7d26762fec9d3828d260232ec9e494351dae307ca3f8c051806516476a8463271a4e3a88dd11b278e3b341648137271e50b49864c2d9bb2387ca0a546ba9a6516465d93972712377c6ad8f8128d630b4a3594d328b232ec6ef8b4f158641cc62c88eb0daa4a4481f8e37282a4cec7be93f51f7541cea3590731c3e5052616d4171efa4cec5928d5b272e4e247c0941727de4b946828c2d164a2fdc2c38e1f23a930b6a638dc8a62342a405954c797ee312c948928f1c7238dc09790a92322408ca45cc7d236541ce83994d31bbe4cec85a8faca0e751ac8398e1f282941cea2c8307169e51ac6ad939727123e04a69877527924edc5ce90731bbe34ec6ac8d3d2676498c7be94991f96522c67a94c71d9a2a044ab864d278e4c3469a8b011756337489d8fbb0ffe2eec8378c6326063c64790916b228a450c78890971b720d9c8c08ff50e4e4e9c54290b8a98f51646ef94d326763df46ad939727123e04a358b4f291643049db8b9d24c632ec6258ac3106a34ec69c93e5278e34d4a6393b7173a534c931883528b232ec6258d5b272e4e247c0946b169e522c6ef933b1efa43049f28783278d531e6bf8fbb18c2317c98490d31daa256477392f915ce531c9c74d239bc642ac6fd53e5a76e2e749318bf1285543066078fbaa917377ca69933b1efa3ceca2c8cbb0eea11c47c993b725f6497ca459412a8d7356c9cb93891f02534ca2c8cbb1bbe34ec6ac8d3d28d63b348608dcf282e3edc7be939b24ce4cec980916519ea4f946ad939727123e048608d591b9e3edc9cd93d329a6505c7be930119ea377c99d8bf725ca174ca3594592792348c69a8225175638648158eef0ac64e9431693a71c4e39a485480810c164c42691d0c11bbe534c6ad939727123e04a0b8f7d2676499c8b293c7180a300c69153e59f9627cc0da930d278e2c040ab914310d23c84a0b8f7d24ce45940da93c71fa631dc5fb85d31a7a34e41128f271dde4c7ca298e1f25e3485c8c950c1a1825164a3592f1036a27cc65d8c5918ee2d3c7668d5b272e4e247c093e51efa513c9cd8c2d180e50ec948928f263e04bca334c2d9efa2d3ca69945927924edc5ce8ddf1a7634f479d9263278e30b467a930d216a2c040ab914303663c4c7dd8c0f1822337489d8d2d19254f96a2c946b25e221ac9c789f3197620d476694d31bbe356c6ac933b26024f9467a930d160252845fd945919ea4e9c69d8d3d02ae118c8a182c51fae4f62a50d39b1f6e52847de50c1a18242d47d64c93a85e3e0a616d4d328b232ec3ba84711f264edc97d925f2876504a978d2f128d6356c9cb938928b230b47be944f29324e6c7e58d5b272e4e247c08c93044a50d2616d459197620d4a358ecd29a6377c933933b2602459467a94af185a4f1ca758137271e4c34a16947127354bc6a0092f0a9b71e5c9c750c1a9a651646829301295e3722649cf7d28b232ec6258307169e534c9db8b9d1bbe3cec9318c93278e34d48608cf5216a536a860cf7d28b232ec5a794d30eea11c47c993c9276e4bec92f94131dce53646a090c099274edc5ce94d324c63df4a2c8c9319ea4024356825522d6425c7d28c0f1822348a649d3b729a6377c79d945919762d3c776925ea85b33d4a2c8bfb274e4f24231815720b63b5ca168ee722263fe49ec546b9ab64e5c9c48f8129a6516465d8ddf1a0a51ac6499459284a30aca5294af216a3eb2a52d4d3260242d47d64c2ba84a37246824c93a82e3df499d8dc917ee356c9cb93891f023f4c9728c5918ee486c6498173070a161c92990e121be11ac8f6902318de1be48eb4c9397ee3f4c2e98c5928a64a3c71b812f2326371c37c8d8f1ddd4c7e37c8bf71c7238dc98f9192a4373f4c62c8e5d242e4864a29928f21c238d4501921aa86f394c9455425a8d6534ca2c8cbb1bbe356c6ac942528b2356c9cb93891f0250dc64994af289e42d4a698cf527b626d41838b4f1976316463b8ee1279230ac9e394a51ca6384c94592d91ff63b9c11981251d7e3834a3392f718c6303c6088c5f285e3e0c7398d2d1e6250cc2b181391ed23b5440e8573274e4f8c9c74f69a2263da41408edf1f2e3d9c76e906aa84b4e6c7db944f1f7a3df4a50933aa88f155c98b4c2ba8b2534ca1b8cf527b620d465d8c5918ee2fc4615942b181e50eaa57ccf5295d324e6ad939727123e04a1b8cf5051a20d4a2c8cbb29a6)) (q (ReplayFast.packedGroup 6 0xe34a6c8fcb18ee3c2c75a800d20de3abc6fc4eb5989e3df4a6993c9272e35546a790551c8a3a5c7488e0d1f062a5ca239094a9b351643ba84711f264bec9808f7d29a64f245b594d91a823e9484b916b04aa1ab48044fff8f2e3ffa81fd3971aaa353c0a493169e17313c9cb8d551a9e3b9c3d284ab0b6e437ca0f8a0d262d4f6e9ec945927b63df4a27939b29a64c9466d8c151a624f2469e8d39071a234ca628f0b05ba3c9c6e0935d250a00348378eaf1bf1517e95a8bbaa8e34f245ee53dba8b2377c77f8fc91812302ca4293db2a1651c4a2f800ca8e34f6466d8c1529a634c49e48d5928e226d4a6993d91a624f246828eb5207d51c67db939b071a4c94469928520aa3c2c9ae9470a79f286c93e545fa0de5164a4293d919b6534c69893c91a0a52449c7858f1bf21e5c83b8faaa8e33a0c8248dc0a7cb234c8194eb5a72e356c6aa8d591a9e3b9ca64939d2736370c6e28c77189e437c506939ea9d33a646e153dba8b252146058c0929a64f6469893c91a0a516ca76903fa0aa3a5ca178faaa7b35164a0d93d9207e2a049e3541ba2ca4824a0d9267180e3eec7be503fa8b240fc67a8ce927b64f1c9ec8d5b272e4e247c08ddf17e253a441a8b79282e3df499d8b251c3e4752a74d459207e53a4a5790c119ea33a485a8fad28b24f6c9e38c4d1d6a4f92a74d03f19d234147be93dd1b91500e6999055209a068c815503fa8b2506c9e393d91ab64e5c9c48f8129a64f246ef8eff1a0a34ec69c903f28b2506c9e38bf11ab64e5c9c48f8128065164a0d94e9278d500e9809403216a3eb281fc5d31b9e4b94a0b8f7d26023f24677903f278e534ca2c8d3b1a7234cc6bf945b28e24e3c0be945f1bf628747eb8eaf20cd40fe7e58c5b18ee314c3d88829243e48640599471271e37cc86f8edd23da28342ab90531f563a64695903f28b23b5433f90d50ade4e9a81fd39d20aa40fc63b8cdf19de534ca2c93c90d762974a6293cf1d1a39bc95293a71dde15bc21693d6a07f40fc87e4df38bb237ca9ebce691e9537ce216902298a72fc4a2c92c72a1550066998e970c8240e482a547198163024a2a53cfa9a64f2468292b50fee415474b9425a0ee3eaaa06d459258e542aa32c77508e25192a15c17d0c8237eaa74d459283653a45f8883528b250aca8554e9906a2fc4a2c8ddf1dfe3f24963950aa85751647be9295189a50aaa01d45928364f1c9db8ddf26023df4a0b883528064b1c9984f698bb251de23590e0a8bf3414320945f1f554a566779294a7b351649ec947719ea33a49ed93c71ed25164a3b8cf519d24f6c9e393d929a64e5c9c48d5b036a53a4a064f69a73635647db94d31ab606d4a0694e71b8951de9ec94591ab2506c9e3947727363da46ac947727363edc6e793d929a6356ca7394249ed306d46e25477a8b2506c9e393d91ab64e5c9c48f8129a651dc7b4945928364f1c9ec93972712356c0da93cf1f9652647be53cf9bbe3bfc9e78fc8a8ef373ca0b8f7d26024c94a3b4f69a7b2534c5b59424a9d353245b58fcaa7b34f646ad939727123e04a748f6927b14f4625585b720554f66a2c941b278e4f646ef8eff1ab22fc49e8945928364f1c6ad939727123e04a6993c91bbe3bfc682947128b2506c9e394d3276e4e5c9c48d5b106a5004a64932516d64c047e590b5279a314c92f54718ba6373ca0b8f7d26023f2460a932519be4fd446994711f961ec44148c5b18ee486486f8df327ae4e3c8f68a0d0aae414c7d585731a5640ca9e8d39b1f6e513c6e78f7d106a4c047e492c72a1550ce76e9276a7b3516477393d919ea33a49ed93c7281a4f646ad939727123e04a1994e8a81b3b346748cf528b2377c6ac8bf1044a06d41648137271e4c34a068cf51ab64e5c9c48f8129a64f2469d8d3d02ae4f440ab8ce919ea534ca2c93c9272e4e246ad947d1efa52647e58d3329ba53d29e8cdcf1f9634cc6bf94dd20aa4a147418d1112c6450c8158f19255150369cd8fb7289e373c7be943526754aa628f92a8a9bb35fc6ad8d59001a1fdc80a8f510b12454c8a388a50a3e4722a7ad4591efa529486090b529a64f2482a8e97285e3e0aa3ed4592792377c974933b28fa2feca7a93a6a9d333a46ef94171efa4cec93394e8a8674f647b4d45919ea33a49ed93c7106a3da4a5790c1286653749f24f6999d220d46828f7d27ba3722a19d0b5189a3eb281cd0391bf552966088fba98574f1c6018c0528a94f667738d5b272e4e247c094591ab2506c9e393d918563b9c9ec942528b2506c9e393972712377c77f8d5b279e3f247be9499036a3f2a615cdcf282e3edc7be939b260251de9fa9476a79f5164a0d9463278d5096a2c93b71bbe3bfca1294592836518c9e35425a4be3f247be944f27364fd479d822528695286a698d3328b23414a4282c9271e3abca2f8fab1d2e4eaa9ecd45928364f1c7738ddf1dfe34146ac93d928b2506c9e38ee71ab64e5c9c48f8129a6377c77f8d05294250042e98dcf282e3f2c7be93011f9237cc9eb938f284a34aca2f8faaa7b34e6c7db944f1b9e3df441a8fc928be3eac9ec8dc518b64f3a9ecd4d31d2e51649e48d331afe4f6482a800d1ea237ec6158c0b18125152615c641271d4bce74b92f2a7b3302c604945902fa4f62a12c8d319be305477394d3279234f469c94c520660b742b9891f20a6) (ReplayFast.packedGroup 6 0x314a9fad3db20ea3df46ac93191f6e373c6428c7f1bbe34149fa8ce926763174a068fab18625282a06cddf27b641d47be93f519d24ceca068cdd1afe534c6998d5926323edc6e78d371ce64e5416e94e51e214fd6a06945927b64c646ac8fb71b9e0c1c83a8f7d1ef635547fe8c671906534c9e493971bbe3bfc6a793011f92516c9fa9383295637649d3856f0c764f8aa06cd0527b641d46e48d5926323edc6e788351efa3dec6aa8ffd18ce5164a0d93971bbe353c9e3940d17e2518c674933b27ba53ac5408137271e3764a32815728f9528670f8e57234130ae76b92baa81b377c9ed90751efa5164a0d93c717e25034674933b02fa30ac9c7540d9ab24f6c98c8fb71b9e20d483a8f7d28b2506c6ef8eff26023f24a50940ca8c74f6c83a8f7d1bbe3bfca318fc8a7b751649ed90b527b241f4a5790c1294a324a83ed3d927b633a46ef8d051efa4cec6018c05285e3eaa9ecd3d919ba516483e938f29b24f6c67a94d31a6234dc9e48d5b1ab239cc74b87971c8237e283ed3db28b241f486094a5271539065dd8217211e3c5c6c2904d239141f66ef8f7d27b633a499d8c03180a4e2a81fd23f290b30cc96854d9a7b25164a6c858f271d5366a2c94d927b252146ad939727123e04a0b89b527b652bc7708ecd216a1eeca32903f1f5953666828dc91bbe4f6c6748f7d267653645928bf725d2521463b8ecd27b251643dd9465104241f43968adf2432494c6f991d50e8a434c72088d1235e408a83ecc4f25d231dc7b4907d2982405aa6ccd051b92521476693d928b24e5c6aa8d591a9e313c1c687bb273651947db88211b9e26d4a60939ea90b4f64a2c948527b2356c9cb938928b25364a4c87831f9553669ed8ce91bbe3df499d8c03180a4e2aa42c58f271d528e63d931ca62f4e5c6aa8d4f0ea64c5aa12c00d20de37e43cb9424a7b74f646ad939727123e04a699459276e377c9ed94a3260242d47be944f282e5264a42939b0daa255c25e8fcb271e524c7c194351e76497c6048c0b285d5216a519301216a4edc6ef948528b24f6c6ad94a326023df4a4c9397271253647e589f328ca21ac9c794d327b234c49e487972126003483792e0a1274f6466e93c927b2534c69893db1d9a51646ad94a326023df4a4c9397271253647e5886b271e27cca328d551d2e1e5c82a904d1bf2417c3ff81311e3247ec9449092a90b3e0ca42925f1e76300c602942ea90b302c604942ea9b3528ca6c93d8a94751649ed94a30daa4f6466d8ecd29a634c49e493972712377c77f8d051ab652147e58ef5291a3df47e49169001a41bc6fc93d7284945a69ed8ecd28b2528ca428d5b0daa4e5c9c48fcb1dea52348b45485a8b24f6ca5184bd271e42d49ec8ecd29a64f246ef8eff292653b48b49485252a4f9c6498fc8a9474f649ed8ecd29a634c46ad939727123e04a2c93c91bbe3bfc6ac8d3d1a72528c85a93d919b64f6c76694d31a6251649e493972712356c0bf94491efa513ca4c929527364c94a3893e72a1651647be93e729a64a5485a9493285e3e0aa85cfcb2a1600348378df90f2e50bc7c1550ba16a516475a950aa8934f6466d93db1d9a534c69894592792377c77f8d051f925214a48938f289200348378df90f2e41dc7d55449a8b24e3ca4293d919b6534c6988d37279234146ac90771f5639cc74b879720aa41346fc8dc11b4a423aa51cdcf282e3edc7be939b1f924c94a518fcb13e65124a329055001a405446992350b12510a9f3ccef18224f9aa38d459272e4e249c7886b28e23f2aa55d459271e52146058c0929a63414a49942f1f554f6ea6993d91a62356c9cb93891f024f246ef8eff1a0a4f6ca0b8f7d26023f2466d94ab27b2356c9cb93891f024f6ca0b8f7d1bbe3bfc7e4945927e2302c604938aa7e3163c9c754aba9564fc4006906f1bf21e5c83b8faaa957302c604945927164e3a9f8d3d919b6534c6988d37279234146ac90771f5639cc74b8797209a4fc46fc53ed8ed639845c791d6a57b4e5c6aa8d4f02924c5a6e5d07119523d22a84cafd21915126a698d051d2e41dc7d554a39ab64e5c9c48f81282e3df49808d591b9e3edc9cd947127b14f6ea2c8d5b272e4e247c093db29461dd42388f9325f64c047be944f293251247e59467216a3eb2a33cc77136a4e5c6aa8d4f189e3da4a33876b263649647338f74a893528c9ed93b71bbe51249ec945929464c0485a94d31812302ca48942f2a11512692f8f3b164a50d2a84d38f29263e0aa51d4a3001a4f249ec8cdb2a12534c698906f1d5e37e2a51d50928b2542ca5190b527b626d40bf94d327b234c46ad939727123e046ef8eff1aaa353c8b4944f293252147e58fc918ee313c75a8f691dce4e7486f92591eea283463794f725ed45a69ec8ddf1dfe34147be8fc91b5e41dc7d54daf99b6534c6988d37279235647398e9727ae41346fc93f19b8236148475509a8b2542ca5193d9136a1eec2c79465271e40fc7be94dd9bbe3bfca488fc8a07f4e5c9c48d5b289e52647e58c77189e208481f8f66a9eb34f469c849b1b0a247a9ebd4590f2e52449c754a3a7b2336ca698d311a6e4f24a2d94ed1afe1e0c94290551cfe3a049ca94a306da126c8a98dbb1b814e2e0b0938aa7b726d40bf94d327b234c46ad939727123e04a2c93c927b64c0485a8f7d289e52649cd8fad19ba)))) (q (q (q (ReplayFast.packedGroup 6 0x54c68448f7b1f4a425c8b58bd51e8a3fdc79b8f7124ca3bfc9948df7205236647db8dcf01b64d548488925211a1ad466e8b4f1b2e324c81b95311be23bb461990852a5a34c406b8d8300ae53643ff8bbb002a2c8c82292b51e464f747409050aa5742247bd8fa5212e45ac7a28bd52a5645c48158b4f1fee424479b8f7124ca3bfc99490291bee036c4929355211a337435a858f24ba33a460b853d27522c8c9348d2d1e6a42fca0f8bbb002a396c7919537205626d45a78c77189e53847778ef308d61b7c8678fb31dba54bc8425537aa6e39cc69b8e9728c63d1c3208dc4aa6f42149ac93ff1dde312c7fd8ef2a4bb425c8b58bd51e8a499477f93291bee3fdc8489029124a423435a8cdd169e324c81b8df11dda421469880d729b21ffc10b91f31e2e2c8c9ee8e9722d241ec0dc9282a2e354ac8448f7b1f4a425c8b58f4517aa117c8b887e11f6e35e46b98d571f0231fc6428c89191a3fdc7788ef321223cdc7b892651dfe4ca48148df71c5a388406d9355124a4234a968ce90a7a4ea462e91a11cae396c9348f3524b954d68428e5326b24ffc6298de8aa6734b40ae8e97209954c684b916b17aa3d149328eff265237dc7fb90912052249484686b519ba2d3c64990371be23bb48428d3101ae53643ff821720de4b1478b952d209a015c740929caa5f3a5c7a3552da12e45ac5ea8f4524ca3bfc9948df71fee42448148925211a1ad466e8b4f192640dc6f88eed1d3a421469880d729b22eec8e18e7316464f72a95d0891ef63e9484b916b17aa3d147fb8f371ee2499477f93291bee40a48488d85192a3a7c6c98925211a33747788b4f01b64d5435a858f2a5614f459192691ce634b484790beaa572f547a292651dfe4ca46fb86b519ba361474f8d93192640dc6f88eed0936421469880d729b254a65dd908f1d124ad2a92cc4f205626d4a4e85cd21be3d2463a8c7308d6405a725ce4b2a4954166478c8b2a09549e28f902eaa4b2a5c84a5523a44602caa90c2ad06524d42a8fc523093e4d429dacd9f1b3636547eacc89191a3f548b68c67204e3ee49da53318232025c998551d903a3a82a8dd25f15ba3cea81cd039250d54666c291c2a0f3035c83c55179b363654815945da13238546cf8d9d28ba3ee47c0940d98ce50329e4c43727924b62a8ad1591c8e39ac7ba8d830e3600bc7d455139eee445aa88c77508e23e4c9f58fa519ee33e481493291f1e3e6c3565329a6522f3c7a153eba5c63df48048f9b0d593e3e77f8fc3180e30048048fa51efa33d47e454f1a51a488c9594fd19fbe3f427e1cfc31f4a303480495019efa4b9a7e1ccef1efe4ceaa54d43926ca33cc67894a8a87333b467594a9a65237da9dacd491ee949160438f84a21b284c26484bf221a449492284aea68b16a47f5900325fd4b9e9738efea7c34b948b794239aae4b82a05d3a31f4a3d0477e54fd9afe48fa9f8c1c5238d510e63f8c8523b53ad666e858f0f2e4fa69f490bea8933a5ca24548d82ba5232778cdcf0ba6117c7db8ef122e2364c6cc8c8d1fbd542e5ca8f471eae3ea27aec5d31eb951c646984dd28f55126a2492eaa64b49eca24c36924e951ee6fc906128f62eea9ebced511c651b470051698b1e3a5c3cb9060a697118c9a5548d9d2e41b2885d10b137e44a2944ccdf1cde2b6495a52e19aa6409c8b65093801a41eaa60ceef0052414a720c56b09c24582a6cc58f1bf1541ea83800ca14f360c38d90a6992730047fb94eaa0fb337c24d8d851a524a7a95cd04d230138c671892b8a7b3361c6c6917aa85735fca15530fa61e4ea2a3eceff261e4992a75cf41206d4f7679b9268a8c735e46b991c2a7c72df48b054ab9afe0edc6fd53838382371aa72ce4925b13f469308fd0a943444c1b59114a81b385435f92591a9237629e6cdcf060e1f847ee901b1da239948038d911b85314e63f8c85234141de0e08ef2a79735fc6fd53a9a4ca37c29dbd28b279320349465329a6523d0a904cff72122423477f8f371ee24992846d32921194e8e7a09304a72f4e5c6aa8d4f27454e7e9cb8d551a9e05249cf5425a7b6509460a920927924f6c9db93a919be30547be907520224024356825522d63dec70b84711f2642d46ac8fb71ab64e5c9c48f81282e4f6c75b8c091816276408c9361275e532446993cb1b8a50bc9c58f831f8234ac51e94c520660b74231857329ea3f3c6e194cf1ded4ea692f91650fc64f1a904d2090fc64f1aa12d3db276e377ca1293db276e2e7460086312751509692f91651e76534e39593c6a80350047d553cb9a664f6c75b93caa8ff1f8c9ed53c9a7b6377c77f92671f92459431893c6a8b32d1c7e053f5921e537663d92aea7b7377c9ed90751efa5374674933b180a300c9fa93191ab23edc6e78f7b1aaa3ff4633945927924e5c6a78bfb274e387ca1a94151dae3764a3f846327164e3aa48c589228d36be1f9901ea9bb4f6c83a8f7d1bbe3bfc7e4930127ea3414a6e8daf27b65164a48938f1bbe41d47be930129ba4fd466d8eff1f92534c69893c9284a34126d7cdaf20ee3eaaa48cddf27b641d47be8eff29223f22a6ed3f527b641d47be94590b1e53749c753f5a7b64c646ac93f51b8a3edc6e7883520ea3df4933945928364f1c6298ce92799314e9ed90751efa377c77f8fc926024c646ac93f51b8a3edc6e78835036a) (ReplayFast.packedGroup 6 0x3e4ca9d916b212e42649f08e152afe388497d8e9d25ca508c7cd86ad20124c146488c8f1916317c6318cdd196a45b492d92611fbe36145918fab1ce60aa48479395217e1fb416e8ccb068a4034764864d123e3b0c06d8fc12a9a0c5c76a8fcf29025544a8a5581aa7655948b590970eea11c47c98f9b0d5a3e946778df120123df47e4916b212e1dd42388f931f361ab47d290091dfa2c8c7d582a91a5a367484c93b51b3e45b492d92611b2a40ac66e8eb7281656041548d2d1ce645ac84b8fa51b3e42648b693b524b6367466e8eb71a6e076474b951725c24d1461a8c4f203235fc79692a1199249ea9a2d16b212e33747d28d9d1b3e34b415492e11a6e39cc84c916d24b63e047dc8efd1ee21dd42388f931f361ab49a28e391c9a3d340dc92eb100e3d5c79184f122e2470c6238a5d1b061e746bf90bf1eea40646658345081e1b5480688212ae23b740a49574aae355c47b35345a2d6425c66e8fa51b3a367c69682a925c238847c08fb90eea11c47c98f9b0d5a3e3c84c9567217e332c664834525d6403440383fd1eae19341908f2109e22f6c06d8fc1268a411c76a8fcf0ade43b4095853711ee47848e8924b2a2a0d5c4d19272ab03415c7768173242e47943a295811dda24dc925838524a605cc7298e21055234b4739916b212e3e946cf909922da496c6ce8cdd1d6e1dd42388f9307ea550485f8ccb19920d1480680db1f8255f46258c471afe4064683882113e64382abecd5f2af65534abe927aab03545c7ad9567288a550485f4fd1a5ca508c6488c8f191645b46a88d931fa155fe2c780db1f8155f673e93949abf3b542dc835713463fd2aa0ce731f4a367c6ce8d471a822eec00a8f211e4655049768d831cfa247c6af8f46aa83005479187ff208a25c47a781c501b64d52abad0671f81411e6cf8d9d062e3cf48338d83208d4b8674b8d371ce61ffc00a92ed1e4641144b8927aaacf163c06d9354a88b3ac41a2900d0c9a0c84a228aab0ed643140b58fdeaacb55947fb9544aa873a3495a4ff3aa8e4a42ab6ce152ada4d22ab8d2d5013155ce79180152ac13d6e1e1863d1fbd55be63b86d521c151163269444aad3015cabbd577177555967fb93a301b64d545918bd51e8a54f49948df72a764c3c9ee9563210a55944ec93591e6e3dc2ab2d53b17aa3d14a9e93291bee3fdc9d180db26aa4c3c59193dd2ac642147298e5d1c4237ac7168bc9178e3d040b9858728865594a9d8bd51e8a54f49948df71fee4e8c06d9355261e2c8c9ee9563210a39747168f410b0e394c710944302e6336c74e8deb17922f1c6808cfd09ba47ac7a0893724960e1492981731ca654ec6968eaf1f4a54ac4f795691d263a6c7b185ff06ae3b54ab7954f171604847ad8e01121a55ccab88e7317763c4c78694631fe65532ab8d0bf1d620d14ab890c8aad334b47398eaf2ad227bc2c381731a5a39cc7578f232a72005464a91dd2a86553c3909567217e3ac41a290c91c360e743268d0caa8734b4aa18dd0aad3414493b927b005e33242c790bf177641bca319568aacb47ac7a089372496394ca9d8d2d19b63a747578dcf2aca27bc7a0893724960e1492981731896394c6968e731d5e3e946e8954f2ae655845dd80151e26518c7918fd72abe3d8c2ff83571daa2e2c7ad890d2a9a43fc9708edd0c823f2c63b9574aacb559407b956117760054791955f1ec617fc1ab8ed52a823a0446992b4aa8334b4ab080151fae39cc5dd946320c2423c668879d220155967a0893724960e1492981731ca654ec6968fa51ba2373ca958e152ad63ee4ab29561002a3c8caaf95411ec63a6c2ff956f06ad55ee6968f571e46553400a8ccb217d55e60648321219155dea31908eaaeb1b5486f52a1900e3c8c95091c2aae711fcab395718642386aab7ced51a5a39cc7d28dd11b9e174ca958e152ad63ee4ab2956d1f0240ac8298d85045a4e547ad890d2a9955b66a98e0eaad735447075569a7b2471aab3c1731d9a11fc6868e1b073a0324864556598963b34280847f1f96386c63b8d072899558e66d80d72aad558666e8df8aabf06e47499324aaab06e46649555226d55767df90feaab73a5c7398d3125d641847918a5d2ab345c48bc4f419dda3d0481b55579a621ad474b916929b206e4aaac7ff042e47cc78b928320f554eea9d916b212e5444a9d877508e23e4c7cd916b212e1ab47c78bc7124a4232aa9d0b92aa340d447b554f878618f4811553b97aa3d14a9e93292a7640a2aa6c4f121fe400caa5c02f22f955267f790511e8e00bc920554782e60e149608c42aa8b3cdc7b055439ce64974aa0d0511c1d546640395192a7154fe62689ef0a464a2aa9ecff728f954ee5e39537124a4232a9cc8071e463fbca3193d92309446688c91210d8a3ddaa9bcff728f949764038f231fde518c9ec91c91b0a470c8b8cc33254154b63ff92ed208954d666f800d0fee41bc95a86bb1bf154c67788b4f1de64d5c7d9531599124c5294ec029274141f666f8e9d093641f4a42929c9ebb148c9634ef19de232247ae552baa5642247bd8fa5212e45ac7fb8f371ec154ae8448f7b1f4a425c8b58f4517aa54ac6cc8ff721223cdc7b892651dfe4ca48148df71c5a38847db8dcf01b624949aa908d19ba1ad42c7953119d2305c29e93a9164631749348d2d217e085c78b95332a69)) (q (ReplayFast.packedGroup 6 0x54dc9948df72ab6312c624908524d24b84a46555ba81a4d147fb955b1e6e502c84b952b164649a46c58cf319e254dc9948df7055234b47398cdd1fee3cdc7b88e250a7a4e8c6e88bf5182e163c85f87ff1776005479e91f71e1a3c8c7eb955f1ec64b848428e49086e43649a58e01112e4d649784d8b81b63f8aa46c2a91a5a39cc66e853d19d234dc0ae8e97291a406489b89711ae6015c6c1879d1afe2eec00a821720de48c47868f23245a3c5c6c593d91e8e415486187851f0a39c2978d2f1251543669ac928b169e161c81591d5164a55b2970c53d1a5a0aa466e858f217e085c9248f17002a3f5c5dd8f0d0ffe47dc7398f3d20de3cd46748d3702ba3a5c80c946320aa35fc97090d927b24d2c937556daad655b279ece9f1b0a55da83dc15d0d9e41ea6afc097164a465a70ad56b1f723852aadd3451fee33a49d48f371ee1406666e8d3702ba55dc89b525d9cfa3d1a959ce63256550364929208aadb5034ab65345a68a54f6a88909722d62f547a290292a7a4ca2a2ecc7b2335555e52e953b8336470a7a0cc4b29c941ee6988e9120f637e29a2d3451e821dd42388f931f361ab4a9d8efd20123722a9dcfa5260a40246e4557f8b1e55fa94ed41f1caa4a447fd929ca5b32e5454691c6aac7312472889ef2515341e6f88f7f1f91545e6b38f6ca68b3d04a058ff722d62f1c3ba84711f263e6c3568f8f268a545c1838b4f1a0e558ca8b8f411a0e502c7fb8bc70eea11c47c98f9b0d5a3e3c9a28b4f19de3bf48048f7d01b63f0496c8eb72a763374804955716463eaa96cc77508e23e4c7a0940b1fee545c06d8fc10b1e33745e38f9b0d5a3e3c9a286b51c4240247be8efd1ee2367c6ce8d9519de45ac5a78b231f5637cc69690571ca6312c77692d91ff63f247a68ef31be2557ca0a93ff17f655ec7778fcf08c65172ab1cfa518c6317c98292fb201255c47b88cdb01b63f04ab18cdb1d3a3dc43569009169e3adc67e80d720ae394c62592d91e9a2c8c7d58e731a5a557c749925caac72c8c7d58d2d2ac6536482b8bbb002a394c62592891e463f3caaf80111e9a42e412692d89be739cc2c78cdd0d6a34dc69892e1217e332c66492eb27c30ff47ab8f2309e245c48bc8d830f3a4114aa0c1c520cd513663b8c4f2899553627886b50a021904aa6818b20cd4ed623f9142aa77415c56e8eed26a1341e3ba84711f263e6c3568f8f178e249484654eb93de53aaa79cc4d026e53ca7a0d09722d63fdcaa2909722d654dc7fb9517178e24948468b4f1e82324c7fb93a301b64d545ea8f452a6e4ca46fb930f2ac62c8c9ee4f419e824212ac0cc931fee4c3c06b8f412109545ea8b877508e23e4c5e38f9b0d5a5604683953b276a425c8b58c929a0f324c8b590971f1e4d12a8bd511212e45ac5ea8f452a7a55969949028aa7756043ba84711f263e6c3568c01206e54ecab28c93201237246038fa51b3a367c6e8916d24b649846ca902b0eea11c47c98f9b0d5a4024a058e2517ea55c466e951719ba1dd42388f93180e37447d28f9b0d5a4024ab88d9d1b3e45b492d92611b2a40ac8b5940b1c4a2fd47168bc9012e2c948ea91911646036c2c385371f563f046838e731a5a163c82b95411a6e42fc664834525d640347ab8f230c9a4f848b8917921aa35fc6f99018aa2f545c1c6955b071a33746ce8d9f180e37448b6925b24c23654815916b1a8a35047128bf51c5a2f247c98eb703b2415c6af8d072032161c6bf80db281e3f047e7831708c651e479e555baab60e3466e8d9f1b3a34c4ab092e116463eaaaadd05715ba357c80c8b231a6a378caa08faaaacb560484b916b19253c1e7838f4ea0f73c1483d4d079896394c62e8ffb1c2653947ef86f91932465c9698e429abf312c6038c771abe05cc1c285871a0e494c8ea86f9044a51dc7ef4d5f9896394c7fd8d5f1c2556063ba84711f263e6c35695812aca4c148048dc8aacb55948b590972b021dd42388f931f361ab47d28efd201237229cccc7710d64e629dad09919224ed47d2507d9ce634b483e4d5f84663f7aac0d581178e55948b590970eea11c47c98f9b0d5a3e3c9a2940b2a76357cac08bc72aca45ac84b877508e23e4c7cd86ad1f1e4d1484c916d2a76322c6478c9125ca4bec7e8925b284649847ef877508e23e4caad877508e23e4c7cd86ad19b63a7480493050d6a36145918fab1ce634b484794d8aab7036c7e04d5f9f4a33bc6a08d431dfa37c48048f7d1f923884ab88d5f1a6234dc3ba84711f2645ac84b8fa51dfa3e6c35690092ae2367c6ce8cdd1646556c7d54d5fa0ae394c4ec8eed126e2c8c06d924b1f563f046968d5f212e42648b68fa51b3a367c9da8d950eea11c47c98f9b0d5a402477e8eed16463eac0b98d2d242e1d148f289d924b649847ad8cdd2ace5114aa091369abf545c6af80f7221e53bcab0555baab64b846649136aa53336c74e95292ac155c61548b231f5556065e3956522d6425c3ba84711f263e6c3568f8f268a5604ab886ad260a40246e455719f4a3bf435690091b914d163ba84711f2650e497d8fa519ee33e4aa8d3291bed54563b5948aaaff42fcaa5c0151e263c8c7a781c52a954f8676a8b8b2a9a24347fa55819d6e55948b5909721321dd42388f931f361ab4a9d9581260a4bec8048d0109ba3f449f08d2d16463eaa9f0c77508e2) (ReplayFast.packedGroup 6 0x50827ead0991f72367c6ce8d9b1b2a40ac7ea8f80a64731cc7319322a9df3ee46ce8c672852366c6ca8edd0dce21eca0f8fcb1cc631cc9574f0fa81a40847bd8f0f06b24962a26c9f328993c3e6a28d411e1e3e12a22cc4906b6392aab3ce990f4a41527adcd7d22a54796752881d270a201487a508fa4523fc47bb8f84a11b42f484654799dfe56047b89264a7ab4f549e3556b9a923dec92c526fa04a3edc35f4fdfa4ae354c7fe526199263fdc987530d97aa3d146fb93291fee51f2a11d389275e4e6ca2790891efa508c9aa930d284a4c049ed8eb71ab23edc6ad8d2b1d2e21ac6e294e729da4152986d08928464d547bd941b27b63adc6ac8d2b1ce634dc7668241059221ac98693c71b8a2c0466e8d7f2aee44eaa11d44f1efa506c6ef8ecd2ada4cec98093db1d9a41ec39593c6a0f74f6c75b8d55197234ac3cb8cdd22d237e483d87ff23e24162ab6d3db1d6e34ac74b8e7319d250943cb8cdb1bf2085c78b904d1e7a3702938cd2b1d2e4ad43fb904ca713319c9cb8e1b28193dd684c9021281a353c7ba4fb988be3ee46a890992712503492c90209f7342649c4940d1f7240829d1ccf5208233bc9954dd1973a410685a9040a133426484b916b1ba24c0e98193a2979f2f345e48b7d179e49c2970cbd51e8a559292dcded0c1955a693580d2aaf3491c0744e0186b216a4a2481c51fb54d2663393489fa339d46c1923ea887301460592efa5de4b9aac0cf371f36415aa75d105149643fa70dcf6524ae51ee6a48ffca9233c4ca484de58ac65282a1fcc7d287d4cf663e8c99257d4e0e2e994c120a6363c9c15091a0a6399477794c109ca522aaa9ce692915540e3268ac31dce540ca4a54e5989653947b14f039e0649d2988ce1f17ee12f45738b2526223fb2853ccdd0ad20e3489d4e1598ee316443594531fa60e1492990dea6c7163c66e94d91a1242fa8b4ccdd02ba45a2a81d49b21de540c777547398b23feca399290a427394c5a78c4b1dda497c79d8add27fe3fec9d0551b93b2546aa38ccdb1a5a51c27e1ccdd02ba34c469b8cf51f8648fc6949213001a085c89d8d111c0a12ac2db91829f8705746c280572056258c25585631f863812724ce4926c554ae5f88a81109a432aabfcb6123854f86472902aa81739547fd92910052408a83ccf712751542639095089a0f096c7bb4fc39bde451a5e9cf371ec15036a068d9b17a63e94608877508e23e4c9f58c071f361ab47e190091efa52a46839079211a14f4a058ff7260a365c6cc93e11f56036cabf8fc0a7c32f4ca06877508e23e4c6cd8fa516464faa8b6ccdd0b1e44f283cd40d1b362f4c7d2877508e23e4c49293eaa79339249e44d079d5e2f4c3ba84711f2650346cd8fa527d63e6c3568c0d180e341c74e8c111f8640247be94a928163fdc9828d971b32249459180db211a3eac7e08cdb204e37245e9940d0eea11c47c98d9b1f4a4fac6038f9b0d5a3f0c6088925211a4c148048b231f5634b47398c0d1a0e336ca058ff701b63f047578e9d1efa52a47b88d971b323adc83c84dd20ae312c2c7952d199645b45a794e51e9a4f84aaf516da81a2f4ca05877508e23e4c6cd8fa527d63fdc8b58c11180e3e6c3568fc320123df4a548925211a36646cb8c0d1a0e3a7406d8fc11d5e336c9828b231f5654b41a2900d1992332c2c78d2d17b642648b6952b25ca385432690a718be318c09095532901409e696952d29b23324aa550a79f9e0c5c8538f4f038a409a853cf2322e24fc2a9ed03f00192f4ea068bd3212e45ac5ea8f452a7a305c853902926523fdc5be9091267a300c6f29160a14f425c8b5953d281a54dc7fb8bd51e8a4ca46fb8bc7124a423429e93a31b2e366459180db2a2255fc9aa52ff9e663db2abfcd2d0d6a33742c7957f2a5a42fc4b88e871776085c97f802f214d4f7674b95119e6e49a2a9ed09722d63fdcaa2953d17b22f6c757940d212e45ac6498ff7261e54dc5e39511211a336c74e8bd51e8a4ca46fb93a3192e365c6cc952b1646036c9ee93551ce634b42c7952d199251ec84b916b17aa3d14a9b93291bee324c7fb930f1d3a336ca9683451c3633246658df3210a394ca758c4b1cba163c69693a317ea38b45e48bc71d6e1374ac08173070a161c91191e128863f44700831723d64e8c6e8902318fa310c61993f12abe3d3c7b181c50bfe55e4707547ba9b255a4a3d53f19ce6201c7ab91c309e2360c9f890669fa3510c8e891a91f1f13949a3552d8b1e34b4739957f217e25c4a965511924a54f29a2d39506d95036a06934522d6544484b5345a68a33c4679940d20524ca47fb947ca81b4d146788cf319ea54ac3ba84711f262f1c7cd86ad281a45ac84b940b1f1e3e949948df7124a42347e88b4f060e496c6478ef3260a322c62f8c630b1e2f6c7578cdd0a7a3e4c7cd86ad201237247b8909721322c8c7d58d2d25c2430c85f90571dde1ffc5dd80151896394c8fb8f0d1e463f5caaf8f4d29ca4f24126956d2172508a92dc0db1f81508e9a58fce9fa332446478c8b22d6425c84c916d1f264b947e8942324b649847ef926f1d5e14f43569009260a163c8618b231f5549be06d8fc0a187361474f8cdd1ce634b4abb90bea5e318b4231815722023fe488750d983463f2a6c5cea91bd9556e49f8dfaa81b3fdcaa293451fee3cdca068cf319e2))) (q (q (ReplayFast.packedGroup 6 0x3a1667c8cf71d09560e7bd940d20424964aca8d3519f233dcac1887b2b3a35fcaca559dab3a3ee46a18d411ef6503481092592b06565443d959f0d26452477380a71a6a40040ec8eb71bb6366c6ca8d9d208e3e04ad0941f1cc631ecac68fd507fe37ac8b58d451ad235ac6b391092b460d6c72c92af21f6448c5db874d1f463f3aad1cfb9216a3374aca8d351b3a3deca0690471f023bf46cf8cf919ee568c9b095891f5a55ec8b155a3ab2a34d477e8d9f1b3a33e467b8f7d2af63eaaacecf6d1d0b0db450e92111fae3a12abdd5750f2e3d3c5e78f432af637daac1cf7b281a376caca8d3520424964ad0958d1bd633e467b95831f7231ec6ce8f7b281a411c7c08fd51b3636546a18d411f363ce47e28ab3263a3b74487959d283d560e35690091efa55d45e78f431bee40a46ee9116ab43350c6a084cf2b3b256c8a4869305023d447cb914f1ace41aaabeccf92aea2f3c67b8f43164640a2787cfc51f81435e71480112911565e06d8fc0a91339944f19488ab2b3deca068ddb1f7236747bd940d208e50a47e5958d1f021afc6f595952b2e3b341c687bb24ae435c7dc8d951b3636747c0949d1faa26d46f5916b02923d24ac78e6b1cce3f8477780671de5435e7e08f391b9a1ab480490d6ab2f56546f58cf919ee565c7dc8d9d1ef6503482394291f9631ccac68fd51f8a3c3c7dc959519ba55f46ce8f7b281a411ca148fcb1faa26d477e8cf919ee155c0a48f390d5a40247be8fab2aea34b474d8bcf1e8637dcace82a91fde3c8c34980152b4242fc1a28dc9289a3732787cbb72639565e7cd8fc10d5a40247be9575179e3d0c06d9028a1af36546cd949d1faa26d477e944d1b9156567dc90b51ef6503481092591b3a411ca148fcb18e655f4ac68fd519f233dc37395951f723deca06902124b2163cabe86e72b3e1a4c6ce904728523f2c639958d1f023f5477e8f711a8635045be86b506b243fc2788f572b26435cacb90051d6e3c3cac185572b023f14109931ca1af3ee4abe8f7b281a408492c86e70d6a163c1ac90ff09e23d5cac9892d01d2435c0ba8528a1af3c4c5be8d9d208e50a47e5959f0d2656841ba880519ba563435f8d9b1b2a495c86b8f7b281a408492c8c731faa26d477e85452b460c1c7c98fc51f4639ac1098e29150a15bc80d55a39f361ab48048fab18aa155c36a90dea1af41ac86b8d31217e0d1466492011dbe35d43f75595a37e37dc40393292aea3df480486ad1f363f147358bb7255e155cac2cf831a5a3a6caacc79724ed564e74d9050ab433ee46ce8f7b208e3e0435f8d9b1b2a350c6a08ee7293a5682acfccf919ee3efc7368e858d6a0d6487f500181ee350c6a08cf919ee443c349906f1cda1ad4ab054759b363654a3a557d9f72366c6ca8d9d1ef650348238f81283e50a47e5958d1faa33e467b957d1f72366c6ca8d9d1ef650348238f81283e50a47e58ddb16fa3f542079322aafb37dc99495751efa40243568f9b1f8a376c5db9322aa2f1b7c23590ceab43452492b4d6f9dde1b7c779558d9f7236747bd940d208e3e04a148fd51b363654ac68d6f16fa5684a0f95172b4235bc66e958d2afa351c6a28d410f0635fc88b8ec31f0a400448f55179f96103c99151179f72366c6ca8d9d1ef650348238f81283e398c7ea91171dba537288bcfb91afe1e0c69a8d9b1b2a36747bd940d208e3e04a0f8e6319ba408492c8fd51ee63bf488b8d351cc63deca06902124b23f5477e836d1eae5644a6e8f3906b61ab48048fab12e20aa47a751179eda35aca6e890f06b63ce435690091f56372473982a91e9e201c791801522e233048e18eb71a6e562482b55a19f7235bc66e8f7b281a408492c8d9d208e3e046a28d4119ea33bc7728ea72b42133c69a87831afe445c6bf87831a6a133c66e8cf519de28142a8814320de3d449059247198237eca8b82f312b644fa88bd1171d023a24742935b292a256c81f813b100a44fcacf9516ab4335bc5be957d2b423a6cac955a1ab423c346a28ea71a82445c7428e891f0a35bc5be8f7b281a408492c957d2b2633746968971151a49d4791879d2ab156867dc8d9d1ef6503482394291f963a9c81092592afa366c6ca882d0c1a15c4ad08d311a5a358c86b95971d6e5612ad0cf7b281a35bc5be902124b255f4ad08a8d2b2a402435680db1e7156864038d6f16fa55f47a39592ab3f42ac660559d9dfa3b742ab81491e721ab48048fab2b3734b47a3559996fa33d46778097023237c47e48f7d20121ab406d8f38998344ec6608df89ac7379c6b190f4ab2f350c6a0838d221d565677e8b231f55564eac986ad01b63ce2ac9cefd20122c8c7d54d6f9f7242d47bd940d2042563492c957d1b3a411c7c08d9b1b2a35146a08cf919ee46fc6fb8e6d100e18349948a052aea3e147be8ec320121ab479c9591283e3a9c88b8e8115363e0c6968a8d24ea35bc88e5517899e34d43c18d7f2a2e4472ac8cfd51cc6243ca6e558f83da5372ac6cf7b1bb65032ac5c1991c2556267ea8b4f1b363654625929cab0f351c6a08cdd123d56167dc8d9d1ef650348238f811ee63c3cac1905715363ce2ac1cfd5169e366c6ca8e5128e53c3e7ea8b4f1dfa366c6ca8fab26c2394ca39557d8b1e35146a08cf919ee55f435a83171e1d55f67368a05062e3e12823cc671bb555d677f8cf519de) (ReplayFast.packedGroup 6 0x3d5c1b68fef0276133c77285732ad734d467a8cef0f0635fc6f18dfb292a44faacccfb9281a3dec35f959924ae55ac67c95911efa55d45e78cf71e8640a4aca8d9d208e3e047ea89b518ee55f46278f731ece21ac6ed8c771faa37ac6cd8d95081e4c8c98e941f0ae62074787557dab22372477e4f739f7231dc6ce8f7b208e3e047ea8d9b1b2a11ac6ed8ef3081e3bbc73392aeab333ee4ac8956b1b3a3deca0690471f023bf46cd8d95293a1b546e48c4f1faa26d47bd90df18e6376aab5d5911ef6503435f956b1f72366c6ca8d9d1ef650348238f8129de507cacc8cf92b223df4aba8bcf19ee3d0c6fb95951faa2d3c7b98efd0ae63ce46e4957d1f563a6c7928eb703b2415ca3a8e12aad7495c7dc8d9d1ef6411c7c090211faa26d435f8efd1b3636546e48c770daa313cab58f691ede3bcc6378eef0ed64c6aa77ca0d1bb552460ec9054ab3305246ed55919ef650346ed8fb91ef640243568f9b2b2256647e28d9d281a411ca1494911f96565476a8f8120423f5418386bf1b3636546398e6b24b23d5479c8bb726464abca77941f0aae15cc92b95852b462df2ac2d0b519f233dc8df8df7100e4ca4ac295749eab39ac63989a902924abaac8cfb91b3a3deca069047285252447e590090d5a3e6c7c08fd5136a1afc6cd8d951d9a1eec1c6858f1b9a495c79c949d1bb605247a480672b1e3bcc7338eeeab333ee46ce8f7b281a411ca1494911f96402435695951f023f5435f8d9b1b2a33e467b95992b223ee4acc8d9d1ef65034823942929223f2caca8ed51f023f541ff89b50d7e366c6ca8cf919ee52747aa8fb91b3a3deca069047285252447e58d951b363e04a4e959920121ab47cd8f932b2a3b5433f8a691e723e8c2e68ec519ee33e491780db16f93b167ea89b501fa3dec35f8d471a86034c16295871b063dbc0f681491e92434476f8ec505323b2c6e64f55a83e3d5491780d32b0e360c36a949b1ede3bbc5068dcb1de5564692b881d08c6507c79c959105ba48445be8e0b1bb556467ea8f7b0d7e561c6c18f6f03da4c8a6b7c7cb1add382e3fd93229eab3ee46ce8f7b281a411ca1494911f963f545be8f55081e4c8a7aacf7b1bb65032acccfb91b3a3deca069047285252447e590090d5a3e6c7c995951daa3e047ea89b5158603f435f8d9b1b2a351c6a18cf919ee3b0c043818b1ede3ce463993230292507c957881d14d2399c92b8fa31dde52742e68ef31e9243440878edf00ce3b148778dcd2b323b2c91782c4a9233ee480486ad2b2a36747bd940d208e3e0435f8d9b1b2a33e467b9491245e034c3c18d7f2b0e3d5492b8e0b103a5644a0f4e0ba81a3dec35f8f5524ae33743c18cf719f2524491780d31afe561c705839f237e19c45dd90090d5a3e6caca8fd51f8a376c7618d3518d631ec98e8ea11dba06a46fd81af1bf13d567dc8cf71ef633e4a48922f01a61e0c6bf95871d8637dc99491bf0ce234d480486ad1f363674a0690471f023f541838d9b1b2a3d547dc9041216a35fcaba8f7b1b3a50348238f8120423f546cd8d9519ea33bc772958d1bf652549b092131f593d56a0f95911f8a388ca4455919d8656547bd940d0d7e021c0c58f6f2b223ce2a48c783281a3dec35f949124ae2df480486ad1f36565476a8fd5060e3d54ab48f6f2b463f1433f80db1e71568e2078e290ade39ac80d55699f7242d4a0690211ef640243568f9b0d7e524492b8f552b1a35fc66e8b7d1a6a565476a8d9d208e3e047ea8ac3060e366c6ca8cf519de39d475295690e36021c79c8fc5097a38a42b784e11d5e52fc7778ef31fda3adc6f1934f25da3e0c69b952126c155a6ab495869eab3ee45be8d9d1ef650348238f8120423f541838d9b1b2a507c86b8fc51eaa352492c4f559f72366c6ca8d9d1ef650348238f81283e35fc5be90211faa1afc7b78e63081e537492c91171dba0c5c35a83592b0e3d54833558d9ef65632a48cfb91a6a3dec80486ad1f3656546ce940d208e3e046cd8d9519ba35fca488b7d2b2a15cc06d8f38a923507ca488fb91b3636546ce8f7b281a411c7c0941f16fa40243568f9b1f26565476a8fd507fe0c1c0ec93611caa568c2dc84631f463f147148e650022406c2728eef1de60704ac155a396fa036c79c5491998252445dd8ee716d63c849b095871caa3b0cad18f931daa3f541ff8d9b1b2a16e42318fa31f8a3994a1f90e31dde1d9477955a3a22e376aac1c76521c556362679258a923350c6a0949119815656aca87831f725654ac68d9d1ef650348238f8120423f546f58d9b1b2a376c92c8c7b2b063b7443d84cf2b46507aac1cfb9281a3dec35f958324ae408492c8ddb2b2a34d4ac68d9d208e3e046a28d4319ea33bcac48d691ace03ac66e8d7f2b3a567c742813b014e37ec884900116fa1ad487f84f11e26330475b913f1faa0c1c6f5916b1b363654a4a90d71f9e3f847d187c72a05400667c8cf7237e0dec75790feab3b56546bf8c6b2b1a33e467b959d2b1a31acaca8d7f200219c46f58b7d1bba337469a8bbb198219446bf8cf519de37ec1d6913eab3b48bc70580d3073e5672ac4cf7b281a376caca9589281a3dec81092592b2a34d47428d7f1ed956266bf8c6b2b2a34d4ac68f6d0ce246e47908ea12b0d568e73192af2b1e56865db8f0e9bbb377488b5001a3723c84acecea12b0d)) (q (ReplayFast.packedGroup 6 0x3c8c92c8d25208e4d846958d3712e239cc8b8917916c2066c7005047a08242d47dc8f7b1dfa3dcca068cf519de4234aba8d9d208e3e047ea8d9b1b2a484c7d64d259a4e349468f8d191ef64c7479c8cf9274633dc77e8f732b222f248518df7281a408492c8359266a3abca968d9f1b3a1e7452e93f0ab331c6c6f653359f72410485a8cf519de3bf47b9908d2aea3df4a968d9d1ef650348238f811faa366c6ca93351d2e4d849098faca66b3ee485a904119ea33bc77e8f73211a4cd467c93a319ee56445e490a31bee55d47be952d1b3a3deca0690471f023f546cd8d951e8e34ac7d6921326c14cd67bd931d1e7254b4a069021038a496298ecefd1ee6036cac853859d5a4e12a85ce9b1d4a542a7b9cf73263a4cd4acc8fb9216a50347bd86bf24ae1efc6ca8d9b1b3a411c7c0949d1efa54b47ea89b5169e20d45f8956f27be34ac7d693610b5a4a3c36e90caa7bf3ee47bd940d208e1afc92b8d951b3636747c0949d27be3b74a968feb19f233dc7579277100e46fc4928b7cab3350347bd86bf263a495c52d8fb91b3a3deca06904728523f2ca968f731efa1afc98e9257266a56647738feb285a0b14a7795871a5e3e6c7ea88351a8e350c67c8cf717e22a04a79956b2196373479c8eb11d5e01dc8a19277028e46fc4034feb9faa2d3c7228e9726c216b494854efa16a3eb47b955999f7254b46979335281a3dec35f931d24ae3dcc7be8d9d208e3e047ea8b4f1b363654acc9361277216b49488e45285a2874a775599aa5a34bc74b942d143a55aca158f389e4b35fc8a654efaad650ac79c5335a16a3dcc6268faca63b3ee47b98f7d2a5a36747bd940d208e50a498e9335188a316c62b8fcb26c2561c6bf893f1d2e37eca168a1ca66b33e467b9335245e24945be53359f723dec1718f3905023674a06904728524cd47e5931d1f02366c6ca8d431a8206d451e91490ae6507ca778fb91b3a3deca0690471f02366c6ca8d431a823c946b7941f0ae656648a44d6f9b3636546b753359f724c7499a8f731efa54b46ce8f7b281a411c7c08fd5169e366c6ca8feb2a5a34bc98e8e97285a2874ab5942b1e713fae9b0929d1d3650b41408feb1a8635045a3857322913faeab58f38aab735fcaad556b9ef65034a9695871a5e33e467b876916fa3abc8df956aa85b3deca06952d2b0e34bc67c8cf71e463d1c917556b900e49da98ecfb9266a3dcc7be8d9d1ef650348238f811faa2d3c6cd8d95263a2dac4ad956b26c14c7685a8f731f5a3ee46ce8f7b281a411ca148fcb18b63b9c99a8f731efa3e047ea89b5169e366c6ca931d29de507c3d2936128e64a3c0978ef31dde31d45f881b5285a280c870531d9f7236747bd940d208e50a47e58c5b1dce06d47925335a0823ee47b98f7d2a5a36747bd940d208e3e04a148d9b1b2a33e467b8cf519de3adc99a8eb71ee63df46a18d41263a3fac6bf910f1ef65034a9695871a5e3d446fd8b6b1e1d443e349914716d63c3a7f5cfb9263a3dec6ce940d208e3e04a148fd51b3636546a18d411f963abc3b48bdb1e723fac88785731bb6507a99acb7d205246fc99487f7266a4d8469595671eb2507c7738b6b1f96316ca7781b51e4b3f544da8c7721bd3c3e35c93609fd73ee46ce8f7b281a411c7c08fd51b3636547f58573283e376e9918dda9fd733dc67c86931cda3efc416952d1b3e36747f59003238d4bce9798588a63b28f43b48f389ee733e4aba8bcf19ee3d0c49290289bdf37bcab3552da16a54b47c195751dfa423467c9575179e33dc7a189252051533663a94ccaad7315c94e552d96463bf44499590a22f398c1ad840f255d392e6248e4aa4b7496c87a555daaba2012acccfb91ef63674a0690471f023f544da86bf1b3636547669599281a40847bd8d4924b156667b78c7321be527451e9256a80b3a946bd935aa7bf3f544da87bf27bd55f648086e720d556469d18cf919ee2df4acad2db20513bf67dc8d9d1ef650348238f811dfa366c6ca8cf919ee565476a95911efa55d45e78f43205255f4a0f94051f7236747bd940d208e50a4acc8fcb1a6a33e4ac88f7d2aea2f3c67b8f431bee56546cf8cf519de0aa488b85012a5a3fbc7ab8f2302760db400a9561285637cc0d7913eaa5b3ee488b8f7b281a367482394292b323f2cac38cf92b223df4aba8bcf19ee3d0c6fb82a91a6a367c7a38f4f1cfa332466e952ca80b3eac6ed8e591faa0ffc6cd8d951cc60d6c89190e519423bcc7778c9b17b64aba88bcfb91b3a3deca069047285256647e591172b0f40841699258a22f3ee47bd8d9d281a411ca1495991f9635fc7dc8d9d1ef6503482395911efa33e4aba8bcf19ee3d0c6fb82a9285256647e58d3520421afc88b8f7b281a40846a49258a22f3dbc92c89711e9e201c7908fb92afa36747bd940d208e50a4acc8fcb19f256447be9575179e33dc7a18df70f06445c7619586aafb3deca068ddb1f7236747bd940d208e50a4acc8fcb2b2256547dc8f7b2042496469a8cf91efa55d45e78cf71e8637dc6ce90471f023bf4abe8cf92aea2f3c67b8f43164640a2abecfab05523a6c4b8927b100e3fbc7ab8f2323723c8409d836d002a55f4a028fb91ef6408492c84cf1dca36748238f81103a55aaa02cc6b1d421e0c69a8d471a8255847968177280955f61548d3512e23a6c93d8f23002a) (ReplayFast.packedGroup 6 0x40446ad8d591f6e3ef47798de91de23adc6aa8d4f19ba378c5dd8f211e223b5c63e91ab1cce3ff47b754d1a9a230b65f48be5233553468088ef1186253440bf8dff1aaa353c13e8bdb255e3ff47b74fe7a7b63adc691cd351afe348a89ad0b51f063dea85aceaf1a0a42d489a90b51d5e377c6ad8d591fce3abc6164fe79976404ca0490111f6e4024a3e8f7d20ae499c999907f04aa3f9c7208f7d1a0a4c5c6e44e419b86459469a8e1708e23e4c9ed8eb7197e32e46bf8de3042e3e2c6fd84311c823f0289acfab185a4d827f3cd5920223edc778940927b63adc6ad94df275e50746e1949b1dee33746f18da717763c84a03541d9f7a239442a941ca62f31248088ef102fe35546a78e5924de37fc7fe94271ede445e63d9116985b34dc69a93db1d6e356c6ac8cdd1afe378cabb82171cfe3c5c82a904d0346368285acd5b1ab242d46828c2d1d5e385c2388f9327b63adc68293171fce337489a8df9042e3c5c9b694191ab240447db940918aa4f6c75b8d5b09c215aca5a94271dce3eb482a94b929d150667e082550d5a40247be8dc9266641fca0c4fe7a62e385c2388f931bbe32fc65c901320123df4a3e9267266641fc82b91651c82095489a8fc0985b3eac9b08d311ab252bc8088fb71a0a3eac83a8eaf27b63adc6ad916319ba52e4a7c8df91b864ebc10b8f172acd42d67e58dc526324044a5794991efa4ccc83f942ea6db506c9c784e10ad6380ca138fa51efa425c8b582550d5a402298bcd051a6232ec80990091efa3724999907f283144d675793db1d6e34ec6aa8d391a9e3374a6c905f002a3f5c91690670af244d26fece1708e23e4c6828d551a9e37f46aa8d4f262e05249d894ae9bfb4e3c7e082550d5a4024a538faaa6d34f6ca148ddea133398463e80292355532e6aa8d4f299552de50e8f511f2e1a4ca5b906aa6b73a8c6be935aa4df35546a7835b2761509e999907f04f9409677e8c67204a4d9c7fe8d51284e49ba820cefd24dd4cc68209330aa333bf4a8c55399dfa54e2995d0412655511ea2390989c1f383c84c501d9dfa409480e86bf26ce311c6b98fb71b9e4da46fe81ed26da399c95781491afe37127d0cefd181a0ca47d053a79dfa4e9a8afcefd0eea3e849bc92569f733bf46fe4dd99bb242627e5cfcb1f714b969728fb89ba337448af4cfb9dfa33ea8bacefd22e947fe77e91fea4bf410492f4f83a16a3e0a6d0cefd1b41460677e9180a30b3bf48c251839dfa460a901cefd2405472677e91c8a2ef3bf48bb52639ba2498a8e0cefd2381492677e9024a2c742d48b14fada16a3eb27c0cf811f713e9677e8fa4a2bb3bf48ae4e179dfa385a9aacefd0b8141fe6ef8c0318124b9a999cddf180a302c97353179ab24c5c2658dc4a8530ab419492e6a96b31dca5a50d99f72373c86c902aa62b3ee47c094951f9654346e154e7a9ce068c05293149b2b31dc8674d9b9912323497b4c19a7b6377c04b811925cd3dee9ed8ddf19df2b744ec92e6a9a32fe45fe91a0aa03377c9ed8199012e04649b09500a95f42d46ef8eff1a0a3eac7c194af29a24c0267ad3e7252a50baa8dd04127b6546c6ef4efda13242d477e93db1d6e33d467793011ef64044a128d3b1aaa34e46a78c191b363654a148ecd26663b7483f8ee110d61b54a23935527363e0c3cb90671a5a4fcc0748fbf1d363a5c92486931fce30b283fd0411ef63bf480893db1bbe33d4677933120fe37bc9cd53339f7242d48208cf51dfa5094677930126663e0c69694291d9a3dec808877508e2367498c8f8127b63adc6ef8fd507fe37ac8b58c191b3636546a18d4126624e6c83f8cbb1d2e484c43593550f2e4fcc4f4941f1ade420c839507fa0823bf49ed8ddf19ea33bca8d5333a0824ccc77e907f1ef640449ed8ddf1faa05fc67a8cef26624e6c8348c5518a237be9098cbaa667410477e8ddf19ea33bc99954299f7236747bd8efd263250a46f78f151f95528e5db94a29e2b3abc78a4def9f7242d484c8efd1aaa353c7bd8def1c1e33d4677930125e63e0c7be8d9d26323e048088fd5136a306462a8c77288e4eec86f4def9f7242d484c8cf519de3bf498092f31f0636747bd93191f024f6c75b9011284a35546a78fd5136a366c6ca8d431a8237bc7dc8efd1b3a3dec98c942928ce3ee485a909919ea33bc77e930125e63e0c6288d9d1ef64c647c08d551a9e3f544da8c77288e51d486f54679f963abc78a4def997634c49098c5518ee511c1c690df1dce35bc8a38def283d484e7dc8d9d1ef63bf498c942927b63adc67a94251a8635047e58b6b27493c5677e93db1d6e33d4a128d4119ba3c4478a8de2a5e73ee46ce8f7b1dfa4c64a148cf5284a4bcc7e592131f7242d46ce8f7b1dfa4c64a1492f31f9633d467793011efa3e048088fd51832519c7d65213a7360e3490952f3a0823bf49ed8eb71ef6404467a94251bbe350c6a08cef26624e6c9d28b6b2a3632ea909cfb9216a31dc67a8efd284a34b46ce8f7b26323e049ed8eb719de4c048088fd5136a350c6a08fad242632ec78592f3228d484e7dc90b520823bf47bd8ddf19de33d46ce93191f024c047ea8d9b1b2a484c7d64efd9dfa54b435690091efa55d48468cf9179e33dc7a18925205154b6a968efd281a40847bd93a319f233dc7b9908d2b2255d45e48f7d214637dc98e8f39266a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f9c8088fb71ab6402435682551c2e11c47c98ee721164ebca6494df2026371462c8f8726663df483a8ddf27ce404480486ad04aa35647db8d5b284e370c84593af15fe3b9ca128c051816497c79d8cdb226a34b48b58f81282e0ffc70b847127b63adc3cb94d908c62eec00a8fcf256a3c8c8418e8128653e1ea5a8fc0a1173b9c9998f7d20ea35646ef93e720223edc6ad94271b863b546028c0b24be3ceca1290090d5a09547c091351c2e11c47c9950129ce371480b8fc10b1e55b280bcddf26663df49f390111ab641d47c0941707fe26d460894cb0b9a41c47a48ca92936422c80b5427980a377c605925f1e764ccc7be93e7284e3e1c9ce9501275d509e70b84711f264ccc7be8ddf27ce404480486ad04aa5094a528fc1180a302c92f8f3b19b63a747598d59284e44c489a8d2d1ce608d46bf9345295544c66e28fad26663df483a8ddf27ce4024356825522d6356c7c094171816301470b847127b653e462793af19ea20748988fcf04be3d548f65427a84a4ccc7be8ddf27ce4044a528c0b24be44d474d8c051e7634b46ac93db1d6e52bc6e294271ab2377c9998f7d27ce4044a1294a5295e37146028c0b24be3cec9ed8eb717b9509e9d7950129da4152a57ce1708e24ccc7be90751bbe4f9c80486ad04aa45ac7c98fc11ab63e04a0b8d551a9e42249d7881d1f9e3d547fe8f6ea11331dc70b847126663df483a8ddf27ce404480486ad04aa45ac8068f931f8209046ad8d591f6e3ef47c094171aaa353c82593872761529689a8e9b1a5a1e5c4f4858f27e54f9e6058c0527ce5294788546fa5f240247d2946ea26b44d4844901128364f1ca579425197e32e41328371284e3df4a5290c122c1422689a942521123eec89a942f288e4eba7ddd41b295e3eec9e38f7d124a0994a135447a84a33a49ed8cbf1e5632e4a23542fa81250bc77889b51ab23edc89a8d051ab6379477394c929be41a46e293d518ee4ddc9df4de5a26a3794701942f1de2385c2388d551a9e4db480486ad04aa45aca5e84631f9e528c7fe8f6ea97b380c89a94bc9bcb3e0ca6953bf836a437aa5ed42527b63adc6ad8d59147a52f49df851f0d2637948c0536da26a3df4933916526da4f1a97ed3db1d6e356c6ac8589222644442b1851f2305380e70191351c2e11c47c98d051f82095435693d520123df49b68faaa85f380c89a8e1708e23e4c682942f25fa50bc89a8d051b2a45ac12a86ad27aa40247be8fab06e2509a97ecfc104aa1ab49ea90091efa3eac1b894269b2b422489a8d5b212e3e94a048d9525fa402483493af1bfa2f2c7c1901324de529c98a4d95a112425c7d294091dba35647db9135284a33a49ed8d5b197e3cac65c94d31f0649bca538dc31b8a3654a1293db1d6e356c69d8d591a722d1c2b990fd275a24b434987c1100a444c835866d0ac6480c7d78ea31d2a43d26cad447275d41a6a048d591f6e44d46ad94c929be404c6e290691b2a3e0a97ed4091ab23edc89a8d051ab63df47d58dfd294e4ebca6f8dc4a88f025c52d94469797509467493db197e3cac65c85ad055a511aa17d135285e3e0ca69542f979a2f2ca175447a4c64b6a701d13529a63e0ca128ce9197e3cac65c8e03226a534c37b8f829c074b6c9318a1f1c05534ea128ce927b6377c933933b22ca534a834d42519d24f6c6ef92672676459424f93c699eb356ca048d5920223edc7de93572969380e2708c03180a09f29b6c26506e2509a6fed42519d24f6c6ef92672676459442693c6a16b2acc7e751359ab644d4a048d5920223edc7de90b50f0637141c693af2096163c6fe87bb1de226d47668e1708e234146aa8d4f18ee437c62a8fab20121ab412a93871ffa3dba89ad0b5226a52bc763936ca26b163c9c750b59d5e42d489a94af1c063dec7be8cf51ab641d47c0941702fe31449b693db1d6e34ec69c89d924be4304a5290691dba419c2788f131bc533d67bd8f7d27b6377c56e8cf51e75380e89a90b51ab6356470190b5288e3dea701cfcb1b8a4c64a4c8f7d1ef54ba69748fa5212e45ac12a86ad2011511e66e90b5226a52bc6288e511862506c72e8eaf1ab635546a78f7d20ea513c7c09447282e05fc4da90951bfe4db47d68c7724b23dd4a5193a71c0631dc6ad90751f02505c4da8b4f289e385c2388f9327b63adc69d8d3916aa10fc9468f671dce4bf4a1d89f327365194231946d25e24bea701d19b17ae2774701943b21bd3c4692f8f3aa26b42d46ac9011226a37146ca8f831ef5365680894091ab635647db8fbd26ae316477889b51aaa353c72894a71b2a37a463a90df1ffa08947b78e672355529e6aa8d4f294d365662c8ef1169e4d5c94689b51de632c46ca51359ab240447db8ef128123abc9ed8eb71ab644d4a6f941d275e370c66e8de317763c847888da7264144d685a91351ca240447788b4f1ab23edca048eaf1ab648b47209081281235648088fb71ab639046438ef71d464122840d3af25ea4da47d98faca45b44d469a8d5b281235648088fb71f7a3bc485a8eaf27b63adc6aa8d4f1b8649bc66e8d7f1bc62eec00a82171e4248b47c58f111bf63b5c840905f1daa42646288e5107fe2d3c0e0928d195a41c284ccef3213237a2720cc511ca230c46ad94091ab240447db8fbd1de239747798de91fce3b747208c9b19325342720d3db2812) (q (ReplayFast.packedGroup 6 0x208477994652a63286c7654dd9a3923614a93539f98ee34ec69e944d21c2519476f846b1d96286c779542398324ccc68293cf1b9253e465d8c771ab635647db8fbd1de226d477091351aaa353ca11939f226a55b4980907b29a54e7e9c7939f21be42cc7798ffd1bd2376464c958ea9f353e49d753cfa6664ba49b0923718324eba91bd1351a5634dc6ac8fb71ce64f6c75b8d5b1a7a34e465c94c91eb200343fb8f1720de48d491b8a3729a6337489d8f27207e472402b91471a264f3a9abd1352ada4c0483d94d2a6674ccc6ad8d591f6e3ef49ab8c5918ee3bc44da944d2a62356c6ac8fb71f7a4d5c62c8e5d18ee3bc44da8b4f08d63bcc6f4943d27ce356c6ac8fb71f7a4d5c778846b1de637a4a1f8d551ffa26d4a268c5918ee385c2388f9327b63adc6a7944f201233d4a6a94f91ede1ab46e193af18de09548d5916b1f823b5c8068fcf170a15cc50d905aa7cf3df47bd543da1be277411291ab1c7238fc9468a03233554c6870956f219e08944358edd2a623bc45a78d591f6e44d470b84711f26356c6c78de9287a46ac71c8e471cc24a346e184371d363dec7be944f201238349d786ad0272538c12a90f722d63f04923900d1f9e15cc51b8be4aa63394ca9853339f5a3dea5f2ca1b27014e76602939d19d2498c5f293c70fc64f6aa2ece2f28b92f965f287831bbe4ccc7be93e717ca4044906838d275e35646e287bb211148362c78be5a26a34b49998f7d20ea377c9f3901120121ab412a8d5b1ab23edc7de8f81282e385c2388f9317ca48347e08797294a370ca4b8ef31bd239845f393331efa41d46ef93e72022356c6ac8fb71f7a525c7798de91c2e11c47c990090d5a09549068fc1294a370c89a87cb00523714a49936097cf2f9c76a93331efa41d480486ad04aa45ac84b8d5b1f02505c1ff91351c2e11c423185b91f9e3fd472d908321c63b7444493f31d2638325f3d49b275d525e70b847126663df483a8ddf27ce404480486ad04aa45aca4b900d1ab23edc6ad8be51f2648347e094a51b8644d43cb8ed51a5a39cc6438ef717ce356c9998f7d20ea35646ef93e720223edc7de8f81282e0ffc4da9135298652bc9f98edd0c8241c46e28ca928652f9e79893aea8671d247a454afa26a3a5ca805497a6663df483a8d591bbe4f9c8088fb71ab62f9470b84711f2640243568255241a3f04a528dc3226a1e5c76a8d2d273a45ac84b8fbd1f02505c1ff93db1d6e34ec69e8d39160244e43ff80151e323f5c8a1906702ae2c5c1b38edd275e3bcc7fa94c3292d483689a8d2d273a39cc9ed8eb71ab634ec6ac8d3d241a2c0466e913b0ffe2eec78c9143162e3cf48e4520da6663df483a8ddf27ce40448048be5226a34b49ce8d5b1ab23edc7de8f81282e2d3c73993db1d6e355465c8cdd241a3b1c6ac8ddf26663df49f390111f6e41d46ad94af2866370a906cdc51afe48346bf91351a5a4ccc7be90751bbe4f9c80890091ab23edc6ad8f81282e250c5f38be927b63adc7738e771ab64ccc7be90751bbe4f9c7c094171aaa353ca658f871ffa3dba73bcdc31d3608d46fd836d1eae405493a8f591d72404c7d68c4b0f6a10a2906d4331b863a6c11a941d1bf60db49028f571e264054906927522763d646888d0f20263eb49ca90591ca63ecc73b8ebd02723bca5f2cd591bbe4ccc7be93e720222f946e2907520121ab412a8fb71c2e11c47c98d5b19ba53fc7e094fd1dce4b44a8694c91b864ebc2549016a5a33b9c9998f7d1bbe4f9c804901318b252d2a7ece1708e23e4c9998f7d20ea377c9f3901120121ab412a8cdd29fe3f046ac8be51b8a44d46968d5b1f6e3ef49ed8eb729fa3374a7f91351a5a4e746ef93331efa4f9c9ed8eb7001a405483792fd22764ebc5809088a9fb3d64809935718b252d25f2d1351a5a35646ef93331efa4f9c8088fb71ab641d47c08be91ce64f6c75b8be51a6e539c7ac800d25a253f25f2d3331efa377c9f39501275e4ccc7be90751ab2377c9f390111f6e356ca6f90090d5a09549ce91351a5a45ac7c094170a122fac5f28e1708e23e4c9ed8eb719ba386497e94ff1dee3c4c7e08c7d214e2c04689900d274a090476b862d216a16c2a7eccdd29f94e766ac8ddf26663df49f39011181630149ed8eb7284a497c79d939d1b8a509c6ac8ddf26663df49f39011273a37146028c0b24be3cec89a94251a5a3edc6ad90751f024f6c75b94e729da3d62a13d50121172f749d7539d9c2e11c47c993331efa377c9f390090d5a0954a128c051816497c79d8cdb273a422ca7f8fc1284e422c9ce9425180a377c605925f1e76336c89a8d2d1ab64ccc7be90751ab24f9c8088fb71f7a4f6c75b8ee720964d5c9d793e526c1509ea5a8c4f1f59422ea1293331efa377c9f390111ab2163c3c1838d0f76371484493aea9ff44d469693db1d6e53fa9ced425226a385c2388f9326663df483a8ddf27ce404480486ad04aa4e747e08797211635647db8d5b284e370c6028c0b24be3cec66d8d2d22d63e04a0b93db1d6e163ca6c8bbb042e3c849448f8b29ea3f3ca158ef7299e3712784cf0920cd4e766ef93331efa4f9c80890751ab23edc6ad94271b86532c7c094171aaa353c7c38ffd1edd50ce9998f7d1ab641d47c094171bbe4f9ca658d551a9e3e1c7fe8f6e9f0f398cac7508ba6663df483a8d591bbe) (ReplayFast.packedGroup 6 0x3dec7b38fad266653d49cd90111dbe2084a989464a9ff32ec69b94ff1eb2003478b9239247d4af699994f52736404495e938f147a44d49ed8eb719ba3ffc3cb84f11e2653627e1c38d226a39cc6ad8d59282e3f0c860cf7d21814b1661992c4a0fb506c89a93db1a5a34ac9e386b9197553fe6ad8d590b6e12ac6fa546fa66653d49cd838d19ba40446ad8f81282e26d47b390e1257a0f1c9c7946f0ae653fa7ffd011226a3b7495e8fff271d43067bd8cbaa9eb511ca7a93cf2666404489a8ddf2182540483e939d271541f69c7858f20f553d67be8c189a230d048755093a07e344484953cfa26a33a4a128d2d279e4ccc80893db1d6e34ec6aa8d3929ea383c36a907d1dba4af49c7858f0f2e3c24a6c507da6663554a7a8e0f1ab63e0483e93331aaa53d4707911f0936340c6e0913519d2509469693db1d6e540474b904d202230647be9295226a33a4a128d2d273a4f6c75b95352716536a88fc3ff136a4ccc808911f274e3554a7a8e0f226a33a4a128d2d279e356c7c0939d27b63adc9b48e9724e23a3460c8f7d252a3e146c294c51dce1b04841946e9f0b3704826800d246a3e149c58a5d2ada4e3a7c2cce9284a4f3c808939d1a7a34e448f938b0b1e4e3a9b4ccbb18b223ac63b90dea0fb505c7be8c18a98b53149525271a26a33a4a1293cf27b63adc938907d1b81447e6aa933329ea383c9e790111ab63e049ed8eb71a7e34e456c8e6f2722447c65d855126d223ac7c291211efa3b547238ea7282e51bc1ff8e55224553d67578ce9284a0e3446991351a5a4f3c99990111ab63e049ed8eb71aaa37e45dd8015042e3c8494492b51e463c5ca7a93a71d0249dc6e08edd209a32ec7bd8f7d282e528c92c8f749bbf4f6c9988ddea7234f3c89a93db1d6e2b64737911f24e215449c88dc0a973395494653cf99d2336ca1253339ab23edc89a8e7327b63adc6ad9333279e3df47d6944f26c252e4a7c8d371a5653247ac8dc3001a1fdc1f68f17146e51dc89a93db1d6e4ccc9e78f7d26c234ac7d6944f29f2356c6ac8fb729923d6478b8a3720121ab412a916b202a52e46e18c4f1c2e11c47c98a5d1b0a015c8a391112306286c2b9900d1f8227cca595477a07e337422b819b284a40bc8a385631be94f3e9998d591f6e44d473993db1d6e34146ad93cf03362974a3b94b524ce45949e79477071a4f1c51e8d4f14ba066c766907f2666377ca3e8d591f6e44d47398e1708e23e4c9ed8eb71ab65154a5c8dc329c652cc7e0825520ae34dc695953ca96b37249b08d371a565324a9ed53d1eb152cea5994b4a8ab4e74a2a938ea8ef353c9e78a5d03363b349998c771ab635647db8fbd1de226d489a8e7327b63adc68294771a9e4f3c6ad8d591f6e3ef470b84711f264ba480493af0d5a37f482582550b1e4e1aa3bcdc929f232ec69b8d2b1d2e40fc006904d1eb23bcc7739476a70f52d47e04d4fa79e3b34933916518ee356c6ac8fb71f7a3bc470b84711a0a32fc6aa8f2b1972353c62d8c4f25b637241c6858f0f764ba480493af0d5a412c12a93871ffa3dba9e7d3331a0a4f3c6278dc925d24d8491b8c19275d4f3e93391652666356c6ac8fb71f7a377ca3e91351ce6385c2388f9327b63adc6828cbf1e5632e49e78dc928464e7ca5c8dc329c6450c77b8c871de637640da89f310d64b6c9ab8d2d19ba403478d8a1b13d23f0412a90571a6e559c0068f17247240fa6eccd5b1ab23edc7de94231a0a4f3c6e4939f2972370ca7191431dee321c779933318ee377ca3e8ef1136a385c2388dd91ab635647db8fbd284634149e78dc9273e52e46e194e322863bdc6438ef32666377ca3e8ef1226a39cc70b84711f264f6c75b94b326ae416c76e8aa91842356c6ac8fb729c63ef46ef947d27b63adc78d8ef3190e3bdc6c28ea30a3e3ed48248a3728c25092610d00d193a308489a8e9b1c2e11c47c993db1d6e34ec69c86930b120a047df90151f2e50f487e906b1f8236dc12a928120ad308661088d308ae015c31693010ac652842b9943d29a63f0400687f71a5a0954738903f20ae345c77e8d2b1d2e39cc69b91c3247e1fdc9ec92b898430c1c45a8e1708e24f6c75b8ddf1dfe451c8888ed90ac63b5440e8fc91f9e308471190c511463b4282dcc77136a3b8470b847127b63adc6aa8d4f1ece42cc4108ef31ffa3dbca51900d1f9e286c316881d20b53766a5a944d21be4d5c8068edd1e3548e651b8de980ae451aa1ed1351d36385c2388f9327b63adc2b994d31f8234b412a904d20ad450e751904929a551860ab91469e3744d49ed8eb71a7634f450d8f1b226a3a6c70b84711f264f6c75b86930b120a047cc90151f2e54c46d98dbb20d64a042b994609e37451c46984572602534c6968b0122763c6c8a15461a8c2415a9abcddf28fa45ac7f1825526ae415aa98cd3b1a7a54c2a59cc771ab635647db8fbd1de226d477094b3216650f47798c991bd150f66aa8d4f2b1e4ec2a59cd551a9e52ca9cfd4231a0a4f3c6e4933318ee356c6ac8fb71f7a3bc44da8ee1226a4f6c75b8d3b1a7a32ec69594c91eb24d5c006938f1f3221ac9cf943d226a4f6c75b9333197634ac6ad8d591f6e53247ac8bb11f2e003491c8fef0fee3a5c6aa8cb91dba2c4493a8dc320b2376477883071bd204e464e90f720d63a9c76a9487274d50f67b390b31dbe))) (q (q (ReplayFast.packedGroup 6 0x503463390c19ab64df698d937d1f6d343e71291da9a7705fc6e792e51a7644a469f85d31dde2f245e38c5124a2427468790c1193a4bf484e89371dd94bf68c58e2517e64bf48cb50c19cce31e45e48bc71ca2314484e893702fe4b94928928d236227bc37c918a9a1f48848d252fd8f6a4bf2894cdb31f0134fe6c78d911b8e3e0269dce5118a2427449b8ffb025e4bf26d9cd571aa63eda97ecbc9178e427449b817f25ca49448318add2315523e1ac8cdf10f635fc0be8d351bf254a400a83a7291d501e43d85a912e234bca158f331e9d3f9e04b9414a0b3322ca4d8dcf2081319662f8c650b6147c681293ab9916323c9d0544f9afa068ca80cd331bf532e6402800d07063a646999055250e43dc6858901250546ee8dd8f2119b2247a88cca05062644629a4cc6118be43aa9cdd39b1aa2354c92c934918ce370c97c90409ab3225c713901a9aab458c7d58f3126c1419618b9064a4b350346a98d511a923dbc7dc8ef526353b261db80eb22a13b3e83590f50a8a3a04a89534793061c6c9364f11980e30347884dbfa11a4ca41b882651b7d427e98090091efa50845e790bd211a0dc4132909e9a1b303468652f1862e17249785033911e305481950b19d823b848584f8f9912322c7c74e0192e234ac70052ed9cea4bb27eecfdd19164d1a856ceb31dc242b2859cc4f1dc242ca6e8cef916fa37429face6303da4fd29e4cc4b2791357e5fb8e1f1abd4f8e77c93e2a9533044a5452cf990a4b3a95bcc33256d4b4e5fe92d2a597321496552ad990a4ab2961cbfd2585339e67393011d9d38c66728e3099b335dc66c8ec8a4e7318c64192729c3b320c6318e1c9b8b4e6c6e292589f6f4e6c7db9258a763371435f531b9f6e1afa80ccd3120313c7676d8f1ca96f0cd4a5b535b90aa4d6aa02c5dd28094f0669993c0a66f361499b541186525042836cd2d20d9348e3c18d22a8e30e34a384eb59a5a3ad2a6cccdd29b13da66278f68a92334c4a4854f397e253caa15cd2f28554c7e63e931e98eb31d498d4e4998963922aa9c4e52aa5539ea7387e09eb334ac7ac54499a565122a07cbf7281d535e42a94d6a5d734ac9755327a17a4c9aa1cd0bd28714a6e4728b310c9e45447a9906aa4bf459492f9262a3fb36248fe92031d464a6aa10d4211dfd51ee924947b1f713536a068d4d1aa64ec26add40d1a9635449d85367a4921afc9b38ffd1dee35447db4ef1a81a174c7788eef0d7e3e046a68f6ea7b7174c9728fe4a26b50949d490091f55509660090091f5640da9cdd021281b4c04a0650759d5e49da65fcbb11f2e43d2798ce5503823eca92fcce924bd4c069808f311d3e39f465f90751afe4e6ca128cdd226a34b49ed8eb71ab635546ac8cb92a02513c7578de3275641843ff8bbb002a085c78991f11bea3c849158f8b20b22ba42b18fe7280e454c97e82350c5a36cc8ab86631a7634fc42c87e922513cc665f90751afe4e6ca128cdd226a34b473993db1d6e356c69d8d591a7e4c04a80944f1e624e54abb918305ba21643f4836d1bf244ec5748563280e1e5c68791531bf64bf43168db3046a44a68949156a89f513c9d790c0a60332fc83a942527b63adc9808cbb1ef63df45ee9501289d32ee65f9075284a4f6c75b936119763df460c908aa60332fc9808f7d2a364d8265fd075284a44d469693db1d6e32fc65e8ddf20ea44d4a128d2d27b63adca76945b1eb1377e6ef91351d2e34dc83a8d7f2736509466e8d2d1ce64f6c75b90931a6e41d46bf942519ba44d46968e732aed424e849913a9bbf4c046ef8f7d289e2dac7ac91c10fed41d683a8f7d1832356470b8dc52022534c65d90751efa3f2c6e783071ab63bd47d293192736509466e91351a5a4f6c75b8d551a7a34e470794c91eb200343fb906f246a37e479387971dee4e3c9c894252736337489a8d2d27b63adc6ac8e171b8a4044a698cbb1f964c646ad94c91eb20034837913b1e2e28dc69b8e731a2637a481f5391a602234c9c893d7256a4e9c71594bf89ca52faa69d0751efa3dea9cdd4251c2e35641c687831b8a41d49cd8f7d18315096a128f7d29a55096a129447289f3554a275425a0ea35fc89a8d2f284a39cc9ed8eb71aaa24fc9e393611a6e2dac7ac800d1e2e3d4491e903f146e454c22b914726be055c93f53c7a7b62b74a128ce927b6498c35c93c6a89f383c9d7944ea0eb41d470b8d5b1ab237147e590112931385e70b90751efa534c70b90751efa502460c9396a813385c83a8f7d281255b49c7907f273a4e2aab6d13520ea3df4a0480f72ada03dc89a90751efa502483d9332aadb4c04ab693339ef632ea70bce1708e23e4c9999011279e341498092fb1efa3e9484b916b04aa1ab48044d05a66640446828c4f18ee53d49cd8d5b1f0244d47398f2b0ffe0fb4496941b1a5a0e347988fff214e2c04a3289f3104251bc7b38f7d136a3dec8159533197534166828fad25d23722a0dd3332022506c9e381b51e560fb463b94f52736356c7c0913527b63adc83e94d31efa3eb4a0b89b50d7232ec7858f589e574ccc808941b27b641f479592bd0fc64f1a795d2c52666404483e8f1929ea4e6ca0d8d5b1f0244d473993db1d6e32fc6ac8f2b197251fc96d8cdd071a3cc46fa85631f864ccc8088d3b1a7a21ac4f9938f28ca2c049da4fc39f8626d4a7f8c7718b2) (ReplayFast.packedGroup 6 0x14f489e8d1d2ac1357e7738d911b1e364c37387cf1f6e4ecc7de8ef30bb2357c9894bfd8ad213749964d5fa6023a8c6c88d931b0a147c92092a2a6274c4ca065293991632b47dc53b3a766503277ad4212119322e3f08c8b191e3bd46c88d97274132b63f08ffd24923bd46c88d9723e148567e593b11dea4922928ccf119d63dfe7bf9420a86f4c047fb947d25c138f66468c9727b7373c81591289eb74c0449f8d7f1b263644532851f25463d449208dfb1ac23d6a653d28f260232c429d8c871cba329c5a783850b0e373c9d793db24a63f2c2388c7721c23e4c11289dd1f36551c3568e2d1c7a40248ea8f7d2555329e7298ffaa3132f245e38c8f06520ab48c4554f9f962f449d8540b9f5650949328cf319e23bfcaa84d3ba5ce50e46f88fc928a733cc6789550a6a315a426e9350a5df3eac9d44bd1991a321c6c98d571ded4aae5be92e72aca50e49a8519fa556467a8c3ce5d02fe05ec84e8dcf126e4bf489493af230e2f4495592ef28a65034977817f1b9e4bf48949187192e40ac6c292e5268e4c6c84e8937147634eca058ee72a9e4e0c65392571d46147c49f92bb286e19c4928540ba602503469d92ef02fe373c97e9129230e325c8158bd11b0a4b949a3904108e23e4c7cd86ad2636427449b85d302f628ec72e940b281a34ec977918702fe4d1c6e7931b213a24dc90a8cad24ae4a4c7228e371abe4c040bf8dcf25fa44a464b902b10aa3a8c6c28d91268e31145fe84a10d76535c95386710c1a49ac8a690f71ace48c25fecc45187605fc6e792fd2252325c81588551d46427447b8dfb26b619c476a92bb1dae4d048cb8bfc9abf4a3c29d8bfd17ee479a949d40d02fe4d1c6e7931b195a495c8c392ef213a24dc949853b1abe2ff2a05d0531caa502c9498c37188a14ec3248bfd2586357c92b851f14ca24fc6fd86712aa64aec5be8e471a1d514e7e58c591fa631dca29928f1c6a14ec8508bf717f9554e80486711b923bea8f3cb25232532b60bf8dcf25fa44a48c38c972056215469d92ef1b0a427449b851f127e535c7298671252249466228dfa9a774c04a0692ef17a205fc6e792fd2252461c9729347208211c47c98f9b0d5a402469d931b24a228fc84e89370ba63b748d2938320a639549498cad21f6398c7b783cb207547a6697903a97a3427449b8bd11dda2ff25e8d187213a24dc0978c4b15ba50daa35d46b1e8d30be9328c279dfe42328d2d3471b9e133c7db5563927e4542910ce3919324a325fed30102fe373c9729347208211c47c98f9b0d5a40247be93af14763bc48f5508f9fae423c2aa90fc9ef72df4ab294392659461ea06817f1b9e4bf49728a3b20464d1c98d92ef230e399c65d8f6ea30f05fc6e792fd25ca28ec811909d230e387c37c8bf7232d461ea06930102fe373c84e89371ca64bf489494531f964b9451d90231b8e4d1c98d93af208211c40bd8e5d230e495c7bd928b252630dc9c18bfd23d648847118e2116fa4c348b58fcf103a558a910c17b17fa24fc0bf8dcf1afe4d1c92891db255a17fc910930102fe373c9729347208211c492886e11daa20741ab8e231c423f3c5be916b26194886a148fb6a5df4c040bf93af1b9e4b949a3904108e23e4c92889d915ba462c9778bce97fb2fe45fe91da9de330247784f7b9cba05ec7298f7b27fa05fc9d78dcf25fa4b9490a92211476469471791db17f247ac6138c2f047a2f44a06930102fe4d1c6e7931b25fa4b9451d9023230e495c84e89371ca644a4a298fcb1b8e41042388f93178a2df498691e92706479c2b981611f81479e0bf8dcf127e35fc9a394291f6d47a6980940d02fe373c97e8c17178a2df4986916b1476427449b8e532252514c7e5934726364b94811918724ae371c69d904108e23e4c9288a3f23d2479c8f085d32442554c70e8fcf17ba4c0476a8dcf25fa2f145be930d22d64b949a3904108e23e4c7cd86ad2252174c9e9893f0c5a558c82984a9045a3f04708825b22921a4c7a8936b285644d25eec1611f822f8c231915b2ac6414c94b90e297a31b645e84f7b82fe4ebc972925114762ff4956823d23d54ff67168e2123b5461e63e817f1b9e4bf4894922127de1dac8d95563927e35fc9a38dcf1f6e50a6267929a9a7734eca148a1f264d50a6980940d02fe373c97e92e5268e41042388f931f361ab48048f7d1ca2314498d912928524c040bf8dcf268e4b9482084711f263e6c35690091efa3944628909d126e558c8c38add1ff5461e980817f1b9e34ec5be8eff25fa4b949a3904108e23e4c7cd86ad20123df4ab18c011f924dfc8948dc70ac62b740bf93471b9e3edc7288c5125fa44a484e893728a64a449458fcb1dce4e0c75f8b310c9e461aa14d25728524ff265dd3471b9e35247db5563a60205fc6e78eff24ca4b949a3904108e23e4c84e893725ce3e6c356900913b2558c6e453afa602373c9729347208211c47c99443217955966798cf12ac94d1e6e792fd2252364c6cc902a9de34b9c5e74d3b82fe373c97e8d3b281a4c042708bc9178e39446288c3102fe373c84e893725ca494451d8e5d25562fd48cf8c4718fa31ec63b8ef120464f6c7e58d931b223fec238931b1f023adc7c98f6f1d524d1c7288c51213a24dc4ec8ffaa68f462c156849f24ae3abc9e9851f254a4a8c78993471bc63f04a9b908ca5fb)) (q (ReplayFast.packedGroup 6 0x34acaa4800d1eb2223c4919260a9b734e4a6d8fab24d2499479b95811dfe3fdc9e8916b1f8214bca9a8d131f9e3dbc8468d8519ba1c9c7558e751a624e5495254db997a11c47c994db197a11c47c984a91f823fdc69e8f6327a232d465b81b91d5e4bac1fe8fef001a3d64447892323fd536e84284a91f8154d6731929583da4afa69cc6df1a71344e5e78d129a2331746888dcf25fa53b47318e1f28353706731940d881e4afa5f7c46b0dbe2c745f794ec9fff415c7b150af9b9e4bf469f86df18ee433c04c924f1a22494c56f872d197a11c49a3931b17de41c487d90af236a3dbc76a8e3b1cca12544228fff1f9e3844806837b159e197c7579104a3cf31dc6e792fd1a7e11ac2e991291a06414c36f90cf0132493c9c594ec9a2338bca764d039b9e4bf469f8c7721624af42358cbd08e23e4c9a3931b1d4648e46818ee72ada0acc86790852b0251e492b872d243245ac7b89269179e3dec7108bf501b63f0468894ff23ce447a681d2bd1b9e4bf469f8c77216248e465e84711f263e6c35690091efa499c8b293af1a064af46e792fd1a7e31dc85892e91d46373c97e8d3f1b22363c9a3940d1d363bec87a8d1122d650dca9b8d3d210a24946f9908ca81b4ba47518dcf25fa34fc65e84711f2649a479b95811fee3a648b5940d1b02344438d925aa81b373c9348f371fee45ac65e84711f263e6c35690091c3a2df463b934726363edc7b78359281a3b542b9867f24ae3f3c36a8f692b46474456f4d03a47e3c245be94372aa63f040b093e2a23f4e5c9d48fc728722bf439093b5218e3b8c88e54ffa75e4b9408c94fe9e133a8c9cb8f09223e32f42388f9301b63f0288fd0851a563d1c4038fef001a3d649438d0b24c234047854f09997a11c47c98d3d01b63f0291fccbd08e23e4c7cd86ad201238749348b7d1e6e3fdc06d8fc0a47332f42388f931d323a6ca98d58124d153fe04b91ea9df73a6c65e84711f26373c9a38805000e18347f79015241e4ed48088efb1ee256046959449250e4a0c2e88fb6a76b20147f793471b9e564c7db4fc3900a3fbc6958eaf24ed344663b8cbd08e24d1c6e7931b1daa15cc33f87a924ae3f3c70885d90daa3da42b7810f24a63442a06ce9925d243d44028fbf197a11c47c98f9b0d5a40247d592651dfe38745be8eaf124a43fc2c7908ca5d34d1c6e792e8a16304bc8584fdf9fbe5032aa5d3012a95510e9809442a4c34c04930530da6024c3270dce1b2819409e9809026a8f34c04a3c5581a602560296cd30125b15536980954caa6f4c04a9b4df3a60237caa46d301291955269809548a7d74c049f54c93a602324a904d30124114dfe980937ea6e74c049b9536ba6024daa7b2cf65281948be980922ea4af495ca064f9ba6023e6a8bed30122f941169809044a38f4c048e35241a60249026aed3011ab945ce98091729edf3dbca064e6da60239b279cd3011e7146fe98091be9fef4c047fb5085a602421295ed2bd16462df2a3fcf7128a648f295ed301197a11c47c98f9b0d5a40247be95531bbd3c2e6c292baa82f3cdc83ecf711f8d4f466e792fd27a244a2718ce3123894ba63738fb6a8df4d1c6e7887b1f6d40f66e792fd22523f4c72a935f251a40f48675465926e493c72a91231cc653b26c5cd850e36362a7ffd40d1b9e4bf469f8cbd08e24d1c98d941b1c8e39947318fcf1ede2b3c6c08deca837476c87d8b1d25853cae7168bc9275e4b943968adf23d62fcc85053e19b9e4bf49f09128a9eb243ca765097915e15a4ab04d399a72448a682c2b3205d4f3e7b89333a8a64cb283dccdd1fa14e2e0518a891cc6448a9cec35b29d941fea0693471b9e4c6c97e91290ba63aa47518f6f06b6414aab6cdcf25fa44a439b86c1205556666c18ea52b314e5e9a38dcf151a3edaa04cce119ca4712a4ccf5722fd2fbe6398e63219e43ec9278098a43f4c04a238c4b197a11c47c98f9b0d5a40247be921f2446432ca098bef1a753ea66c18ead1f514d7e50694eca9e3155ca764ddfa60232f42388f931f361ab48048f7d24ce45949d78a1f1bbd31e663c8e671ca2373c97e91291fa6155ca7854d3a602534a91ed265265a4f1e77f9438a88f4c0465e84711f263e6c35690091efa148c9d3c49f1a7548469809011197a11c47c98f9b0d5a40247be908d1dea49446769210a7af4d1c6e781c51f6d37a61698fb69a274c0465e84711f263e6c35690091efa499c8b293af0cea1da49f1539199e64e3e96d8df69e4f0ca4a094e0fa57e20ca69cce6329d934f69808bd51e8a54dcaa85319a1be31cca764fa5829253b2a69cced19d64842808d30119e633c490853e190aa4f8286ccee11b9e4bf489480a521b1385e42688d71f8d424e66e9577198132f69a38cbca82b38941569414a8b7354c6ab8dc4a8f74df4a3d50c1a18250329bed40d1ab6322c9be54eda81a356c6e78cbb26363dba7ced3011922319c804947b1f393cee9318f3b143e2c8c85e93e29bbf2c8c9f14cbd9b9e4b94820551b801a41bc6604c19a4ca3bfc492908ca1174b048504bdd9246258c9424e1d9f56499477f940b28724ea2687c1572225554e6018c091a7548c69808f831b263a369b2913520823e767ce86aca4d71a4c416906f24d53c7666d83251e3a44447468693105a4aec8378d1f1bf13e063f092fd1f0149ae980937f0d6a) (ReplayFast.packedGroup 6 0x499479b8eff1fee42348b58fc10d6a2ff480685731e3a4cb468793011f06364c9358e8ca2432f6c99892e51b9e4bf48ee8fff289a312c8908dcf25fa44a497291dd1b8e31dc9a394ed1f6e31bc8eb8ed709ca4f5c2e98dcf25fa44a49af90530c9e53e4a788edd197a11c47c98edf263252cca7c8cbd08e215cc51e906b0c1a491c9da91bd1e1a28dc69e8f891a0e4522a59cfc11fc634f48068fcf12e225ac50d80bf103a48cc1409148a63353e465e84711f263e6c35690091c3a54447fb916b1f8240347e78573147a0d6450d93811ff241929ebc22521c155c65be94372aa645ac7e093e3219655c470e93d718ee4cc46258dcf25fa4b949af93192a2e53b48ee8e6723ae267489053d7a7ae414ca3bcc79242155c68c3921b9ca253c46ff50cba75e373c97e8cbd08e23e4c7cd86ad20123df4933916516fa554c9f18c4b22522fc40da94470cce432c63b921aa19720a48654c79997a11c46e792fd2252174c7238ea71d463f3c77784e523ad49c665e84711f263a6c9088fc11fc63fdc69e9537201a3cdc84683451ee20aa45fe8d2d269a44e2908ce9b29f215cc87a8805000e4ed47f792110f2e34b493b5573a9f232f42388f931f361ab48048fab24d238749328f371dfe3fdc846916b1f821ad45fe900d0ae6051c50d90ff1ff2444a890cc77266253b473392bea663312c8c38cbd08e23e4c6e792fd268e4c6c89485d315be4cc48908fcb18ee3f4c7ff957315be373c97e912922423f2c7e9944d18ee32f42388f931f361ab48048f7d24e23bc42c38c4b275e4b9479386d51ed24aac60990df235253b45fa88110ee631c43b58fcd0b6155ce92b94f92ae63b749749397219e3f042358ff7286e53b469f9511081e3bbc7289095161e31e2ab9c5871dda161c6e792fd225244847e58fd31c922b7c7ff944d266232f42388f931f361ab48048f7d24e24d1c98d92e71f8e34ec7b88f371e9a3fdc8b58fc1201a051cac58e1324ae1ae42b9908d2ae655c45be54f99b9e4bf48948335056640aaab9d3471b9e172487f8fb701d2491cabe5121a6624f848d28cbd08e23e4c7cd86ad20123df493891212ae627bc59192aaaae74484728957324e2161c625928b1f0a4a3477693471b9e4c6c97e912927de495c75b8cbd08e23e4c7cd86ad20123df495592e71f8e34ec2708f71196e3cdc7a68ff71d2a3f045a385731afe3dd469a8dbea663373c97e8cbd08e23e4c7cd86ad20123df49388ef10b0e312c72e9129275e4b942e9905327063e1472a8f311c9227bc69f92ab231a3bbc71692d31cc22f647214f759b9e4bf4894935b1bf652dc8155121aae632f42388f931f361ab48048f7d24e2161c77692ab1f8e34ec7b88fab01b63cdc7a68e931a5e3d1c7fb8f571f820db4a15508389ba42327c2cdcf25fa44a42e99053270652e2ab9ccbd08e23e4c7cd86ad20123df49388ef11bbe161c7a08eb7268e373c98d93c924ae4bf48948e49270649c465e84711f263e6c35690091efa3bb435c935925ce34ec7d5908d1d3634bc7a382a9115e55ca938c58724e22b747a05271a4e2312c7c28c031bbd3e1656e8e531b9e4bf489493831fa63f2c9a3931b27de495c7728ee717ee1b1c43a85871cba32f42388f931f361ab48048ffb1dd61be464c8f8516fa387474d8d2f1c3e4ebc6018dcf25fa32f42388f931f361ab48048f7d24ce45945fb8f8527c64d1c98d919123264b0c90e8e2f1ede420c76a905ca10724fca024f859c5a38948c891972586390a938c58715ba48f2913d48b259e489a781d247146d48f66258dcf25fa44a42e99291251e4c7c0978d3f1ddd531e6e792fd25ca2c9415694c69fff312c6e792fd225221ac7d28fd32631544e8de8f0d2a2532ae6e786030ba64bf489492191a7e3bbc7308c7d29ea4334a7650af8ba6373c97e9129243234fc7778e6118fa53d45c7876b235e4334a765219a9ea4864419953529d9486690c94f50952396c65052199cc653b2838c3cb1a5e37ea69cd4f5095234e4a7a88332a6a53b269ccd391c7212a443586df18ee53d483894ed195207b495f8adf1e914da665e84711f263e6c82b9544a3ff53b40f68e6329ea31ec95f88331cb612a465054dba4ea4b1640383fd1eae0db4a9d5517989e545aa9dc2d31a5e39cc6fd92c52a7554d663d953497df3a5c6978d7d07963aa47a3880725760e9c6f6547f997a11c47c9958128f251fa650d12319424392858ceab13a64aea95ecdcf25fa34fc74f8cbd08e23e4c7cd86ad20124d1c98d91290ba631dc23592bd2162340c82986df219e2b7c04c924f23ce495c5f794db1b9e4bf469f85d32252340c8298bef268e4c6c8f3925718ee42c495e8d9123fe373c97e8d3f0ba644a4681905318ee11ac36f90cf0132493c56f872d1a22373c97e8d3f0ba644a4681905318ee11ac36f90cf15be4af465e84711f263e6c356900926d2373c97e8d3f275e31dc23585d32252340c82986df219e1cb465e84711f263e6c35690091efa3bc497291eb15fa479c90c8adf21624f5c8578b1d19563a5c7498ffe99572bf460b93471b9e4c6c92b8cbd08e23e4c7cd86ad20123df49339165275e32ac58e94ed1f6e398c95f840f16fa4f8c91e836103ce3dc48cc95811e9a3adc9e88d2b0ba23c0c82a53699c3a2df46e094eca3ff45ac7fb8d3d210a3d8ca8893d11d22)))) (q (q (q (ReplayFast.packedGroup 6 0x499c8b2943727c649548e98dcf286e45ac9d78ef125fa32f42388f931f361ab48048f7d24ce45949f18b7d1ffe3f2c8d293e1266244a42e9857318f24f846be930b0a3e40ba985d3e116fa35f4751930b168e3bc465e84711f263e6c35690091efa499c3388c1d1e76387263cceef18fa31e450f90f51c3a20147a8942aa4ab05847e0541ba86e45ac65e84711daa20747e78e23297d321e8d293e1268e373c87a88051ea2453c5988fb6a3a74ebc7788cbd08e23e4c7cd86ad20123df4933916527c62df474d8a1f1c394c2e9b5832525453bc665e84711f263e6c35690091efa300c77850cba19631eca7650cb9f0a0e1491185d31b9e4bf48949053268e4c6c92b8fff1f964cc497290cb2616300449b924f249605cc72a933123a632f42388f931f361ab48048f7d24ce45949d78c872836495494c91df1cca24dc92781731caa39746e792fd1c5a38a472192c3163a0ccc87151dfa7c627640f38e2306660d5a92acdcf268e4c6c92b8fff197647fc71e89ef070a49540b991df1caa373c7e593472636495c99891cd2396312c72e92fd275e3dbc7178e63222a2df45fa840f2142276449293fd25862c742ff8dd5008e43244228fcd226616c288ad3471b9e4c6c7b78e631f6e35f497e912927a632f42388f931f361ab48048d3d1c3a45ac7e08d2f05a62d1c6fd867121623f3c5db8e2322294c2e69f8dc723ba4c2c8488e611dae461c6558bf51dae305c1c29087197a11c4a2f8dcf25fa44a49e98cbd08e23e4c8b58fc11f9e51bc5a3846320fe032480688a514364e0478f914ea0ff118c4f78e55266239745a3946f1b9e4bf489493d3268e53b47db840f16624afc1ad907f229e0d6450e8f511fae1a4c87f9149198a36d4919545f9fee34f4a9b92611e6e3dc4a2f8b471fee3cdc7b88c1724c254dc69e93471afe2c8c4929511211a34bc2d48bfd2a51517e7f18fcf1cde24fc1128cdf1eba423469a8bfd28be33028c3c9ef242e39546e78fff1f96312c8c38cbd08e23e4c7cd86ad20123df49339165275e2df4a1b93e322d60d847e7912d266253d4a9a94eca25b3f048968dcf25fa44a49e98b4708c650ac7a886932222452476c81e71d6e4662896ce1d1bfe0d6ca7650cb9f0a174c6e792fd2252414c9a3931b24ae3ffc7e59331239e474476093af25ca476460a90cb1c7a47fc8968c1f126e493c0b98e55266253b41ad8d10983f307c7238ea91b523dbc9528bf7242e389456e9192a54b2df49528bb71ab2389c8954c1fa25a373c7ff8fcb1c7a485c28f8c1ea197373c97e912925ca34fc8ee86f9261544865fe8cdb1bf13c066f68f00a29f453c68f9150a41350ac7c89002a0ff2d1c90b81731b9e4bf489493d3197a11c47c98f9b0d5a402470e942b1ea21a4c88891491d6e3b649fe91990bfe4b0aa0dce552662312c8c38e5d1b9e4bf465e84711f263e6c35690091efa499c8b293af186253b41ad8e631bfe506c5ec93e2a22b473c8e8901b225717549399158983b35f46e792fd22524f4c8388c1c983f35f46e792fd22524f4c95d8671183e44ac60ecd2f1eb5307e5fb8cbd08e23e4c7cd86ad201238747d58b7d1c4a4d648c9512da25a398ca76512d9b9e4bf48948fff1f964f4c71e8d7d1dae225c7608c1523fe4a9465a8cb7225a2df47168c1f183a04bc49b924f070a421c91181731caa4cc472e8cbd08e23e4c721941b25863b7458e90e31daa44546e792fd22524f4c65e8471268e41fc7558fcf1f6e45ac7f18ff7280e544288ad2bb105a19c4ab18edf236e3b6488a91490ad22d1c4188fc11fc64034a799208a25724fc838512d982a32f42388c9319f644b48b552a59afa373c97e912927a632f42388f931a7a45ac7e08fcf28de2d1c23190b11d5619444168671254a44446fd90111a6a44aa7c2c5d31b9e4bf489490531caa4cc462593af25ca3e14798929113de47748ec8c7d1cc230748eb4fffa662312c6e792fd197a11c47c98f9b0d5a40247be9129275e4b942e98c771ffe1af492992232242312c8c38cbd08e23e4c7cd86ad20123df49339165275e432c90d8fff0d7a488c7768fff0d7a488c5e4923d275e4cc497291d91c4a38b472e90cb0e5a373c97e8e492586476c65e84711f263e6c35690091ca23eac9ac51db9f66476c8ee8e6729d9486e5be95531c3a486c9f15121a0a63e1479889ef23ba39848d786f91de2476291ed331275e4b9491e50cb9ffe1af49119331275e4b948658b7d179248f47ff86bd21962df45e4922326624ebc9728eed15ba476291ed413247a4762865cfff0d7a488c63b9331189639748658e2d17ea428489081b5288e55c490f51219a7a45ac9cb8cbd08e23e4ca3b80db1f81432e69e916b272e31dc9988c4b1b9e4bf465e84711f2644a42e990cb28ee3f047d291211a7a32f42388f93266231dc8b59397219651dc7e08fa51ffe1af49118c4b1b9e4bf47cd86ad20123df48949221197a11c47c98f9b0d5a40247be955326624ebc97286f91dda4762910d1d71c72488470a89ef15ba4aaa890ceef1ca6340aab8c659251d3ffe63b93311896373c97e8cbd08e23e4c7cd86ad20123df4933916522524ebc2e98fff2ae23ffca268c771896373c97e8cbd08e23e4c7cd86ad201244a42e991211c7a04bc235903d219e43848298edd29e23b340da94f91d4649c47d592691c3a) (ReplayFast.packedGroup 6 0x3abc87f54499c3a51246958d71250e43f46de9374a76b32f42388f9328fe56049da9268a3ab32f42388f9323a94d0e2b9881d268547666e792fd25ca47747d294ed03da4cf28e6cdcf25fa4b948e685d9085a47728e6cc4f18ee373c97e91290ba647343b58eef23b23e9495e8e39252a53b28eccc4f0daa47349728dcf25fa1dac8ee93af1de22c948ec846b18ee3da4396872124a62bf48da8ee30682174c8948eef0ade4cc465e84711f2604648778ed501462e2c8298ea31412479c76e94f1247244747f18fcf1c224cdcab6958128f242147b89269223e3f027f1d16b1fc63fdc69e93b52a21472e7788cbd08e23e4c7cd86ad20123df49339165275e13842b593e2a91734c435a8e6f19b6035c95a8bbb29b1473677892e5239a1b5463b8dcf25fa522c8ee8f6929fe1cb28e6d4ed0daa31dc9728dcf25fa522c8ee8f6924a60d0435e85d322523bbc8e691cb189e3bc49d790d30e4223448ec8fcd17ee16c48548c711c6e4af2a45cc7723ae399ca7651d5a5d24e5c7dacfc124d23fdc79b5515a1aa309487554c79a6241529c1d0f51b564472998cdcf25fa44a49728c4b26624e0c9f794c7070a488ca8a8fb527064cc477893af25ca47549118fb51b9e4bf4894938327de4cc4972948b27060ca44f78c1701663ed47c293e1234a373c97e912927de32f42388f931f361ab48048f7d1c7a4d043908d7d1daa434c85d8ecd236e4e0c7668f851c7a325c9f091a51db6373c65e8471268e3b7c8a78fb70ce2287413094d71fae3e5c78c91f920d615146b68c9f0a4a126c1d38ecb24c243f4a2b51b7a36e3b8c83588050c1a3d44a6b8dfb1a6a126c77a548ba3ba522c73394eca3ab47645fb82ad1c3e4752a8ad2531f9631dc36a8f6921be4774a768c6f2a29531e6e792fd22524e0c9f793311de24ebc9728f27298e47627dacf8527c246946e792fd22524e0c9f78edb26623b047788cbd08e23e4c7cd86ad20123df49d792e50ba63b5c3b58957164a3bbc8ee91d91afa3a8c7da94d7025e1c8460b8f27065234342a386710c1a05cc1c28ed521ea41ac8438e8123a63b8c5fa90c71eba3b7c8a68d1d1a6a43c494f8ef49f0b373c97e912927064fbc9988ef1275e4b942e990531f0a39547ff91d90652492c9c193af1de24cc49728fff23b20ca46e792fd22524fbc7c281730ba6414c65e84711f263e6c35690091efa499c8b293e306c2079c05195091a1a34fc8ee895728d149566e792fd22524b9492a524ba44602cc49b924b1b9e4bf471080a306ae3434614895721d1495669f946923b93ffe9c1933117ee2c941568e1f23a94e0e77893471b9e4c6c97e912924ae4e0c6e792fd22523f4c7ff53839f964e0c9a38dcf2636495ca7c925517ee4cc465e84711f263e6c35692fd2252174c8d290c9281e38945918add23aa3b5c37c8c791dde20b4338896f0c1a363c6be8ea320d643d4ab18d671d2a3a6c06d900f284a49a43368f37229251647fb5383a706432a63ccdcf25fa44a42e98ed70df2535c777540fa6624d1c6e7931b24ae4954864943723a645ac8d294f917ee32f42388dcf25fa44a42e98add1c3e503c8ea8fcf0df23a9c77790f51afa42c430650c9997a11c440e90c9103a15cc65e847115ba036ca079342a19350dc8b58add281e3f3a92ad3471b9e4c6c92b93311de24bf465e9129275e4b948ec9255270643249d78ef1197a11c47c98f9b0d5a40247be926722ca249440b93e2a193432463c80db2a1d31e68648c171b9e4bf489493831fa63f2c8d28ee7197a11c47c98f9b0d5a40247be85d318f243246e792fd22524e0c7e98fcb1dce32548158b23182e46949988c4726163a6ca5b8e9b22d6477c49f8c86a96f54dc84684dd296d4c2e9858f74988f32f42388f931f361ab48048f7d24c23bd489a916b115e3a6c8ef8c8698f33bbc6be8ea3164631e48d28c171d364c2c7ba4c79a1ea20143068f51205e0c9477a9135115e307292acef1268e373c98d9257219649544928c7924aa373c7ff8fcb275e3bc499892e523b2305c65e950f188e2c8c98590831d3634bc8d28cbd08e23e4c6e792fd2252174c8b58fc1168e51dc9ad8c7d1ddd420ea9b908324c1311e65e93af1de24cc497291d918f2373c7ff8fcb2a1e49548d293e1188e3a6c7ba4c479b9e3ffc7e591a527c24cc465e84711f263e6c3569009296e423477f953724ca2c8c8b58fc11f562d1c6978c46a193305c6e792fd22524e0c7e98fcb1dce27bc99891cf23a23bc465e84711f263e6c35690091efa499c8b2934726364ebc9728b7d286e4f8c8e9916b06c23bb44ec8a1f03ce05cc70e90c91a5e3b646528dc723ba5014a1b8b7d197a11c47c98f9b0d5a40247be926722ca33b4675936b29a640a4349836d25b622bc26e942b2226506c7e054059dea22bca02933123a232f4a0d950ea80b321ca028ea71ede3f3c5db8e231f1d477e8e791d1197a11c46e792fd2252174c7538ea31f9e3bbc94cc0111c523e3a985ccbd08e23e4c7cd86ad201244d47d584dd185d3dd665e84711f263e6c356900916463eac9328eff211a3abc691550f88e23b542b9881d12ba3f8c7e78e111c46268c7298eed13b2543aa5bd1a527c2373c97e9129268e34d4457935b1f6e40ac59894b7229d311ea3b8c471ee931e606d9255a75e3bc465e84711f263e6c35690091efa)) (q (ReplayFast.packedGroup 6 0x4bf49a3931b2252174c77791e309ca39a47a587cb26be477a7a5d0531e96373c97e912920564cc477892b123aa4ac465e84711f263f0451e8cbd08e23e4c9588fc125d215cc8b594f91b9e4bf4894902b239a2b7c6278c7726623e6c3568fdd197a11c47c992b11f824ba42b994f91b9e4bf4894902b268e3f0c6e792fd225240ac50d92e90ae653e49a38805248e3efc51b93751f6e282c87e4fc3a0d6193c7db4fdda01a27cc4108f6729e248e47ee8007248e3bec80a8a3720863f0c89a888f11a64d7494051d5a10a377c74c94f923aa472a7a5d257085a477c8d68f4b29da47845638c711c463e3a7eed4f9268e373c784906aa563174c6e792fd22523bbc8f18e6909ca31dc7d28ab329da4ac486691e10e2e388c7ee51e38ba6373c97e91291dde40ac8e68adf189e31dc65e8471268e4c6c9d791e31dce10b464c8c9d0f96495c82991e71dce32f423893471b9e3b747d2934323b232f42388fa526864cc4a7892391dba3e4c7cd86ad2012201477d8fbf239645ac7e08fcf147a3f0c18b8cc71c39479e8f3886b1ece2084a768fb703da4b548668b650af61c5c7e685b117ea50dc8e9941b22d63f3c8068ea70c5a286c4b58d631e0645228f3d1cd15be313c63b933123ce3d9c76681b513e655cc7788ddeaae7475491c9573289232f42388f9322d63f047e78ea7242151268e59084a3c7174c6e792fd22523bbc8ef8fa5239a2b7ca2685d31b9e4bf48948eef205614dc63b93311de232f42388f93268e4c6c9d792e51dba4d7c82991e329e2174c6e792fd22524d7c8299239197a11c49a194490ba6373c97e912926be414ca7c94f11dba32f423891cb22d63f3c8068ea714363e349238a37270151268428efb22d63e347538fcea3c7495c36a876b29da3edc7338c710c9e46b47a591e308b63f342d88bf717ea47ac5be94372a2a51fc8b58fc11daa1cdc7e7900d0b9241ac50590651009479e65e847126864cc49a38dcf10423edc32791e7000e491c80a8a3728923bc46ef91d4a89351248b58fcf201a286c9c05449a10a3a648e58f45210a54dca488dbea3cf3bc48358ddf23a947668358f098c9e3eda8efd1cd15be313c63b90df29da399c99b91b117564b52832cfbf20c9472e7fb91caa39b4cc46e792fd268e4c6c89485d3239a495c8ef93d11e123b74a788fa526be414c74c91d927a2363c8f351d9a05647642e98dcf25fa44a49af90531f4a53c476e93d1289147667fb91ca9e133bc46ef8f090ba6373c97e912923b23bbc6c792e523ba503482993472636473492b91df27a24a528e5cd3d2a2234ac7a38fef001a410c7ac888f24c14e36272938ca52b4cf494a4f099b9e4bf48ec85d322523bbca069053268e4c6c8e6925723be4f447638f09239648fa8ecd1d91cce53b28ecd1d918ee475ca7688db257d50366e791d9189e31dc97e91290ba650346e78c4f25fa44a42e992bd1cc231dca7688db257d4af67778e5b257950367f18eef1cb64af27f1ce6123ad477e99885d31b9e4bf489491df20a64d7ca3f8c4f18ee396c95e8eef16fa4d1c6e7931b1cc23f8c6a4940d1edd3f8e6e793471f6d4cde6278c77044a437a8efd331210a45aca3f8b7d197a11c47c98dcf25fa56049a3931b239a495c89494f923be4cdc9989085197a11c47c98fe3236a3f8c6e793472636473492b94f9266232f42388f93210a313c95e8ee31f82395c9da5337a0564cdc9988cbd08e23e4c842911f266220147f7947f16fa32f42388f9328f25604689908d09c248e493493972b35447e7e093b51de2377a99bd337268e373c98d91cd24ae53e42b992e920d6193c7db53379f82138491c9269272e43dc3278fb69df7421465e84711f2646d6a788fa523693f8e6818dcf266251fc5be908522d6477c9a3931b239a495ca7c8cbd08e23e4c7c68ee31f8215cc97490f49f1b53e465e84711f263b747d28f8d21e9340e62793311c8a48e4a788d02a3b34d1c6e7931b239a495c9988cbd08e23e4c97e91290ba63b9c8ec8c971c7a1b7c8298ea31fc63b74a788fa52472479cac0908524d23f042b98efb21e93f8e2e98dcf25fa44a48ec86df20a638f47738fe31d8e3c248e5923e9fc7476471e8c4f257a174c6e792fd22521b7c8298c971dce4d1c98d91cd24ae4cc465e84711f26395c94a933d236a42128f3d33124723a8c65e84711f264cf487a85731f823fdca1b8d3d2a6e54444928d2b1e8e42347f7800d29213c267638c4f257a39149988ef1197a11c47c98f9b0d5a40247be926722ca4ebc784816127c53b8e7638c4f257a39149988cbd08e23e4ca3f958116fa13847849268a36b4ed47e05295a3aa38f462792bd1c8a3a8c9988cbd08e23e4c87a85731f8248fc7849436a67b4cc465e84711f26373c003860d202a549cab3888f124649849188efb1f81549e68f9526a3b33b9c9a38dcf2636473492b9331197a11c47c992fd22524b942e98dc723ba32743e5905323b253b47db864f267a4d1c6e78fb70c9e53b48e791d11dba53c46389449247232f42388ff7286e34f484295111a563d1c7f78e21100a3f749a1906aa67b4cf4761840f176e50dc9a18fc125d241ac4028fbf147a3abc8815449a4724d1c6e78fb70c9e32f42388f931f361ab48048fc10ae628f48358805000e491c7f78fbf202a28dc9da9449147a4d1c6e78fb706b2) (ReplayFast.packedGroup 6 0x373c6f4539da73a174c6e792fd2252414c8ff8eef255a2df48e791cd1f964d1c98d93ed24ae4f4c8158cbd08e23e4c06d91d10ba6373c97e912920a647fc77792ad16fa473c8e68fcb268e4c6c9f6925727a632f42388f93216e45ac7e78fc1168e118c9048fb6a16f4e746e792fd225247347e593472636174c82991ff1dde4fb492b93d320564cc48428e971bd2472a8e8d2691e6e3fdc8b58fc11f9e2d1c231946f268e373c7db8b3106b2453c50e8eaf25333f5c87f4fa9810e3ea26eac8fb0bfe37529cec5d31b9e4bf4894905323fe3bbc63e92ad16fa4e746e094eca39f473c8e89298a7db31f49f652ad8ba6373c97e912920a647fc8e68fcb266251fc9568dcf25fa44a48158e9721b234cc9a38dcf1f6e2cc41698d7f229a0db47ab8eaf24ed4ab665e8471268e373c98d8f931f361ab497e90091c3a32ec7b785d3225247fc777939d18fa468c0bd93af1de23df493391651b82287c9f151a3a73a39646248c310ba6373c97e912923fe3bbc7308c7d1cbe3bc465e84711f263e6c35690091efa499c8b293af1c9637fc9f18bd917b6433495691a29e33066c6fd52079b9e47347e5933128fe43646998d371a7a45ac97e8cbd08e23e4c7cd86ad20123df48949287280636f46dd89631d6e45341b68261240e534c9ca8f192842066c66e832b211a42dc79f94f3201947fe6e792fd197a11c47c98d3f23fe53c49ce94db1f82373c9a38fb729e24e74a6d916b28d62de476e91cd1f9635f46c88e9f266232f42388f9325fa4c6c8948ddf197a11c4a78939d268e373c7db8edd239a3f2c7c98f9b0d5a40249188dcf239a3f2c86c8d3329e23b7474b92c51d5e49da918ce1d1f562df49328eff1d5e48c4492908c9bbf51fcac094791ee249a47398d2f0b5225c47a7954b100e4b149e992571bbe30748468f2d212605dc95b91c2a463373c6998501289e0db4789956102ba035c91852c59afa3a7c96254dba6623fdc84293dd29b5340e4b88f4e9abf028c871546ba9e24e7476e8dcf25fa34fc8ff91cd1f9636449988cbd08e23e4c9a3931b23a251ac92b8d5f29b645ac7e08d03268e373c98d91cd1f9653c46af92fd1a7e47fc65e84711f264e74a6d8fc121b23fa48b5946b24ae474476e92951f9e388ca444d03a8fe5604a3c8b7d24d2435c6978f471f9e3d5c7db83592a9a377c8464fe998e23fa47b74d5f9b9e4bf469f9347263651ac92b91d129e24e7476e91ff239a3f2c65e84711f263e6c35690091abe436474b92691c3a3cdc5be8ff721ae45ac7e092951f9d357e6e792fd1a7e4d1c98d946b24ae4744a78939d1dba47fc8e68fcb266232f42388f9328fe5604a3c908516fa49a48b58fc121ae3f3c6ef908d0a0216a46978d7d1b22363c9a3938b1e9e0ff47ab91fb06da55347b68359028e49fa9c5ccc9218551aea78939d1dba373c97e8d3f23fe47347e59331197a11c47c9946b1cfe4e2c65e84711f263e6c35690091a663a5c9348e1d1f563cdc5be92651fee3bfc7e08b47289e3abc492836d211a3c4c6af538ba8fe5604a3c908527163f02a35cdcf25fa44a48e68fcb27a653c49ce8edd1a7e47fc6be8cbd08e23e4ca6d8fc1168e51aca27836d1eae40546814d5f83b25582a78d4f118f653b2a78cdcf25fa34fc8ff91cd1f9632f42388f9329e243646af943722d63f04a3792711f9e4a567558d7d02fa1c9c94a5271a4e24d1c6e7931b1cca32ec7b78bb7257d357e9388dc129d94a56a278f51254553c6938933128fe2df46e094eca7172df47b88d7d1d3e2d1c591892524d242346978bfd212549c66e792fd1a7e4d1c98d883324e24e2c92b4ddfa66251fc4928b7c983b373c8e68fcb197a11c42808077211a403470b94f2a717396c9c594eca9b7373c8e68fcb1afa3a7c99893471fee34f48428d3321b2536a938cdcf239a3f2c6be8e9f26624bf4894934727a649c47fb8d3d210a34cc60e94db1de2377aa6dd5111f6e25c416994da983b3fdc79b9331210a3bc474b8ddf24d149c64198dcf25fa34fc8ff8ef1197a11c47c9916b1f8249c46ef8c1ca4e3373c8e68fcb25fa34fc8ff8cbd08e23e4c7e08b4728de44a49e98d7d24e251aca27836d1eae40546814c1d9d06373c8e68fcb168e51bc97e912927a635f49988cbd08e23e4c60e8e451b9e4bf489493d31afa34fc65e8471289e19c48588fcf066639946504c1dab0249a460e86710a3e4aea681cd331b9e4bf48949403111e248c9188eaf24ed51ae6e791cd1f964cc465e84711f2651fcac092691a5e51aa938cef11bbd478e5a38f511f7e558c6b490fea39b373c97e91290ba631dc8e68adf23c634fc9388dcf25fa478c69f846b239a2b7c6278c771de232f42388f93268e4c6c7518d0329e242cc86786d510d63b9c92b92951f82357c2b990f51bbe363c998933d27694a569a38dcf26364bf48f18d3f18ee473456f94f121661b5492b846b189e433c773886b1b1e4cc477890851bbe4a52938d05326be545aa78d1e31a063a8c6e792fd1a7e4cc49a3931b1dba53c49388ee70bb2495c77d8f8d1fee50dc69e90852a6e54446958f471fde0034a488925211949c67d294f11dba478c6818ea31b9e4bf469f846b239a2b7c6278c77268e4c6ca2690e12ade3b340da92571df63e347fb92712a213beea7c8fa529e2478c6c79331267a3bea8f1cc771b9e))) (q (q (ReplayFast.packedGroup 6 0x544281ac92521193c0662e8c52a3a331b47c08c8d19121cdc36093a0a3fb319c6ad87a529222ec41f68f9720d643d409c8901069647f28b4ce731a6234dc9759061100e3c8c52e92b722f143567fb8f371ee22f547a2947d265237dc9708e2d18ce53b481b8fc718ba314c72b8e4d2a223d8c0dc90d522d2523286acff728fa3cdc7b88c1925c1489e63394ed1c8a3a646298e5d210946b675293b2a16f319c6ad8dc5276235247b751cb9d3a33746bf95771e59468e8e68b4f1dd94e767fe9248a10f35cc7db4cffa39a2d3c6258e5315ba463c64e92909e433a5409c90f699a733cc6788e6c99af335c66991c2a37332f414694211dea0ccc72d8e23124a41749935533996a32dc8ba544f9f2611c4a27947aa40f4d847b08dc91e6e499482b8eff1e72036c7bd544f9f2611c44ae8c6b1a7a513c7c984711daa257415b85b91f8a481c6ab8f811c124924a99937aa89f3e4c2388d5718ce3b544ae82b71f8a3e0470492491ffa35448208fbd273616e42988cbd1e722edc9919215289e3e4c2388ed512ba0adca998fc4a89f4dec7798d5718ce3bdc6be94df0d5a40249cd8e6b18d632f41ff8307169e396c7118ca1279a3b741ad8ed71ab224fca27836d0ce23d447ab91b91e424aec3498ea11d06451c48f8d1d19fe4ea475792771f55513ea2790871bf554ce6ab8f811c1249247fe8d51208213945db8e232799481e6ab8c671f0238249248ffd1aa241047de939b18d632f45a78db723e23bcca6f94a31a7a3b741ad8f390d5a402419592ad1a66421e697926920763cdc7989056a55b24fc6be8e9f1bf63d6c1b68e8b2729355e6ab8d53272751ec6d9ccad1f6d36dea3d8db71aa632b46d94db7a8f6319c65e8f81242a38248208dc3176e4c8a704ce231c1154ee754851f257534f665e947b18ce4fd49cd92931ffa44a497c9248978b2f149328eff1ef556565be8cf319e25652a1bd26517fa309a815d2491fca4dec77954038b9a17647a44fb98dce1f3c94993b322523edc6c98d9923e24eac7dc54dba01247340bf8f711f56392c7a64f41a39a2d3c7a05331997a11c47c98f9b0d5a49448048f7d1fde3d1c9b58e6d19e650828ffcea31b1e1aec1db94d724fe18346b390f6a39b373c8e68fcb23fe4f848d29331197a11c47c98f9b268e536ca3f9057280640aca1b933129b651fc5918b7ca86f48e4a888f47258a3edaa01d33129b651fc5be8dcf197a11c47c99479239a3f2c69a8925211940ae6e792fd225240ac99894db28fe32f42388f931f36415c8e68fcb23fe4f848d29347280650dc69e953b2662536ca3f8b2316f954eea888f47100e0ff47f7880521ee3a1c7db8d7f2a7534f699894db28fe2df48ff8b232471500e99894db28fe2df48ff9403164648e2a01c36d1eae4cc4a6d947f16fa373c65e84711f263e6c82b91cd1f9647fc8d28f4716465442a6dd4db22d6373c8e68fcb23fe4f848d292fd197a11c49a3931b2252174c69b8d331d32500c8ff8e991b9e47347e58d3327c246949a3800d17623d447cb8d3d1afa3a8c8a690f71ace3eda69ed1ff001a3d446e791cd1f9634cc9f091a5268e4bf4894902b1f6e2cc46bf914ca8074a1ca018d0b1a7a40ac7778db71b7635fc8a6836d0ce228747a893931f2e4ab487b8ed51c8e3a2c7538ea523863f3c7b78cd319be13947118bb719f6406c65b8717210e481a69ed1ff1d32373c8e68fcb27c246947518d3d1b9e4d1c7db91ff1d4647347e58d7d1b1e34cc9f091a51ace45347a88cb89a7b43dc402860d1ea2535c35d944ea86f373c8ff93470c9e3edaa6dcdcf25fa44a42e994db164650daa6dd4db1dde373c97e9129192a40ac6e792fd1fee3cdc7b891ff2662421474c91cd1f9634cca1b95371a7a46948948b23124a54448468f471fde0034a01953318f94ab68ff8e991b9e47347e58d3327c2469497e9129001a201494390f520d63a8c6db902a98fb035c99651ff9b9e47347e5933125fa4d1c98d91290ba6414c8ff902b1dde31f473092ad16fa4e7429b91a323964e7443a8833255a2df471685d31b9e4bf4894905323fe3bbc7308c7d1cbe3bc472d8e21216e1dac5c780a3236246b487192271c8653fc3928356a16f373c9a3931b216e495a8e5cff7210a34cc86c951127da3a5c7a391cb1eae495c1b6876b171e43548d78ecd23a253b285bcdcf239a3f2c95685d325fa44a482991ff1dde2df49ce8537216e3c048159035066612a47578f90a06b373c97e9129239a3f2c9e985d320a647fc77792ad16fa4e7429b90b72056036c7578f9109ca32f42388f930ba6373c97e912920a64ab45be939d01b63f047108e5b124a47347e591ff1dde14dc85b91a310ea2fd47168e611cbe3bc49d792e520362b1c81a921d28024b2a780d16b16fa32f42388f93268e373c98d8ec30c0600442078fc11f9e3dbca3784631af63ab47805401a8023adc1ab91970bfe4632a00cdcf239a3f2ca379331197a11c47c98f9b0d5a40246bf8d23211a3bfca3c940124c93e4665e84711f263f04a378dcf25fa44a49e9916b268e3f3c2318fb716620d648a78f9121fd42de65e84711f264d1c6e7931b1d9a435492b8b4701b63f0286ace6118fa3bc43b58b8f014646b4a7f90d4a3a34d1c6e7840f1f6e43345988edd229d468e9ce817b0ba6373c97e912920a6468ca7653eda68e) (ReplayFast.packedGroup 6 0x4432661d0d5198638449c481bd26ea44147e05243a766490c633947b199a334488389771c21490e9218dbd1b06435492d93752711490e633947b224a284c4bb8e10a1cf319ca3d847122d6439c7e75185a30a413e24d8f0aa2172b649c295132766284c264807d224a36f48854e7b9d7240d48b58c6728f611c46368f81191a322473d8ea71d463a947e78eef27663bcc480807d21ce3b548358007240a413c8938dbb199e490a873cb7d18ce53b41838c8318fe004480f546ba81654c481a916b18da319ca3d847129da0c1c6ad8c8318fe2014a358ea71d463f3c8c0813920d63b5480f831b21cd51ae402940b2a6230dc81a916b18da319ca3d847129da0c1c6ad8c8318fe43d487b8f211daa24048c093b31b024a8c76b80931ed7439c7e755319d722df4716903518ce51ec2388f93244e46347e092df153654c2a05cc371d3a3ae46338e9923a2502c73992271a564f744038fef001a20147ac928719fa223c70d8f6b1d722df481a916b18ce51ec2388ea721aa3f3a7b5d0f722f6168c718540ba3a23a6461b8eb916fa3e74a058eb916462df2a05cfab24ca3bfca0582171e2e531c492908ca8173ae481a8f9d1f56499477f8b7d18ce51ec2388f9319be036c4928fc1211a163c06b8d311981531e06b94c6a35b19fc87a4c379d722df47168c6728f611c47c98f9d265a54cc96f8f711fde56049ee8b231f554f7674c92271a563d1a75ccc251d724f747168c6728f611c47c98f9b0d5a3e74a768c3725be46b462e8c1518a6395ca058f6b244e3abca354f6bab0251e49e751ada7ba38b496f8c371d2a40d48b58c6d1f3a3df4633947b08e23e4c6ad8d3b182e036c7e0918d261e474490e91ad100a18349b589251dea34c4a4892871c3629dc86a91c91f9e3a8c7b54eb9a7ba38b4633947b08e23e4c7cd86ad1f3a3df4a768789190a32047b88f4d1c9a314c62e8d3b0bfe426c47d8dc8984b499477f9333a8724cca7b5c7271e1546b68c68e9521ea55f48d6521d9d2a2ec480a8f9724394b7e63394ed1cba394c629530f98ce51ec2388f931f36415ca3c9439261d51ae74a91d11a5651aa61bd3dd206a45ac633947b08e23e4ca768307190631fc76a8c3701b64f7261bcfc10cfe3f3c5ed901e9b5f3b5481a916b18ce51ec2388f9329da0c1c6418c7f103a15cc7e78daf1f814f767ce8f7d2aa640d48b5926722ca319ca3d84711f263e6c35694ed0e22320464193dd271230dc69d8c0b27c6079c5e28f7125be3d347b58eb713b2309431895811d723b544ae8fa71c213ae6633947b08e23e4c7cd86ad1f3a3ae48e88e95244e3d648fe800d26d6377a75cca1f1c393dae7ce8f7d2aa6499c8b28c371a76302c9f18bc51ee2319ca3d84711f263e6c35692df1e9a4f749c490351ed6394c72b95811c3a474469592271d2a319ca3d84711f263abc0b092771f8215cc79f4f6b98da3e747be955324ce459461b8d3b18164f8c5e28f7118ce51ec2388f931f361ab496f8f4d1d2a4f749c4903529da0a346ad905d1daa3abc50f81611c3a3f049138f6aa5bf079c63394ed0f1232146408e4d21f130de9ee93891f3a3df4aa9903522d6499c8b28c6728f611c47c98f9b0d5a53b45a78789051a32146408c5d180a4f8c5e28f71186e4f749c491d11d323e747be955324ce459460293e3178a3dc460a8c6728f611c47c98f9b0d5a53b43c48c851902287c40b940b25be377c9139491001a3fbc93a8eb920f63d347268c1c986f5004ac08e5315ba314c82e8c371daa4a447738be1244e3a6c60a8c6728f611c4a7688171bbe34b479f92750ba24ecc5fd91e51f9d2f867a683eb21f32f8487c507b9fde49d469b85d1290a41ec9d94ddf9f3a3df493391652b2a3bd29eecf9d1efa319ca7693dd18ce51ec238903522d63e747be8ddf02423f3c7c98ae71f8253c476d955324ce459460593e3178a3fa474c8e9b28013fa67b88c1718023a9c633947b08e23e4c7ce94ed169e3fa48c68f9d1efa554c9338c6728f611c47c98f9b0d5a474487a8805000e3fbc9b59015241648c479d91349fd356047768dc8a7bb3f9c9554c1d87d643e2918cd2b1eb249dc3cb90f29bbf53c47ce8f7d2aa640d4933916518ce51ec2388f931f361ab4a76828d1bbe319c7f394ec9bbf34ec605811927c641740b08bc51c8a394c72b8e4d1f823dc47d5918d1d5e205cac08f4d25be4744a35d2771e7f3fbc7ab8f3ea9e33e747be9553206a319ca768ed31fce4aaa769ced522d63e747be926722ca319ca3d84711f2653b43888c811906302c9f1816103ce3f043d48be31da6384279fc805243950067ce8c6728f611c47c98f711f565004ac052099b4e544a8c6c7cf0dce4eca8cbce1b21aa3f3aa00cc3118ce53b472e8e5118a536fe6df826506e23be290ecc6d18ce356c87a906b1d4604e48c14dd5950a3b0c80f4f918c9e0cd48354f6b9ed6201c7f78f91100a3a8c75291c927660cd4abe4f6ba44e49e42e88a3d1ed64eca7c8cc6d18ce356c4038fef100a43d49c182b32391489e5468b952765435663394ed060e320c63f80110ade456281acc6729da3fdca3e92e11c5a40d48428e5d1ca6314a81acff728fa4b8481a8ff721aa51f49708e2d244e2f547a293291bee3e4479b8f7118024ea406b8cdb18ce53b43c48c8105523d848b48eb9037237547b14f919646)) (q (ReplayFast.packedGroup 6 0x994846553f979e32446368f811c56366c72a8c4518ce51ec2388f931f361ab47ce8f7d29da2d3c0bf953f18da3e047158d9b1caa397463394ed1c5a2f64629553f96fa3b4c7bd92ab1c3a37fc06090b71a6a3724a9f908c992331b47c08e2b1b36395472e8c451f3a3df463394ed169e34bc69690b7024a4a446118c9125ce305460d849f18a638b46ef4c9198ce53b45a78c6d1f0238ac6cd8e55024a308c946929118ee39747ce8f7d136a32445e790bd211a2fc40da849f21c24aac7e3918b1c5a37245018c42a44f319ca3d84711f265604a3c8f711ef6489c7b88b231ef5489e9348d2d124a423287ccc5d206b38946294c2398464a42715ce2b17b240d29e3d265278e4ea2715d0351c6e2fe47698e2b18ce51ec2388f931f361ab45e28f7121f23d325efcc6728f611c47c98f9b0d5a49447ce8f7d26fe46fc6769420a1f3319ca768789190a32045ef90f89da73e747be926722ca319ca3d84711f263cfe9f19443264d308e611928c9c9b215447291c89d73428c6fb4e2b9d2a40d47158bf91f3a3df4933916518ce51ec2388f931f361ab475c8ea71c9a2df470f92ab18164f8c79f8a1f23463b4c70e930f100a001c73992271a5634dc8e88fef202a3a3c9438a5326dd3cfe726903517f23e747be926722ca387c9558c0b27c637245e24ed39c9a40d45fc8f9d1efa499c8b28e1f2556302c9f18b7d1d723a9c7698e9518ce51ec2388f931f361ab450f91a31c3a4c3c91391d121e939365ec90349d73319ca3d84711c42388c5be8fcf22d64c32769d0351da62f645be4ed3a06a2fe47ce8f7d1c42387c69d8ed3261940d6633947b08e23e4c81a916b1d722df47268fef1e7e461470d90d51f9e502c33f80db1f81502e633947b08e240d48b58f3f1c9a3fbc8c28e1b1d722df4716940b182e4f7496f8e0721aa3f3c6368d5b100e36c48e48da71d46201478691bd24da489ca98911d069624047bb92452765381e6338f3f1c9a3fbc8c28e1b07fa40c44038eb928162df47168c1727ba4b7c224926d0372489ca98903522d631b4a3d847129da0c1c6ad8c8318fe44947038a41090236ac1a589011cf2472470893b31b4e3694a898ded1baa3f3a79fce4d07fa40c44038eb928162df47168c1727ba4b7c224926d0372489ca98903522d631b4633947b08e253b41838d5b190631fc79f8eb924da2df4716940b182e4f7496f81b9244e54c461b8fef1d5e49e261bcc8918da3e04646940b1d722df47168c1727ba4b7c5bd8ef31dde3a8c61b8d1f24da489ca98903522d6319ca3d847129da0c1c6418c7f100a4a8c87a8ed70e4e3b547b54c37a8163ae45be8e2d182e4f7496f8b7b24da489c739953118da319c6ad8f47100e3fbc95b91811d3e3a8c6c292bb08ae470a79fcf3f1daa4494145890102724ecc8e48d81257630dc6f64e4d9d7249b45be8e2d2816305c9ee92df0372489ca988eaf24f14b7e633947b08e23e4c7cd94ed25be560482b8f711ec63f1c7268f00a7bb49b4a98940b1d72474469593dd1fde003472bd2871a164152936d40b19d23ae45be8bc91f3a3df4933926d1f563cec7ce926d1f563ae45be8e2d18ce53b462e8e5718a530de76b80851ed549b675c8b7d1c5a502c60b926d23a240d4633947b08e23e4c7cd86ad29da49947e38eff18ba314c72b8e4d24d23d3461b921d231a036c7e0521d9d722df45f9953118da319ca768d5b001a1fdc5d883ed243a39ec7cb8daf21ee3c8470d89012406025c9d98d811856463a61bc6cf1c0a2494846526d98ce51ec2388f9329da50047e38c5d25be314cac08e5724d154c6a058c171d722df47168c6729da391474c8e9b18a6500462e8fc6a8173ae45be940b2a623a6c9365531a81654c475c8b7d1c5a319ca3d84711f2630dc96f94792282496e5be8f471a5a51ae492908c986f30dc633947b08e240d48b58eb9281651ac7f791851c36496c7e78e6f1d4e201440395311d3a2df47c98c6d1ab6036c8a08fc11ce619fc7189383223a46041a59208a283502c75c926d16f9496e86a8b7ca30b31b46338d5b066a0acc8c0546ba8d63ae45be940b24da54c481a916b18ce51ec2388f9318da3e046468c891d4e3a8c7528fcf1dde4ecc77991850c9e3ae45be8c6729da0c1c6418c7f1fde20148358ed50022407a8c2d18520a23f02a35ceb916fa502ca35926d1ce654c461b8e9d18da319c6ad925b100e3fbc8278e3107be20148c08e6f21ea43dc3278daf11d24eccacc9140a4b73ae45be940b24da54c481a916b18ce51ec2388f93230a3f047a395931a3e4ecc38d925b1b5e19fc8cb526d9c5a319ca3d84711f264b7cac08b2324d1461675c80db16f951aea059531206a45ac633947b08e23e4ca76830718da3e046468c89190631fca358e7b230a0d2c48081391c224ecc7798eef1b0249b476193850e363f3c7e081bd203d4616a05953128d639ec61b8c6718da356c87b860d1f2e4614a05953128d639ec87b81f91f62001c902860d186e3ae45be903518ce51ec2388f9321ce442c33f80db1f81442e737910aa1cf502ca98946b1cf63efc75c903521ce3b54a9890f70c1a46f46738c6728f611c481a916b1f9e491c51b81f91f62001c9028eb916fa490c5be916b18ce51ec2388f9300fa36e48b584711f260d642648fc1037a38426dcd2011b7636e48928cc300fa) (ReplayFast.packedGroup 6 0x31b46489203216e539c699815d0a7a33743c1913b21562f3a769d5331ea21e0c5e74cfba11a4cec72d90f8a767323465b8cb51922480c85b8d330a021ad49d9836d1e2633ec0ae9560991b4bf46368c91240642dca738f811c56366c7ce8f7d24ce319ca3d84711f2653b41ff828d190231fcaa99227191a3b4c5e28f711e6e3fdc9778c6d1f3a3df4aa98c8d1da62f1491392fd1922480c85b94e71a6622bc74794b106da2f3c60e8c91240642dc69992fd18da539c1b68bcf178a3e047158d9b1f3a396481a8c491b913076a9f8faaa5df386c977836d1eae4054905901129623adc72d8c1d0146439482e8edd1c3e05847e08f3b24623eaa977cc6d178a3dc479b8ff725fa324490190b729ce34cc633947b08e23e4c7ce93b31f824bbc7d5953f0f062f3a9d9d2fd18da324490190b729ce34cc2808bcf10f6260c9d954b198da3e747be9553191a3b4c97e8c91240642dca738d33202a307482a4c8da44e31b47c08f9d1efa554c7158d9b24ce319ca3d84711f263e6c35695511cb643e49d480db1f82323490190b7244e5544633947b08e23e4c6368f811c56366c72d8f9d01b63f0428092fd1922539c69994ed07fe320463f80a3164643947d58eaf1dba3a5c93b8f33179d32369c48c8d1d1e324490190b71a663a5ca9f8797296249da646cf3b1c394bbe6368f811c56366c72c8c6729da0ffc6408c7f10ee1cd4872520398da3e047158d9b18ce51ec2388f931f361ab47ce8f7d29da05fc90192ef191a2df2977d5531c3a396462a80c11bfe3b4c646cc8d240631b47c08e2b1b363e7472d8b2321f24bba987d30f24c932367578c8d17f2336c6488d311abe4e247478c88991b2fe466d8d5f271232346488d311d1e2eec10b8f1720aa3a0446992b499130e346fc4c8d992231b47c08c8d191212ac9d04bf9a40650047ce908d244e3bfc5be926516463eaa747d40119223e747be888f03b2248c77a5203992234ac74b8d5f271250046368f811c56366c7ce8f7d18ce51ec2388f931ab6480c6af9389192231b47c08e2b1b36319ca3d84711f2607641c68e8f19ba32446958e971a6e0aa4ab0916925da25c49d94e8f9cb63a3c5fc8c911a563a5c6e98797269a53625fccfc12619480e846947d1fee396c7478fc11ba6489c5be95491e8e43e400683fd2676223c90153a18b6e4e82a58c3fd1fde0034901cc911a563a5c6368c671ab63d6482685b72405489e91394011f3a3df46768cf31de9489e633947b08e23e4c7cd86ad280242349288f9d1efa499c8b2938e9abf31b47c08e2b28a2357a987d0f91cb23eaa6afcc6d1f0238ac6cd8c6729da0ffc6408c7f1cb6357aaa8cbd51e8a54dcaa84c5399224bf463694e7285543e67168c6721f253b260ecbc51ee231b47c08e2b1b36396c6488c6728f611c47c98f9b0d5a3e74a768789190a32047488e971e9a3eac4c68c1ca8033e747be94012aa6205c4928ed2a80324945be4c9198ce51ec2388f9319225604a3c8f711ef62f646368f811c56366c72d8c6728f611c47c98c9128f256047b88f7b210a500406d8fc11ba62c8c9344dd3838a00bc9d9540198ce51ec2388f93192256047b894791ef6421406d8fc128023aec6e990b718ce51ec2388f93191a32246368f81192256047b894791ef638b4a768c5318ba3f1c9878f9b20ae489c7158d9b07fe0a346408c7f1d8e52c487290e317f23b9c492924d211a29ac280912f179e04641b683571eae17fcaaf8f6297f33b740e15401964649a26e9cc6728f611c47c98c6d1f023244a3c95811ee23dec71694ed18a642147158d9b07fe320463f8e8f1f822c8c93494b121ca0f1c87154b198da3e047158d9b01464e24633947b08e23e4c64895811ee231749328df1261e52c46e988610e2552c6a3c8f7b1ab616a4492908d286e336c8134e8f98da3e047158d9b18ce53b41ff8c8118fe12a458890e4992331b47c08e2b1b36319ca768b4f1caa32447478c911dfe49947ce94b118963722a58cc911dfe49946368f811c56366c72a94b12a7e40d4a008bf917b23b4aa58d227192252c49c4947d1fee31b47c08e2b1b36395472e8f9d1efa319ca3d84711f2653b45a7828d1dda314c7168b7d2aa62f7c769867119de417425492911f823b9c5a38bce9d1f42dc0928c59252233be7ce8f7d19dd3bb677f926518ce3e747be94ed169e387c9738eed1b9147461b686711eae3d1c5ef54b198da3e047158d9b1caa319ca7683ff190231fc29980a321c5377e7ab84f1220540d67ce8c6729da05fc76e953f1bfe3eaa5e7cd7f1bf532466488f7b179e3b4c9138f9d206a31b47c08e2b1b3639547ce8f7d18ce53b45a7812518b24a446118c1aa06b42dc81a8f7b25c22f3c7698ddf2a7e31b47c08f9d1efa3dc47158d9b1caa319ca3d84711f263e6c35694ed169e0a346e48d7f0f06468c62592ab1c3e2b7482e92911e8212a47738f4d1f8237ec74987972961377e40b908ca06b287c7d54c1b95ba4aaa648ce5d18da3e047158d9b1caa319ca768e2d17b2314a6f6c0871bd954fe16983cb2765489e6368f811c56366c63394ed244e397472a953f244e32447ce8f7d1dfe4994a008e1f25ce468c6e4553faa7e306c716903498372f3c6488c6d1f0238ac6cd8e55188a319ca3d84711f263e6c3568f9d29da05fc5be8ed31c3a37fc06090b71a6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14f4a9c932c98ff355c2388f931f364f3c63f9056aacb36446cb941f185e516c6bf8c931d5e32046ab84711f263e6c5be8bd701b62c8c7e09565182a474470f8fdf20ae5604a3c95111ee242347398d2d0c824cb466e9097002a55dc791925caacb32046ab84711f263e6c35690091efa55946c88d97283e30bca2d90771b22365ca0f8c2f28b634d466e8c931aae11c47c98b7d01b63f040be8b231afe3abc7cd8d531d3a4a7482b95111ce619048e59395068a23741b6927f1ed941de69a8c931aae11c47c98b7d01b63f045918f9b0d5a40247be8df127523dc47d59581234641dc7e48f4d03723c1aab2d08d28f2468c973529d9b22365ca0f8c2f28b634d466e8d7f1d5e4f6c5a78c4b20fa4a747398eb72aee378aa25cd5708e23e4c7398d2d1d3654e499789e928963f02a9cce9d19ba3abc6cb8d91100e3c8ca9c92b72386005467e8a5d2ac1512e76e823528b621aca25507d9aae11c47c98f9b0d5a40248d18c7f16fa2f5c5918e1f1f563f1a649cc9320f931fe6ab84711f263e6c35690091efa468c69d8bf71c3d4e3e6ab84711f263e6c35690091efa554c640926722ca42349c7925119e63ae270fce1f1b22365c9ed8b4f15ba394c6258cff1ff631fa649cd911b2e4f6c5a78ff7210a324ca3e8add1ca6312cab28e1f1ff62fcc67f8c7ea3a336446cb93bd27b554fe6c68d871ce247126f0c79729b155e6abc9102a71f32046ab84711f263e6c35690091efa499c8b2908d1dea4944676938ea0fb3fdc8428f37234641f275fcc8124ca4ea477f8ad92666522c8464c81924a205c79fcd5708e23e4c79f505da02a4dcc82a8eb720b932168b59084a06736446cb93db1a9a103c99153bf98b631dc9df54c198aa31dc6c88d9727b626d436a94c121bd30be61790329f3b419c0a3927ea06736446cb93db136a313c63b8d4d141a398ca6e8bab21bd41de6c88d9727b62d3c83b8e48a983155c6a64dbf9b7e4232617cd971b221b7c3e58c7ea79f51f479b9439279d34866ab84711f263e6c35690091c3940a67f7880521ed3cfe7cd86ad20123df4933916516fa554c79f52db96fa4234aca92511dea4b6c6769028a74f395462b8c9118464e9aa8fd4d320223bd4a8f8c90a88336246c394409a3739cc68d8d211f5632246175441aace1e94a208bb0a89736446cb93db136a31dc62c944b21be328c1198c7ea0ef36446cb941f20ee53029c4cd931b3231fe7798eee99070e9c7854c67a39a2d3c7de8dc31e623bca8a3c563228d34168af92f91a0a4f1a6cdcf9b0d5945be6c78d971ded4fee8e689b527f54d9e7e28f9aa25335fc3c18dfa9e073c0c83552d39f823fda8d4d30f169e397463b8c591ff64a448cd8233259a46a2831d30f2346394c72e9547233e418c721823d25a538267049128a7574eac89451f1a3e244a2810d30f20424d9c2848c64a043365c3ba90210ba645bc7f24d3fa61e34faa0ed30f28395306a609128a62b4c3c98a5473a8e644a294ed29d22515416a829128aa4b44a49879524a5eb4c3c97a541fa83e44a29e9d3d322513f4e7e99128a9c74c3ca715451a8a244a2a86d30f2a19532698794c8a7df4fbc894549fa93e44a29dcd3b922515256a4a9128a9bf4c3ca6f4ef7a61e3bda803d00722513bbe777912898d34c3c6344fbda61e3ef26e3cdc7225138ae98792d2a34f4c3c8d350b7a61e46a2811d30f2045477698791dca5ef4bdc8945053a0a644a26e1d30f1b854ef604b93bca4073a8c6c2851f2545324672a8c5725214d06390934112ae43ba97ec4a9224550c637c94309e0f1e5c3208f0726c550c67309430a44f337c8e1539ba6c23df497352f9a2524be49cd8ffd249151ae5be92651dfe51aa7c0ce731a5645e2636c6b51a625362830c58f20c14f1e9879366a2534c3c3f09128a7673f7c9898d5123915006696903aa7b74f6c987d30f182a50049d993c716462df29d9d30f276600349b58b7d0fee31b47c08f711e6e3fdc8b5922725fa324490190b729ce34cc7158d9b18ce51ec23894ed060e320c63f8cdf25123f3c86b80111c5245649c4901f1dae24fc76a9032a767489c7b88c6728f611c47c98f9b0d5a31b47c08c9127663a447a68e2b1b36500472c92fd240642dca738d331f3a53b43c48c8519024a1475f8de1152e3722913d30f1922035c9138b232801489e5be9226a767500498792fd18da324490190b729ce531c9138b2316f9500698792fd18da324490190b729ce34cca008c6728f611c47c98f9d27663dc47d58f371d2e54fc7fb91d1240642dca9f8c911d2e4c3c6998fef1e8e4daa8e8c00d298e423491391d116fa036c6298fc0a7674c3c67492fd18da324490190b729ce34cca008c6728f611c47c98f9b0d5a53b43c48c851902499481b8eff211a035c9d9909b261e30549e3926528023bfc8468cdb1922035c90190b71a6641bc3c18cc0a1370034a638f59250a3a449348ebf1e9a17fc84d53b398da3e047158e5b1b354c3e6368f811c56366c72d9401261e42349d98cfb1dba32345be8c6d1f0238ac6cd8c6728f611c47c994ed07fe320463f90f921ca4ea47b88f371fee12a47e0530fa40642dc67d953f191a2df46368f811c56366c7ce8f7d1dfe4c3c99d4cfb991a2df463694011f0238ac6cd8f9d1efa33ec64692fd18da324490190b729ce34cc7698c8d25fa) (ReplayFast.packedGroup 6 0x4f8a9fcc58727f24fbc92a53f98b0e05cc8e693af27f1365e6cb8cbd08e23e4c7cd86ad201247346e48c249b2f365c5be8cbd08e23e4c8e680db1f823fdcaa24d97a39a32f42388f931f361ab48048d971dfe37249324d9796fa3c4c6cb91cd02fa35fc65e84711f263e6c3569009211a337469a86b5217e31fc74e8b232a8d365e4928b7caa8f32f42388f931f361ab480491cd207639cc9ca53ef97ea3bc49d792e527de551c57086351b2e389485491930166485caa14d979b2e47ac390853b21a6548c9475547a7de39745fa8e2d239a4ebcaa3928f252214ec71b919d164a46448ca92c11885365e0b9812b2a87434c659928ea33b2fd471691cd1de24ebc97291eb23164b5c8ce54c58936337c82a94c52a861fdaa62cd8519be126ca624d919d321b0482a50af8ba642bc8294d89a3e251ea6c3cd871b1236446cb8d5727b611c45618f931f361ab48048f7d24ce45946408c931a6e354c7728e9928823f7c9c79555253a348475d913516fa324c6a98e991d5e33748b48cc91e6a5234ab2538fa5b642349c78eff2a6e499483b917b01b63eaca4a8fc11ce634aca2d89e9265e201c7f78805223a3b5433f953f182a4b9c08c949eaaab4a746908ebb226a324c6988d531d323abc6cb8ce919b655548b44d219926354c7728d21292a516c77394411fbe53047f38ce9182a4a745be80db192651047ef8d5708e23e4c7cd86ad20123eaca8890371fee45ac7e08d8d02423afc7e74d8da8823f7c08c8c931aa63b94690949528b636446cb93db1586527a7f3d29d16fa2f64a208fdf1aae11c47c98f9b0d5a40246c88d9727b63f9c6498d531dca3484a4a945b1dce5104a608fde9fcf3eac7f393a8a53b4a746498d531a623a6469b8eaf1b1a361c73993cf13d249dc40391c519c254e29e7d3cf1fee354c8e8943928a641f2690cc931a62354c6ab84711f2641dc6909077192634c46a98e99226a41547828b7d01b6324c6988d531d323abc6ab84711f2636246c39055001a2ec47f78f9721ee379c2bc8fc11fee2f5c9758cc919ba44da690d3cf1a423fdc81489e91c3d40a66498d531d323abc6c48d87205249da89acc931a62354c6ab84711f263e6c356815d01ae4984a99907d226a3fbc4f4932ea883324c6a987a51d3234dc7578c811aae11c47c98f9b0d5a402483b917b1a620764a489441001a1fdc40e906f1a3654fc66d8c88a2f741dc6498d531d3232046ab84711f263e6c35690091efa499c8b28d891b0e4b6c846938f01b63bfca9b92651f823eac4f48d2b20524cba794cd3103b2524466e838d1e51354e6498d371d5e32046ab84711f263e6c35690091b2e3644a0f90771aa6499477f908d1a6245ec8198e7f20763cfc66e8c2f1fbe516c0ec8de31afe55da8fdce5b014604641ab5033a2f6324c6408d5324ca3bfc8468d311b22365ca0f90771d5e355c2388f931f361ab4804903b19ba30bca2d8f3f1fbe07646448f0520653cfe6c88d97283e354c5e28f3f01b6355c2388f9322f62f5c7fb8fc122d6324c9ed8307277a435c75f8fcea0672daca48517b9902354c9328eff211a36446cb941f178a3cfc8bd903328b5354e6c88d97283e3dc479b8ff7192641dc6ab84711f263e6c35690091f5634ac74b8d371d5e32047be926722ca365c6a98dc9185e516c6bf917b25b64e3c06d8fc10c8205f47a3880707fa3d5c79192b723f613c41b68f811eda2d847ce517b9afe324c6958e971ce634dc7578d8d1b0e33743c1903f2aee45ec6fc90bf19c2057406b8cd522e9324e6ab84711f263e6c64986ad201244fc77f8dc924c944fe6ab84711f263e6c89f8c930d5a40246e49332a27f2df489f8c931aae11c47c98f9b0d5a4024591903aa27f324c6ab84711f263e6c3569009227e3bfc6e49264a27f36446cb913f283e396c5be80db192632046ab84711f26423496e8d4d1f823fdcaa252dd9926355c2388f931f36415caa24d4d9a5a33747398b7d17b636446cb913f283e324c7578d5708e23e4c7cd86ad2012163c6a68dc925ba34b47578c811b22365c9ed8b4f1fde3d5c791837506da0054a6c8eb7286e51cc8a5942b28b54b767a38f4f1cfa332485f80152aee3f5c3ce92dc9a9b36446cb93db0c82516c9918d4ca27f324c6ab84711f263e6c89f927f192632046ab84711f263e6c356900918a6324c84d8bd32a8a512c7fb4bd396fa355c2388f931f361ab48048b232075426e84d8d5708e23e4c7cd86ad2012324c63f8b7d1e6a2f4c7fb80db1f812f4e6498bd2a1372df46498d5708e23e4c7cd86ad20122c8c81d4c53a11a3bfc6e49264a4ff415caa2513fa53a4f3c7fb938f1d5e36246c38e9b1a5a4744a1c945320fa27a493b8fef1e4604ec4028015223a53642b9913ea53b348483bcb23143e3cfa83ecd5708e23e4c7e0956520f947469e78ff7271e3abc6ab84711f263e6c35692512a72387e7e080db20fb058479f55399a5a3a6c4f48f3524ee33548df880697af2c8ca8855659aae11c47c9926101b63f0263fc53d1b924cb2649cc811aae11c47c98f9b0d5a40247be8d911b2e4eac6498c7f196a32dc5be9565178e2f245eb80db1f8254e48d1907d1c3e4b9c846944b1e6a14f49aa55399926355c2388f9318fe2df406d8fc1164655947578c811f36415cac094792a223dc48468e731a5a3a6c79a89e924ee)) (q (ReplayFast.packedGroup 6 0x4734ac08f60a5cb373c6cb8fcb0ba617642168e1d9a7e3bba911ccbd08e23e4c8e692231c3a488c6e78d971f964b9462a85d31f4a486482992391c7a473462290af197a11c47c98f9b0d5a4024a7f91751b92309270ed5811ec145d69cb8ea3196a32dc99788071fde413c006917526d33d646859286a9ff473465e84711f263e6c356900920753e966e78d971f964b9462a92231f4a32f42388f931f361ab480485d31a7e3bbca7f8e452472414c73093691d2e38745be8cab147e4bf29b4d223239a4da2a7fd223197a11c47c991cd29fe373c6cb8fcb25ca315465e84711f263e6c3569009239a40ec85792e51b8e4b04006906f0ba634fc7778dcf1b2e3f2c62d8c451f4a31dc65e84711f263e6c3569009239a4d1c98d8c271a4e360c52e8f6f03da399c86691af0ed6495c6e49022984f39cc69b92e5001a373c6cb8fcb18b6311465e84711f263e6c3569009239a372481f926519ba309aa7fd5811ec1408e9328c25286e3bfc660908ca583373c6cb8fcb18b6311465e84711f263e6c3569009239a41349438d0b1b924cb493294c7184d4b966e78d971f9621ac7d28c77197a11c47c98f9b0d5a40248e693af25ca437c3968adf2582408c6e78d971f9631dc7d2886b21be53fc91190af197a11c47c98f9b0d5a40249a3931b0ba638f490c8d8520a648e406d925316fa495c70e947f0a3e480c6959397205e4cc43fb8e9727a25244171908ca047408c72f90a116fa372461254ffa75e32f42388f931f361ab48048f7d24ce459477884e10ad64f8a929d25306821cb477893af25ca2b9ca7f8097262153fea7f9341231542866e78d971f9631dc7168bf52141488e6e78d971f9621ac7d28c77239a4b9462c90df0e5a2b7c35e92532446306c91193af239a4b046e78d971f96316472e8c771de24b9471a8dcf1b2e3f2c63b8bf70df2489471f91d69c6b462c6118e391c6a4cfa60dd1a7194e32f42388f931f361ab48048f7d01b6276460d533fa67e475a857cdcf1b2e3f2c4358fa518ee4d1c98d8ef1275e4b942e98ee7215e495ca7c90531a7234fc777925518b2395486f8adf0d7a494c7f192230df2308c8c55255997a11c49a38dcf263642bc92b93d11f2656048e68f60a15f3b9c6e78d971f9621ac7d28c77197a11c47c985d3215e38f490c8e9f1b0a414cab692552732437c9df8c351872311462c908b28f251fc7399397211a4cbc66e92a0a15f3b9c6e78d971f9621ac7d28c77197a11c47c98f9b0d5a40247be926722ca473477893af0ba634fc7778e5f0ed642bcab691e91b9e365c7e58fa518ee32f42388f931f361ab48048f7d24ce459477893af18aa4e6456f809923ae427471c8dff09c24f8a8f4d1e9188a437c6e48f610e5a1af49298bc52b024b04911834127c6504479551e9a15e1dac72f8dcf1b2e3f2c4358c77197a11c47c98f9b239a4d1c98d93af23d21cb456f86bd24a64b049c691d724460d0471c8e3f1cce3dbc7bd8dcf1b2e3f2c77893af25ca375ca0891ea9ef7360c82b8dcf1b2e3f2c63b8cbd08e251f479b95111ee230947bd950b17ea021c8508fcf18b232128f4cdcf1b2e3f2c4358fa518ee32f42388f931f36473486f8c5920ae551292accbd08e23e4c8e68ef1275e4b9439686bd2446495459291eb23d2373c6cb8fcb239a31641948ca6a3d356047b052559b9e365c7e58cbd08e23e4c8e6925518b256047b05255a4a60d0435e92231b9e365c7e5886b197a11c47c98f9b0d5a40247be91cd24aa4ebc8e6872d25822b7c6e78d971f9631dc65e84711f2638b45fa90a11cba56047b0525596fa51fc6539411055a34ea845cdcf1b2e3f2c4358fa518ee32f42388f931f361ab480491cd275e38749348b7d2b0238b45fa8c5921be1cb48458adea15f373c85781ed2181365e65e84711f263e6c3569009239a4d1c6e7931b0ba635fc6cb836d24aa47a49e992572a8e4f8482993f921b2469490c8f6d1b5a371a86cccbd08e23e4c7cd86ad20123df493391651de24ebc86c8cbd08e23e4c7cd86ad201247346e450d9978a4f8c9fc954721b24f849a38dcf26364f4c92b8cbd08e23e4c7cd86ad2012473492a91e91b2e2c9c1b68d7f24ca309477f94f51fee415c7e0946f1eda40ec6d68e730b52371c9ed8f791c2e423466e909327163adc7a793ef186a4a82a7ad1cd2a89385e70b8c5727dd4fe62e9954727c2414c86c8ee7268e373c98d93d324ae32f42388f9302fa1e0c9fc878302fa174caa393e120a6436477393471b9e4c6c9e99257197a11c47c98f9b0d5a40247be926722ca3fdc82b8fc1215e53d439a860328ca2df49d392daa7f351f479b908d1ee2385c7bd8e2d27f2551c9f093471b9e4c6c9e992570c0642ba9fccfc1210a397472a8c5727f24a42aa3cd87268e373c98d93d324ae32f42388f931f361ab480491cd24aa47a46cb836d1afe3df493391651de24ebcaa38cbb268e373c98d93d324ae495465e84711f264fb48d28fb4997737ec8a686bb094237247b0903b178a309479b93e31fee3f0430190af265e542c403917d29ae2cc49ed53d3997a11c47c98f9b0d5a40248e6925523d2365c1b68d7f27a624fc6fd93ed207546968d293471b9e4c6c85781ed19763dbaaa3cd9706da35fca37817d1bf5495665e84711f263e6c35690091efa499c8b291cd1de24ebc6e48bc51646) (ReplayFast.packedGroup 6 0x36c68af8d8729be0b4c4b88d2f1d5e3d3c7ab836d2ab541d697c941d265e201c7f78f571c9b0db4962918116623932aa6cdc11b0e4be47cd82d312e235246978b7d29ee0aa47a78f5721ae34f47e28f3906b25532994cd8728fe0b4c4b894f7208234bc7e38f711e6e1ab48048f7d25ce42341548f4f07fa3d5c81893291dce5074a73907520ae36b46d88dab268639248bf8f4d199e3a4c892532992e20b4c69786ad20123df4973908d05523d3c7f7800d29ee41047e38f711e6e4ca45be8bc9178e32dc65a8e9720aa531c0ae9354a653415c9a18d231b0e51fc8048f7d1d6e4d448af92f51c253d167a78cd120cd41d66c38fc71ee23cdc35690572012319c9a1cdc91f8d53de6c98d991b1140866c38cbd18f63b9c8f88d99066a48548af86d52042399ca7b5167997a4e749919258992351fc2d68c90a6072834a3d53dba04a51ea5eacd992635489e74e92b71afe489a85bcfbd233745bc7794e4d9b0e35fc726914c9c7732f463d86d518ca38bca6e8e3b1cce466a966d24920123df49b2519b997a53e436a919b21be4b342ec90b6aadb33b467591be98cb414c6325525a7560524a924d979b2e43046a8931b1daa2a8440e956d103a3b548608d5126362f546968d2f1f964f6c7fb947d211a24949704bd59d3620745508ed52182354498d800d17aa2df49978f571e460db400a955b1e123f2c9ed8ff72606459c6e44bd5903a2a8476a8d5117aa3a6c40e8aa11daa35449a193db1f96556c1b68f5720e92f56338955b1f964f6c5ea8f451fee37dca3e9328aadb3544ab693db1f965684ab68dc11afe24fc8b58d511a923a8450f8f8325c641042388f9302c23f02750cee926e6410412787ed05ba0db42388ea12ab63b247e78d1d19b22edc7358e23123e3b5c80d4d979b0e20147c88d511b2e0acc8c04d979b0e20147c88d5124064602738cea3056643d2868d24926bf4b8c7748a1f1f05568620780db25ca3f02ab6cff728fa4b845919510a7b74f6c20792e52ad94f6e9ed81ed2b414f6e8b593db1f8232f49af81491eaa21ac7e790d108e22f8c774924899c333847388ced237d4f6e7e28e2327b54d0e5ea8f45237d4c0e6e0840f17ea31ec5e38aa11daa38bc9818ff720824b4c23880db1c4252449a190851cd6312c8318d59282d4b967e28e2927b54b4ea3e8925211955b665e905322d63f047aa90a51f9e410423853db9b823e4c7e284711cd6492462f901a9e132df49328eff124a4234a1b8eaf071a5582959c3ff197953e64da8cbc9b9f2b0c65e53478e2232f26e0c3071979414e2848cbca6bf03f465e547f969e32f29cbc17f1979488e1468cbca39b20d465eccbd239a11c47c99223272e51fc2e9935f20a6370465e84711f263e6c3569009239a4d1c6e7857329f23fbc7db95931b9230929cbcfc11fee5512a7cc5d326be414ca3f94f91b824e5c9a38dcf100a4acc8358f0927b551fe9a38dcf2636495c65e84711f263e6c3569009239a51fc5be8dc9184951fe757947f197a11c47c98f9b239a38b45fa89252ada4b4c9728dcf1b2e3f2c63b91cd275e39740cc8e531fe54b4e82b9544aadb370465e84711f263e6c3569009239a55b46e492d2aadb32f42388f931f361ab480491cd1b923092a3fc5d326be414c6e093971d3632f42388f931f361ab480491cd188a51fc93b956d1fde003496093db22ea3724612547f9b9e365c7e58c591b8232f42388f932b0251fc7b88df29b8332f42388f931f361ab480491cd1b822c8ca764dc196fa372461254ed997a11c47c98f9b0d5a40248e6903aa95b0c5c51e862d295a331a959c5d326be414ca7c9202a6bf373c6cb8fcb197a11c47c98f9b0d5a40248e6935f18aa40ec9af8cbd08e23e4c7cd86ad201247349598dc91be54ace65e84711f263e6c3569009239a3724612535f9b9e365c7e5935f18ee32f42388f931f361ab480491cd25662b7ca768dc116fa372461252b3a56648947198e3b1a7e38746e78d971f964d7c63b90df219e2eac65494ed1c1e43ea959ce1d1b9e365c7e5935f18ee1af486f8bab256653b2912d1cd197a11c47c98f9b0d5a40249128b7d1b92309269fc5d31a7e3bbc6188e61197a11c47c98f9b0d5a40248e68e5f244a2df46e48c249cc330c42e98d3f1dde398470e8dcf1b2e3f2c9af8c770d7a46cc11290dea44b2fd47168dcf1b2e3f2c63b91cd275e4b349124c3198623bc465e84711f263e6c3569009239a37246f94c31997a11c47c98f9b0d5a40248e68dc9184937ce6e78d971f96316462d8cbd08e23e4c7cd91cd25a6415caa252d39b0e499477f908d244632f42388f93239a4d1caa28df325a53bc62e98d3f1dde3bc465e84711f263e6c3569009239a40ea778ce611cbe38746e78d971f964d7c63b8cbd08e23e4c7cd86ad20123df49339165239a3bc49d78c3118aa39648cf8dcf1b2e3f2c62a8c311cbe31dc8e693af14764cfc0bd519f9bfe42549f18bf517b2467c9278e4321f60c8c7154e1d9b9e365c7e585d31c39488e6e78d971f96174c9118fd320a6387636f87cb1c393f4e65e84711f263e6c3569009239a37247e98e99197a11c47c98f9b0d5a40247be926722ca3bc49d78bc527c61da49328eff184a3f4c9a38dcf2636488c9729257215e4234a1b8cdd1a620e34a8d94909fa7373c9118d971f963f4c65e84711f26))) (q (q (ReplayFast.packedGroup 6 0x173487652258e6e1b049d54de7a5f24fd4a3d54ed8e6a514487551839d323a84a7b9491176240547cb91830fee361485894ed28f5460e8c194f728f636ccac794a30c9e391c7e2881d1bcd53b6a518fc49be73b5c6b18ed521d545d6a7b90412a1a34f46a4939ca583399cac74ff3984a036c5be53afa9ee4104a73916724293a860a4947aa047499477f908d19ba408aad0cf390d594d5635690091ef94a6e49f8d7f12b6449494d906b23e2183428f94d6a24b53dc2678db2999f3fbc4028f5729ee39c48c18f911b65451e42a88e51b113c9ea7b8c0d20824bd47935025a3fe4092a72c4cf1afe37ec8a686bb1662535c8e450799d32133c50e8f511f2e32e432790f6a86b31dc632840f28f532fe3608cbf1b2131d63b58c74a68724945be5551a9ee55428bfd4f710f636ca92ed4f729ce068c05293ab20812fbe20794dc9af734cc1e58d7b2a5e201c7f78f57282a00341b69287229a36ec5f791c8aaa30b4c6d95415834602948e4541791ae4b1a9c9d4f7038a4e4a973d08d23464b9a7afd2d3266e415a6bccbab21bd39b66bf817d1f7237ea77ccb7d00de3be47365397a5f2361c014916e9b8353dc6d992030c9e36228d8c23312f642da99bcc67124a4232633d1a31c262b7497354f99b6224948465223a5ce4232acbd3611c923832a3ed59728f947ee91191faa0bb488c82e53bfa9f24efa9d3d47f274d547ea3f951e9b0f361c63353419b9e4d02a8acdcf2a2946a68d48cbc984751fc61152d5a9f2399c63b840f25aa4cdc8d84e11a9f24cdaa5cd47f297132869de8cbca80753e4a0152b3a5663282a8bd4f92a2d3926a3f8e48a61b384498652159b0e48526accdc11ab15336a668cbc9aab51fc6aa4f31a8fe3cc2653d47f194d4d266e793489e4f51fc793545da8ba32f2616cc2d197950766c3941ca87f50fc65e55a39b82568a86bcdc121ad5376a6e8cbca22f445c65e54a3a94632f29fad3f519794c8e9918cbcaadf53e4ab74f559eaa32f2aa5cd872a9551169cb9444ab1751fcac554bf9b8252fa98acd872629409e6c39026ab1f563c65e54e79b0e539a725d3971c954b666c392d8a89b53e4a2653c9a8fe4f22aa4cd872a9153ce8e694f2a5eb361c97a4f69a9f23da2a71cd8729c554366c3950ca993361ca6454e1a9c232f2a7dd47f29f5504ea3f9412a6e34dc465e52c7a39a4b1aa4dd49b19792fee5fd8cbca9bf361ca6f54819b9e5202709d47f1c254ffe9ff8cbc986730cc6bc817506163d7a77bcd871ded4abe9578cbc98eb31d465e518fa31e32f2829cfcf26193ecea3f8fb29ff751fc7fd4da19b0e36828c0cd872301460e6c39182a393361c8e4517d9b0e45f2822cd872089471e6c391c6a483361c9204d5d9b0e3572806d00d26193f067e0947c9f7b361c7de5307a0a64c1a984cdcf261146868d08cbca35746ac65e4dc39b0e370a859d4f9216542569cb9094a14b414c8524fed9b9e3fb28accdc122b137fe9cb8dfe9e5f51fc7975291a8fe4a42947d47f251d448e9599122a51b51fc946528ba0a616c287dd2b321f5406e6e0901aa03f370480f50ef9b9e43ba980d22306ad43b66e790eca1d7373c87550e99b9e43a285ccdc12171439695990e4a1c74acc87150e1a9f2438286fd4f921bd434e6e790d29e9353e47a450cfa9f2433a987cd87261e4c044b24f03a9f243848678ecd1dba3c0c88852e1a8fe54dcac554a99b6252a26d9cdb328f54986a7c8c4f08d625ec867554597b62fd463250858aae51eaa18cd87197a3b94633916f005250c2651cd871ae635ec8e34df59f263734238864d22bd55fe95b957ea6a732f4a3e925722be386c994847127ea4d4a6becd871ae635f46fa4f458b523d127b3d4f921be328c7b34dab9b8238e471b901aab331f3cacc530da2d651f67fb947d261a36ac846530da61a42147fb930d2a8a13742b49260a10b421406b815d24c15516729947f197a5514625947d25c22fd49868eb725163feca0b8e25282a463c92b86f9216d54de6c392f511d63f2a986d30d2a6e36ac8468ff72aa249749868ff722fe51fcaa28c4b261a5544a9b8dab211a3fdc9a192610a7a305c7108cdd17ea39cc69682a9226e2eec79e94351b0e3bdc79b8cff20f150d6a1a94631e6e39f47b8906d26b206e4a7254359b0e32f4a3f8cdd1a5a14f4154913720de1a4c7398f3d0ffe394c60b8df526363cdc7b893a926b25054a1a929124ae3b5c773838d228d45fe5919510a4bb421469b916916465442abbc0151e4639cc7e58d7f1bd24974abb53439fee551467493431d3a4c34a9b8dab211a3fdcaa89169164654429a1d085234640dc79b8f70a2d3361c6988cdd1ce60aa474b916912e2332489b87ff17764bb4a3190449b573acc9868ff725a555167fb9544aa9f4ecc5dd5339997a397462c9338a16f361c9c490b726354ec69d88d992a9d4edea3f93b6aa4b5494860554f9b0e3f2caa78ef31f79505e4f79416a737361ca738dfaa61b2df49864e4da652495a5eac0f70d6a43fa994cd871b864ca46c38dc3192a2f54a0f5329a00e364c98d4db1980e303497350759b0e53dc8208d2f05a641d4a7b90411dca36c4994954d211a361c16994f7208234bc7268d871dca4b9c169897129ee410469790591d5e4f1c8b78f4f258a539c9cd8c671f59393697c941d265e201c7f78f571c99) (ReplayFast.packedGroup 6 0x413aa47d48f276144e69949323291e4ec2ad1cf9308e23b542b9867f2b4544f689e8d1d227133a69a1908ca1b7398c5f75045a60a4114924847121b6499477f8c2516fa32dc65a80db1f8216a46749257147a45746128b7d24ca036c7e0904519d2495c51e90db1dfe337c9808e9d184a16a45fe8d2d2242332c5dd5301924a42328aed32d124a4234a1b8d2d19ba14f49b1915d0ffe2eec00a91f71e1a332c791934b1cfa3d1c8298edd005e528c7b74ce9a1b630945be926501b63f042d48e21260a41149248f9b0d5a3bfc6749037265a046474e8cdf260230944928b7ca60342342c78eb51d023a0c7228e93260211c476a8b8b02424c34829890d062e2b648808fbf22314c0698085ff1ec63d3482b91a31ec141166128b7d208a30945be92651dfe550486d8c250b524a6451e8eb317fa34b4811906112e23ff2830ccdd1a5a418473e954aaa832494846504581b63f02665cd2d0b5239cca319026a5334a646128b7d24ca3bfc66590db19d24cb466f8e9d206e3e6c3568c2516fa388406d8fc11d6a3a4c74d932923f617fc7a68f631ec234a482b4ccb924a423275ac58f1a5a0aa47398eb51996332493d880707fa3d5c95b946309e2470c6c1879d2a82411275ac58f1a5a0aa473990bf1d6a2eec10b92ed12e2518c6ae4ce999d232849d45299a1b64a64ac08f072a9e51ac612554fa65a336c6968c250552457c2388b7d01b63f042c7954f199633241a2900d203e3d8474e8e7324ca3bfc6129227256e4ec48e18c4f27ee1e749fd8edd1d363f6c92d501f900e3d3c0e29312aa9f163c66d8d2d1d3a39cc8e58f35217e4ec499492ed2a9e3d92aa5ce731776518caa5554f881e4c8a783cf07184a34b41548e7316fa337406d8fc126c63cf4aa78d992a9625c49894f07984a30645be5299a532436c78390db22be3b5472e84711f361ab46128b7d1c5a2f249328eff1c42394c06d8fc117b6249484693592602407c61289a3175e40dc7a6853d03723a4c75a501fa61a1ea4362932920a639945fd901f23423f1c93985ff259607da94ccd291ec13c1e73992651dfe30945be8e2d178e4c149ac8e531a5224945fa80db211a46a47e087971a5a4ec42c786411e0e163c8e5922719960dec87f4f07a65a4d8c783801519a24a62694cd29234640da9acc9d926b1393636a94511bcf31dc86f50db984a436c6f38b7d1f361ab48048e4d164640ea6f3cc2516fa3e6c6f39057164654426f3d0db1bce30945be92651dfe460c6f392651dfe30945be9167184a036c5be51679f82459c2b98c2516fa33a49d48e2517e6305c65b8cb5260a14f435a8cdd0ad245b48ae926b0ffe2eec8fb8f0d26964d648c78bfb1dae414c888847129c645d28b3c9252119460e8c1908d286e459c06d8fc0a2cf3374612853d16fa33a49d48e2517e6305c65b8cb5260a1ad48b6915d0ffe2eec8fb8f0d26964d648c78bfb27fe236c829847124924be48b393c7276229948bf90aca30730944928b7c9bcf499477f8c2516fa28f41c68fc10ed24232726cce9275232846128b7d24ae34a482b8b232a2134a66128b7d19d24ea47128bf3182e394c9ac8c4b19fe3fec85b4e759cea360c69453fb93e64feca2683c728a23932a76c7bb068a44f262dcc4f27f545d6a7b9040a7ef27cc9fd50b3aa6e3ae692b91b1276133ce9d88fcb24ae370ca4d8ef6a1b740dc7cd86ad2012436c9349581234640ea86dcc2516462df286ed0dd1b1e436a8ffd3271972554492e94f71b664b9674b8d331afe4b9474b8d3306da3d5c7579276a5cb53948a688071ad649d265cd47b29ee32e47c192e525c641045be955324ce4594993925d1a6631ac6568d3d203a3a6489291ff16fa34cc69b836d20f24dcc7458675272a337485154bf9a6634dc22b86bb1bf60db483c8e8b27294b969728e9925f24fd4a3d52e5a64e497469994f728f631ac6d98d3d224a35fc9728ed5297e4534a728d670c1a41aaa5fca1d1ea241e47cb8ea320d6193c8c052e5a64e31ac69e912529ee36cc7f98cb91f5640243568f9b24ba34cc6bf91ff18d634f4a7b8db30ff64c9c92e8f5120f23a9c7518fc525ca460471494bf26f547fe8a68dfb29ca2cc431b91ff1b11568e8af95a31f8932e6270947b29ee1d4c2b58ee91df24104a7b8c6b1b664c9c92e8d3d2b1e4b048928e4722de32e2993c0db264d428e8518cf319e23ae2993d32716fa42cc933955322ca4fdca7b921522ea21ac63b92491d42316c7b390b7258251ea9fbd59521473bd46768ceb1d7142ce8ba924929ee48547508fad18ee21ac859947b258242da6fbcee925c637fc7c14f118b6e12ac9d55175a9ee485499390a51dd245d48528b7d180e303492f8c11181e3c4433a95949e233c446768ceb1bee4fdc85151758cea4232993d4f7242a4c9c8ba8c6118be53b499391751b623df480486ad1f3653dc90a8de7244a460aa76d15f29da43b400680db16fa4dac6698f10a9db53b497c5175a8f64924a7b9041242a3a846358cad10d6036c80e91752b1e4b0469e8e47278e42dc74c940322ea480c0b08ef8a807457c2ec9403195e3bbc4028df325453bbe0b08ef8a64f036c0b093269ac73a9c40e8d629c1f3eac35690089c3b313c7b490df1a7f10b485b4e338b9a514486f54ed8b9a53b2876d2251d32317c6308d3120aa524475b915f15ce)) (q (ReplayFast.packedGroup 6 0x38167298add1ff55056aa8917f1f06138479c4f17a9be363c66992031b0e3eb2ab0d1652ac23df49335561a0123e6c3564c419f361ab48048f7d24cd38de948928f1c7238dc09790b701be463c62091aaa75345949d490090d5a3e6c7c984711942457a9d4cf7d24cd4a562078f9308e253dc9d7905921ae436c99193c71f8a3b7494a9214a4cb47fc69e532d9efe4232982ca89216d377e6ef92769fe708d47e54c19a8c649027b8cf71184b30945be8c191fe64c149d8932d24ca32849d4532d9d5e4cb289cccdd0f063302996cc2524ca4cb429e913902ba34c4ab087ff042e3c5ca0a8e0520aa258c80c556196fa558484b850122be3e54a3e5415977644e45b594151aa24c4a982d26527524c146509256a60b4c1492484711f2649949968c251f8e1ad466e8eff184a14f489c815d1a6234dca8391371cfe2eec10b94631e2e2f7479e91c8a03339fc6be90189f8f3094a3e8b7c9dff3fcc6369138a4cb49947f991391dfe30547e393b3184a24945be53b3a11a4ecc6008ee729163fcc89c93b129ce4c6c6a88ffca917522c66d8c2516fa388408c91fb185243bc4ab90e899b731b492b4c01a76630043c18cdb2272035c6988c2519822eec10b8f17298e39fc9134c01984a2df460a8fc701b6336c89c80d71a6238847f99305276249242388f931f361ab46008e911d2e3f0435a8b2324d23d342ff91fb24ae4ad46444c019fe64ec489c80d71a623094a638c01001a1ad483794d898db2daca648fcaa91f0464a47548ba60a49242388f93184a2df406d8fc122720ccc051905324ae044ca4553b399b644e406b8d311fe6309498a93b31fe644e466d80d71a6230945be8e7f1d324be46e184711f963e4c63691391a62489c5dd4c6d99821404a3e53b3a98e00348378cc127664ec42c78c01a60a49242388f93184a51f45be53b3a27234c4612878319813fce9328eff1fe64234612892516f931f699490070b6e495a7f9d1391fe6057463e4ff39fe611c47c98c2516fa4ecc60093a91f8e337461291391a6e45a46988ff308e23e4c7cd86ad20122df46368bbb042e4bb49448f1720a6004495a95671d023a646c8904d1646046465e8dcf277a54447d58ff71f8e45aca4f81211f9d3a062b786d528a20484a8a53b381b63f02ab3d56727654ad610b8f17177633746988d3711a64ad47408e89298e518c82253b3a4ae3d949919328aacf3a64ab38d91209a4eca600ccdd227234c47f984711f2634dc6128b7d1802389481b853d01b632847e086b522da163c3ff8bbb002a085c97691f71e1a3f5c78b8eb316fa4d2c18b92571eca4c4c20783592646419c37393289d67414c0088bfb112e093480d8e6b1cca3d947b79567265141162db84ab23913fce9328eff184a2df47f9904522be4c149249139184a2df47598d31071a2ff481182171e2e559c9948bdb264651ea7f9c9252119411698292491a7e411489c8ff324ca3bfc6128b7d1d5e2f6c492908d1a62337469493291d32541c99680d7298a531c9e3800d0fee41bc9448c6d1f8250fc7e25507a27234c4612815d0a7a541c82a5045984a2df4982924929ee410489c950d26522f6c694d32328f544e689c8d29208a481a69fc5d91a7d411698290451f2611c4924903b276230945be8d2917ea38b45e393591ca646a281dcd29227230945be80db1e721ab48048b23207634a49328eff184a2df4492908d0f0644e406d8f390d5a4024591940119ba3abc8228f9308e253dc73995511b6625c47a788071e46489c00a8c7f217d34a68228f9308e253dc6d98c2516fa4c148228f9308e2492469491391c3a3ce482b8d232a224b4c6968eaf286e4ca45ea915f151a25c47a78f23002a3c22691cc2516462df2a1bd305208a3e4c23892491a5244e470e8f3920ae2f548af94f7208230945be8eaf17b6249459192d3286e5444a7b947b1b664c8c9d894df05a6348a70ecc2501b62df25ead305208a3e4c23892491a5244e46128b7d01b63ce482b8bd5260a41147c98471249249946508fc70232523c9948eff184a4d0c84693a929ee4104757947b1a5a39cc7c98471195a31ec4b88a8d1e9e201c91393b10daa3da470e90b718de31d25eacb232a2133f62ab8c551c753da663b86d51ed144f6a22947aa273499477f9139211a30944928b7ca27330948228f9308e253dc6d9947b260a49248208b7d0d6a44e499693a90a7a103c650915f0ad203dc89e80151fae33f41ac8b7d0dce568c5ea4cfda652398c9918bef27623b74a6f8d22a27341147c9847128f653dc6d98cdb182a3f1c89c8eb71a0233f45fe915f184a1ad41ac93051f2611c492494f716fa523c99486e72b4653b4773858f21fe03a47df924720d6193c6d08d85278553b66128b7d260a3e4c2389249291e4ca4ad186e706b2409c85b93c7268236140908fc50d6a163ca75831729da3a9c7dc83170b92051c8329118a9db46ec1bd502798f6399c3b591aaa91f53dc82c80a3216e2a249a05139a08a3e4c238947b29ee36cc61286b5260a49245be840f2272309435a90451f2611c4a7b8db3260a4924a478c2516fa41147c9847128f6568ca7b8db30dce2fd45918c7b19b61ad474e9027182a3f1c71083591c5a2f1c2c794eb09e20dec0748f132512491cab094ed1f8a31146e68e6b20c64d8481d944d1dce41ac3278da11d46) (ReplayFast.packedGroup 6 0x4be492e915f1e224c0c6458f7d26c2562c5ee4c8ba5f2322c971558b97564c8ca3d4c8ba9ee451c90a930321b651ea92ed2f918be3b9c63094f7228e485436a80a321d5541663b86d521bd451e8a392f92a0a457c92e8ee719164d84ac58c90a83b0d6c84a4c919f5a309464590090d5a54148af8ee724ba4d846488ee5283a53dc97194a91b624234a3d8db3222e55348b14c8b984a3724612941d1efa36c4a5492e31916323c607950522be3b9c9a1908d1c5a3eac75793ab2aa239cc69a941d29523a7c6c2878319ba430c81f8cc90a7a3d3ca999227100d4eae9d58dad2aa234d477094f71afe1e0c66e8f6d2aee0db47968f5719923d3a716ce2d1cb251ec7318bdb06b6511489190fb255e1f1c5ec8c3f252e4684967864aa91f523c6508d3aa0b3309479893a926c23eaaa0ecc25249253dc8ba941d25f254148af9059216e4974aa98c1122ea53dca0e92f92a0a457c82c95531dce324492e9249216e537c6d9948f194241d469d4c119aaa0664a7d5553984a49748ba941d25f24924a7b950522be416485b94df26c237249d48fab1b6649248af948f194234ec9a1907499a7328495553a9a4ce459472c8c4928f6445c1ad8b7d180a37fc9d454df9efa3eb47989360aa0b5414a6f91749d4353dc750921519a612f48af95532a0a3042aa9d4f71d424854aa991251ecd554eaa990090d5a3e6c66982411b9a3b34a7b8ea1242a37b4a7b8ea1242a35fc7a886930ce232e4aa990090d5a3e6c66982411b9a12f48af94f72162460450d9381103a3ab469e4deda29e03ac6d94ead9d5a37b265cccd32aa640243568f9b1f8a51ec19e94a299a7554c6698cb926c240243568f9b24be492464c901b216e4aa46d5925f1ece406c9e38ea32552492485b8c9929ee3a8490a912518224074aa98cd319724d8480486ad1f364a9c306872725754a9e39394d7254e19c49148ff11b663b247678dcd1daa23440cc90ee9b573f14559863b0ade36ac85c8fed21d654545ff82ad1966043c9469273187a30ec305928b17d6304a80dcc992036554c80486ad1f363264a1f8fc524be32549ed94f71d4248547b391251822407440e8db316623e447a99562a037457c813947a9933497c8ba955319a632e49b092f52552325464e8c9927b645d4aa98cd319724d8497a915f29ee3a8490a8f67224a304480e924920121ab4763947b1ffa2cc4ab18a1d1f2e3e4476a901aa553457c92f9249278e51ec7fe8c6b1ece3a8ca7b8ea1242a4494608901d1d8e24fc954851f1eb6480c8fa8d1d246a3d4491d8ec92ac633646b3891f2a3a4a6a7b3d2f927ea51ea608d17529ee3a8490a941d25f24fd4a3d525fa4be2fd43018c6518f651ea92fcc07181a497c6088c0f19a64f8c971856b1f053a86612955319a632e49b08ea118ee21ac9bb8f6721be08cc85b9249214a37dc9718e511f05334eaa990090d5a3e6ca7b8cd328f636cc9328d3d18f607b49b08e9b1ac6334c69e94f71b6634bc8a3936f19a634f46978e9b29ee36cc7ab8eaf1ac94dbe1b6936f29ca201a6b1d2151d4221ac7aa8c591ece4abc9608fc521be391c85b8ee711d649248af90a525c6358c40e862d1f5a18349238f0b18b628dc6c48be51b994dbe6978a8d26de35ac7924cd398d651ea5eecc7718b2049486f555381b63df4933916516fa554c602816127c5302e933916516fa554c602816127c530166028c0b2555410e9e48e0ca03720747cd8f391f8a26a4711901aa3ff388c80d504192f63eca995c81d199d4ea6aa993e2988338a41098e6b2035359693b8d6524f545de65a8cb722ed55868b2956108e23e4c6205561aac24ea460a932b22ca301ca7b904124ce3df49b0900929921ab48ff92f920863bdc5ee800d1ea2334c5be8f591efa402435694f729c24854a0a955a97bb301c82193db29ee410477b8c1526564ea4ab0916524ce3df49b090090d5a47fc97c94c917ba34cc9424f59a9ee34cc942d4e12429410e6038c1526564ea4ab0916524ce3df49b090090d5a47fc97c892329ee4104a648fbd1b1e3bcc82192851eb23e6ca278ed522ca499c97c8fbd1b1e3bcc8218d8512465324a7b937f21622df47e294a120aa00345d88f512456455c5168db722fe4e6a7acc7f71eb241547c18e911f5a44f47065285a2ca499cab08f7d26c2301c60a932b2752402435691ff25f253dc8208fbd1b1e3bcc821892329924a149bf8b7d29424154993916524ce55847be9361180e305499593a920121ab48ff92f929ee41047de8d8f1de6410c491900aa64f003479c8fef264e32e4aa88f46a9433a5c5918f82a50b248c3fb882d250a3454a505043a9ee31146998d2b242a3e0c7d68c770dbe11ac84290cea3ff248ca7b904129923a648ff8f391f7215cc82193db1d4639c465f95270c19410e74c9043176240547cb90f51f223a948be5561aac23e4c23894f7180e41045fb8ef715ba4ffa5fbd5611f2611c45fb95611f2611c4a7b8c0720823ef46c78ef3186a38125fbcbf71c5e51ea5fbd3a90a3e55847c984711b0a32548b292671efa402435694f7180e41045fb8edb182a4cac99c921529be31741b68671202254ec682902f16fa51ec9498d3d222e3ce4a038f8298bb4ea4ab08f9308e253dc603904129be45949338f7d20121ab45fb8c152656317478b8b7d282a556c622945d28f5)))) (q (q (q (ReplayFast.packedGroup 6 0x434ca15836d179a409c65690b7280e428c62b85ad1ca63feaa28d24929f24b8a93ad30717ea4b8aa90cc2522be3df46e48ce928124922966d4cd29ee55446c78bfb24294f2e7b88c25279634b486994cd1ce63cdc75094f7259a3dc461293cb1a5a533479b8ea11dc22fec74d92770f2e3ce4356905720124b846e452cda42a35fc894911b06da39f474e8f4724ee40443cb8f390d5a415c80492cd1efa372498d952125ea384a5fdcc250daa2fea9e5cc251a5a434ca6694f7100e3d5c1b693cb1ee2533479b8ea129ee3b74aa8939325b249d29e5d3cb2252514490a8e9b17f551466128f5706da34b486994cd29ee4f2c894921518ee514461294f721a634b47ab836d225248549e58f23002a3fbc4028807256e33747398ea11b363b546708f711a5a533479b8ea129024c2475b90571bc23ce2670d2492812372480486ad28f63e6c79c8c752b4619fc9e3937b16fa338474f951897f731dca285275a42a3ce497c86d517ba415aa28d2f928a24c0c86f8bdd189e4d846e453cba1a653dc76686d527964852a66ce7329ee34dc61d8d2b1d2e53346c79275100e3fbc95b800d100a415475b8bfb19ba52448e1915f1b0a35fca3d8d9b242a31d476a86d529024f1a5fdcc3b1d2e34ac93a8fef001a4a1c82a8d0b1d6e3d5c1b688050276201ca668d8f29ee2fec8af92e528564854a3d8d9b0daa31d476a948121e64f1c6808d85205d4b966128d2b1d2e53346c7927517f6457c61d8ea129ee3ce435690091efa37246749249281248549728db299d352a46d88ce8a8133da4a044bfb984a30ec7f7800d250e41546858eb71eae0db475094f7199e4cacaad888f1f823ce490a8fc50d5a2fec8048f7f1be23df46e4908d1f922fc40da92c6a4eb53346c78e971a563abc93b52c59a6e3374a48903f0019502669f90b7204e51ea88dccdd0f064e5488d4e57a6fe1fdc72b4c759cce31d266bd56d19ae50248e04d8fa9ee2a346d954cd984a533464a8d8f25f251ec7318ea129ee31ec962921526062fbc5be927527263ce435690091efa3724a5495171de63f9293ad47b25f2398ca7b92c5242a4c0c5f78b7d26463b0ca5194cd1b0a363c6d98e971a5630ec69b8e731d4249d440383fd1fde3d5c79192b719ae4dfc8df903123e60034278917919c63394a04928703363aac9418fc50ba2449c7e08d6d1d5e419a93ad4f71b663a5c6958eaf1ac94b16a668d851b1e53dc6d98e971a5630ecaa892c524ea3d1c2e88d6b229a0db480a920f20224a0c94354cd9b1253dc6d98e971a5630eca6692151afe5544598914d06da3d5c7578d64a99b51ec63d8d8929ee36cc97c8e631d424c0c99194a317de3b0c46d8bab16fa53349e394a927d63df47d68fc52012313c9fb86ad21be373479c94510b92282c9c9915f0c5a286c23190051ff243f2667c573199d366ea7b8db320d643d43278ea31b112f1ea7b8db328f624045e38c411b352f1e61290091f562f6c5e38c55210a536c5fa8e3a9c2353343e58e1098bf317c6318e29002245626b4d37306d9453e56e8d3aa78b2df49af948f2491507677492e31f0631266248e5903aa50728ffce6b23fd50a6a7b8db31f72434c6bf817d2852362475193c502fa20143068f511f7e320c8a78d6921f94f168358d6d1ace453c3388a1d19064f12821d04326c1366e7e28d9aa9730494a5c51899f8a4f1c797c233287d434ea3d8c25187653dc8a392152042457c8698c2529ee451c90a8ee718ee1b5479790df18b2313c6228db324ba2a3474d918929ee451c90a8ee718ee1b5479790df18b23114813925d100e368c61294f7228e48547738c770daa3cbc86f8c4f18b2497478891752a1a4d846e44da396fa4dfcab68da3278e4de49129013259946267a38dc91f5a4d84a54950d22e9434e9bb94f7228e48547738f2f2a09408692e82b3066a362261dd25d2a1a48948ba4da3a4ba3a6c7398e9f1b0a368c66b9409237d3cbe61294f7228e485492e8c711e5e30ec6278c5920421b049b08dc89e5f3094a7b9147242a3b9c81386d518ee49748708f2f21a645d4924950d216e4d842358dc89e5f3b9ca7b9147242a1b5463b90e1204e38bc72e8c2d1e5e2fd47889339249242dc2358ca725924622797cee729ee451c90a86d518ee43848699249216e11ac6588ca71e5e0ab47d692aaa1a753dc8a392150daa3b9c6308c5f269202f486952639e6e3dc2ad0cc031f2611c475095a11791300e5e48f9b0d592f2660490091ef930266048bc918064aaa5e6cbcd17924dcaab0d56124c5324685e86ad28863e4c2388ea11e7142f660290091ef9510ea2190bc980b2f1c6024f1197ea4974a7b9147242a103c98390210daa0acc8af525da9ee451c90a92f92606497478893eb21b651ea788cc25249249747cd86ad20124be47888dc8a4bb3094a7b9147242a4be49818ee724ba4924648925d24923c4497c4c91a97232446128ea119163ce4a7b9147242a31dc92491751f264c0c77393af29924e7446d8bab22be4964a668f4921be398c85b8edf00ce32bc6228c551952373487590fb14161f1c7228e4f1f46553470684bf22c617449c99499264955366e48c2499234d846e44c8b984a1ab48048dc8a97331dc62c94b917ba433c1128cb1299a42da788d4f7228e48549818ee718ee545c85b8e1129994976a7b9147242a) (ReplayFast.packedGroup 6 0x44946bf91471b6651ec94d8dc11ace3d44ab14e51a4ce45946048c051646287c9f14f27a8f63a847938f7d20121ab479c8f9b22be4e4c7c18e5118a24edca7b8e5d242a3eb4a14812f2b4619fc9af8fc5249239ac9b890b69e4f457ca7b8e5d242a44948a38f271f4236c45f694f71cba485469a9147224a44a41b68f13227228747cb867125ea45d46849365244e340473f8e8b29ae36cc87b864f27712fb675790ac9b63457c7d092f522ea36c47938b7d211a2fb45408bdb18ca31eca3d4fa1a2be394c0cc8c2527264a446288c4b22c53c9e8af94a922ea492497a8f27194234ec7d094fb216e409ca3d54fb984a4e4ca7d91629e4f52a48ba92f52492312c7938d3b055a38da9bbd1a3229e384a72ecc2527263a8472e8fb91e721ab48048fab1efa499c8b295a119223b049bb8edd1ca237fc59193e29cbb51ec6128ec127264ddc72e91b124924a347708bf51bee4b8c8428f829dc330949c98e5d236249249468ee12a6e457ca7b8db31d824ddc7508c0d1efa3e0c7d69009210a392c35693f71bee50d47068f9b1e723b3474a8dcd14165572606cc2524923034603939329524b8c6d8840f24ea06d4210908d29464d4499c90d31d423e6c79c95a3295a3f1299cc6ad20122c8c7d5528d98ee38e47288f8325c62fd42078bef0842319272ece531cb9557686995a31b363abcaae4e5d984a3b049c993771cba3a84946933913ba1b54a2e915f212a40243568f9b1e7230942b98a3d1d824e4c9bb92911d6e4a3472e8c771c5e30b4a7b8db321a627745d5822528ba32c48428c6f03c63eac7c191632356565c7d989012afa42dc781880524920e9c7df8cc7295132c663b90d3219e528ca6e8a0319623f147338fad25ae469ca5694a8a12b30949c98fab1b9242145aa9094a67330947178c771d824e4c9bb90df21c242146388c6f19623e0c8b192751406492499c90b7013646aa9c9cc251d424e4c79c86ad201237246978cac9fb33f648bb4d2f9ee22df4a7b8d2f242a533479b8ea127263ce482b8fc1259a434ca3d840f1b664c8c757897125f23a6c6c792791fde4cac9018d971f8a3cbc77b4cad995a363c6b84cad9ee232b47f78ea127263ce435694cd1e6e415ca7b8d2f242a40247be94a9249246c47248f4d1d263f0496690d31ae24cac9019188995b3dc475093931e721ab4a668f3720ae53dc697921520123df4a549249236239247a68e9322ea51ec65685d11d5e49e2697cd2f2aa2451c966955b06da3d5ca7b8f331a0634bcaa89147259a556c1b68f571d363abc93b4d039ae23abc6818db29ae33dc4a668f371d424e4c79c905725f2395462586ad20123df4a549175272e50c46118d3a9e67309475093931e721ab48048dc8a7274b34a7b939321a63ccc6b88ccf25f24c0ca3d8bdd17564c8a799d2151a5e556c7998d711d5e333c97c8f45272653dc93b8ca71cfa3a0c7d694a9249252e47a28fad2952315c6b88ccf25f2434c9c992cd1ce635fcaad8f5b22360db49e380292a3d52e690a93032971315e635947a9ae330947a294cd26c23722667d0d3259a28f49c994f71d3615cc6678d9b1b6620147df8eaf1ae13d169668a3d272653dc8698f451d3615cc6678d9b1b6620147df8eaf1ae13d169c994f725f23d1462b9215260654845be90db28f5548697c94f727263d1462b92152a2e54849244d71a4f235c487f4f45a8f653347a2917525f24924ab78edf29ee545c90a8d2f2726434c966955b143a32b45fd904318e24be473194f72492545c90a8bcd287e139416391fe979b34bc86992cd2ab60db4a69956120222f346bf9249299a39cc85b93c729be3a7c88d8333214646e46ac8e10a0873f1418b908e97f73dc48ba8cad25f2398c63d94f72492545c90a8d2f2726434c966955b143a5334a5192af1d86236c8478fc52b024e5c6c391ab22dd3b7e7b892f91f3656043568c4b272e3954611943120123df469d4e118c6234ea847ca3d08c618b4847551798ee4c0ca8b8e11216d55bea7b8b7d194e34bc90a930321b651ea653c5a9272653dc6534f45a5f24e4ca7b95210b523d14653cf4f12e236ca7a2cb7d29ee34bc90a930321b651eaa90d4a91efa40243568f9b299a4d8497c9521259a28f49c994f7062e118c3168f45211e36ca7a2d2cd0c5a118c8698a3d29ee0a0450e91111e8a3adc90a81251c2554867e283331c11333e9c992cd1d36333a7a2d14728554f2e773942b2a6d4d0685b811926814b367b88c2522be53347398f371d4253dc86992cd27963d148af92cd27965334a90936122be4b349e595210daa31dc77088eb28f6316463a90df18e2329c4758c592ade3b7ca7b94cd259a36cc75090090d5a3ce47cd8bfb1d361b5486994092086513492485d1120237349a48a0b1daa48040fc8d9a994f3eb493a9249216e329c7d082ad0b5a488a7a2d2151afe34bc7a28d2f259a4f2c86994cd1ce63a8480493610d5a3ce4a15836d0ce23d5c913956128a23eb48218e931d5e49da7a2cf7d1b92315c7a28f711a5e3a849e48ce124ce4594a284ce19e721ab47a68e931d5e49da7a2d0571e7250ac0be8671143a3f5c6698f471e8a39f4abf4cd3a4ce459460490a317e22a04a0b892519a5315e6978d7f21a639cca7b88071eae4adc1b6914d1bf6066c8e18db31d3e2cc48e45451a8a251eca7b931b25ea)) (q (ReplayFast.packedGroup 6 0x305c7c1936522ea3ef46aa8f512a661a4c9248fab20121ab47cd8c5f28f638248bf817d1e6e497497c948f22be4ab487e91f1062e4dd412d8e5a9faf309488b939322c6305c7c1936522ea3ef46aa8f512a661a4c50e8fd71f5640243568f9b24ce4594a7b8db31c1245fc79b925d1d5e334c604915ea1fb30947de8d55143a3f5c3389393222e3eac80486ad1f3651eca7b8db31c1245fc0be8d7f1e6e4be487e908f14163f148dd8bb70666388c76b93cc9aab309488b94f71b6645fc0be8d7f1e6e497497c93931bf645446998b311aaa3bca60bcc252726445c7c18fab22fe05f46bf8f3724ba4be460b91632022309488b939322c63eac7c194f71b6638248bf817d1afe3cdc92e8b7d06b23abca7580e91f1637ec8a88d331a6a2cc49b08d8729f245d2808d4a9202234ec8ba836d286237ec69993609cb7396c1998fc4a22f51eca7b8db322fe05f46bf8f3724ba4be472c835b275240243568f9b2946445c7318fc51bf645446228b311bfe362477c8eab0e4e4a8a731ca1d1fae3cdc97c947b06b6398c704917f02fa53747618eaf22054ea66128f7d1e6e4be49d48dc898bf31aca3d4e659e6e4be47328c5f22ea49246c39397287e4dea704ce0918d651ea704cc25272638248b18f3725f251ec7318ed51cb20d6c88b912329464c146128e091e6e4be4a3d835b2946118c7e28f9b0d5a40246e45305a2be4c149248c6118c64fac7748f931f8a2f8c3628fa30fea4d1c8ad4e09984a3b548bf817d1e6e4be49c98e0928f63cdc97c8e631daa4e4ca4d8edb1f0639641ad9117256650748154edb984a31ec76d917f1e6e497497c939327523eac80486ad1f364f145fa840f252a52a46748c650d6a42b41a28df49c13457c2dc84631cb649247048fc51f361ab48048f7d27523eaa72dcc2529ee36cc6bf8f3724ba4e4c98d8e5b26f253dc98d8fbd1e6e4be4a3d8e631b6635fc92e835b18924acc89190b71de6326c59892af2ac62f6c6b453799f564de40068f511bf645446998b311b0e4d829bccc2529ee4c6c79b93931f563e0c80486ad1f363e4c7e28fa326f24d846c39397287e45ba9bcd4f72636396c9bc8f3725f251ec7318d7f24ba34cc9cd836d1c1a34cc79b925d25f23a4481c949120aa1b3c75b888f23713836706888921ca438c63891ff193a4f1c7ad8e8329224154491888f1dea2494711905c9cb73cdc72d92f8a0b3223c82a53059e6e4be45c79304a52b30949c98f3725f24ea47d590090d5a3e6ca4d9249252a416485b4f379ee230949c98f371d4253dc7938e5d22be3ee482b93612026560479c8f7d1f5642f45e49085242a51eca14867f1f8a15bc93391651daa310450f93e2a10b30949c98fab18aa42147be86d52a0a34fc92492e317b649d27dcd47b1d423ee479c86ad201239748af94f7224a309463d8dc91efa502436a92492a8a4b8a892d215224a3094a7b8db31d423ee479c86ad20124e4c7d58e99187634dc6bf8d33229a53941b69079202a3a2c82a92872236489c685909ea29b34cc6bf8ea11f723ce435690091efa3a6461d87f70c6e19c49438dfb225245346748dbb20493ee661d8e5d22be53dc7dc93c11f2e19c4a3d935f242a35fc0be95009f2f4f0472e915f29ee51ec7cb920b26be48527cbcfb928f64f0474c8c3b1cba457ca7b8f9729ee3ee46d993c11b3619fc76a8c3b1cba457c9c9864f1b1236148178ed7297e4854a048bc721a13e5e87b8f9726be48546998a1d1cd94d7e9c994090daa49249af8bf5081e4c1a9e0cd9b187653dc9e08d9b28f619fc9c98c051efa3e0c80490850d5a528c9b34c05984a39748af8c751daa4e4c602934116fa2fd420795a319fa3e6c7075341a95232849248d3b1a7e4d029e0d2151afe05f49e08db320f2482e74c8d331876366c6bf817d27820db480a9055250e342c90586711f7234dc72e8e8b2236489c8794d9b9f723a6461d8e5d22be53dc6cd88050c1a3efc6d9947b1d5e53ac1ac8fad295250a490a8c75278e3614751902f19061aec8814fada9ee3ee461d8e991b3636cc4028fbf1d5e53ac50593931efa3e0c7d690090d5a3e6c6e68e5d29ee50a46fa9215210a316a72ecc251e4e4e4c75094f71cba32447d58f8320124d8493386ad18763a648b28f9b1e723ee46cd8db3100a001c9238fbf202a28dca4891631d5e302651e8c0929d6440c1ac8a0b074e428c6e691111d6e53ca648cf711d42324479c8f271e6e415c74c8c3b297532467578a3d1f72324472e8edb1dca53dc6d9947b20422f6c94d9215210a5374a518e471cce40b468280e91f7e491c6e04d05a9d6440c1ac879d062e0e9cab6937f1f8a4bec6824c91a8f63dc47578f271e6e3a848108c9120423abc72e94f71f7228f494d921518e64dcc77c80071b81324664895a11e721ab482b90091d323df4933942122ca37e49f1826525b537066e0906aa5373ee481094f71b6639746bf929b23c63702639cfb918aa42146398dff1c7239149578d9b1d8655e272ecf711e4e3cdc7508aa10ae63ce482b8e99297536fe66e838d198152ee6128ea11e721ab48048f7d24ce45949c98fab1d5e50846fc8b2311264b6a6fcccdd1a620e34a5d8df8a843248c0ec888f284236fa81ccd7f1a6624fc81c4f27984a4e4c7508f271cba15cc79c86ad20123df47288faa9cbb3c9ca7b8e5d242a) (ReplayFast.packedGroup 6 0x3e6c356908d1efe49449c84bf5aac23e6c3568bf517e2565499650a3aac23df479b90a29d4b4dfc7528d831e42335c74f91c89e8f3e6c3568f4724f22df474c8f9b0d5a4ea479a8f9b0d5a402461253a99b8640245e88c251ee2312c9d48c7b1f6e25c47a78edd05a62fbc9308fca9e9f31ec1548d2d196e32d47a788071eae3c8c8e0836d002a14f48949363214e3f2c7e09353029238ca7a3d0091b913cd65be8f3501b63f0279acd2d1d363cd44f4853d1fb23d1a93ccb7d1f361ab493c8f9b0d5a53ac75c8f9b0d5a4b4c5be8e991ee240247be8c6b1ed253e497a9336a9f34b4c74c8f711ed23e6c8d189e90d5a2df462590091efa3a6c7af94f91ea2528c7638fb72b26501c4038f572a6e13c48014eb99f82036c5be54eba012372293cd0091b92388674c8f711c42249484652f59de627a42d492f524f2564c1ac94071eae13c4a7585731d7149e64f485a91d36471c989880706f615cc93c8cd129d53b1e7638d931b324ee46a8857321ea3a9c82993291f3e1f345c991eb239e38148ee532992f64ca2a51d4a317de414c72391ac9ea320143068f511f7e50ac9e59002a5a73a647b492d325c23f02969c0db16f94b867cd86ad25c227a42d48e9b16fa3e6c9698b7d2b323dbc7b890c11de6471ca0393b118ea3e6c35690091efa46c463352d3900e0dec338860d24f250ac0dc8cd129d615cc96993c920ad4b868048dc8a7933e6c3568f4d2792392497091b124ad400e6358fcb1aa225ec1198573147a4e2480191c6a67751348064e6784664bda930d2611cce4bda8d6ce9b13d246b2970d3b11ede3a9487a857325c2495a710cc4b1f361ab48048f7d1c424cec7028bf319fe4bda63ac92521193da67cd86ad20123092994c23327113a6674c95612a654c567cd86ad20123722a99ca1f16464f8a74ccf9b0d5a3a648048dc92a664c549948f6925ee31d49d45533aac23e6c3568e9920123df45e88dc32a66507c74b8d2b1a6e395c8338edd1e6e428c7db91ef18163f02833d5611f361ab474c90091efa54cca0f8d2b1ce634dc79b90a319ba419c7e093a92946563c96090531c8e401c6c28727207e4a8a8f7ccdd1ce61e5c2c78d65100e0ff47ab8f232afe47ba833ccdd1d2e34ac72b8bd11b861e5c2c793a929463edc82981c51aca0c5c1fe8f571e4647be8f784f1002a419c93e90be9c9b313c7264e99aac254cca0f8d2b1a6e3e6c3568e992b024c5480487a52a1a3df46e48f372146541476e93931e321e5c6789538a7273f040a490c0ab035584ac08d371a563a6472b8c031f82036c0b093e2ab033e6c3568e991a56395c7bf8f37211954166278ee72a0a35427c9cf9b0d5a40247be8c0a980727a478c4c0b81b6302a851cc03214551e67c994789ee33e4cac08f70a0a74e4c8295443a886300c6e84f9b9f263e6a8f5d443180647aa612cfab184940369c9900c9f833e4c7e053e3a886300c9f14f4d9e9a3dc26e4cdc91849462ea218c0323153cdeab08c949e3339cc3cb8cdd0b1e3cd493b880707fa3d5cabf959928c647bc2789067238e49f6505927c992b300ca2189251929507e7c98c251f361ab48048faa992b205c9f14c7d9f963bcc6e25329a65231f492b8c950956507a6a8d31324ae354498d4bd19b263664a0f4c19801a30643fb5533aa662c8c5be4ef39f7a36645e88ef2aa673e4c6128f9b0d5a54cc9c98f931e323b7469b8f371ce634ac74b8f47100e3fbc7ab8d7b09e23b9c98a944d201a55fc8b48fc10292356c9d490450e6e543436095251c3554ce8048dc8a2d316a40a385c920cd55fe3ce957e9e333c645918b7ca753370c8604f199a6e3c6466e8d31275239cc74b916905520574a998fef290a40fc6b28fd125f13c666128f9327262df45fa8f9b0d5a3cdc78c8ee7262a40249df8c771efa37248468ef5289a313c99d900d21be54148678e25044a21ac2358eaf231e3f0475b81472992528c96a9053216e4bc492b4f199f263e6c35690091af62df478c8c25272637247be8b7d189e4fdc80692411d2e34ac9b4800d0fee3fbca9792d926d200347cc8fef0fee219474b8d2b1ce634dc6ba8d7728c6066c757914519a249ea96cd2d91b863edc7578d64a483249477a4f199e3231ac5f78e671d5e3a5c6958fef2a5e35949208d931fe62f449c44ff39fe6401a97ccd7324814ea66128f931f361ab48048faaa9934304a648e1a9af70034a9993699d2e34ac9b44f199d2e34ac69b8f192652370c7b78fcb1a9635ea78cce732a163dbc9d88d7f046a3d1c4038f57256e470c1b68f18aa1739cc6c18b952a163d1c79cd57f100d3cde7c98c251f361ab48048faa9d433a5c6bd4c039f26300aa21d4431f273e4c9c9c471184a4e4c7508f371e721ab480493a91f553cde79b92f9272653dc88b9215260645d492494a91f06396462a8df721b651ea924cc251e6e4be4a7b9117242a4e4c92495171fae458ca7b9117242a31dc79b92f926063154ac590dea2eb2df479b92f929ee445c90a930321b651ea7ebcf3725f21f2c36f90b6a22f4e4c88b8f831fae45d46128fd72726445c7d590090d5a3e6ca7b8db31c1245fc0be8d7f1e6e49745be83591aaa0dec0748f8b1bf645448b18d3316624d846c48e65209e3aac7e24d559d5e53aa8bad4a929a645d41b68d551f793f5e6128fd71a6a337488b939322c6))) (q (q (ReplayFast.packedGroup 6 0x25c46e24e739d3233b47cd86ad201237247be82a91a5a39cc66f91cb244e1e0c6648bbb100e330493d8eb71d263d047a64f7d96fa3e6c35690091efa4b9c6e44c15982a3e6c9aa8d3aa16742cc67652e799da305449292e699db3a64676956d177650e467594d301ae34c475754d399d6534ca214eaf9d5e2a6ca6c8fc0a887224c50f9442a9a72c8c6754ced99d62c8c5be4ceb9d3233ac67694d322e63dc46c18fc101b62df28b9cf9b0d5a402461254d3aada534c8b9922f100e507ca1c8e971a5630cc73a8eaf1ac950e674c94792871360e74c8e9d1d2e34ac7398cdf1b06414440392b72afe470c52e8e009b073a7474c8d831d2e34ac7398cdf16fa3ff460c8f6f081e518c99190db18da416492b54639a56518c5e891c713d2201ca974bd197a2370c7db4e759d323a7466f8d2b1cea3e046b9917c9b073a6474e8cdf1ce634ac6c1802f2a5e201c95b91c2a8c73a747398bd128c627a4403932e982b305474c4ceb99d63a6274ece9d1d3133b66768e999d325584a994e999d32498c61192911ce642346968cdd1dce0494299802903823ef46a893891f9637a47db8d7f1eae4fd488d8fc11cfa1e5c6b24cdd99ba498c9bb931499bb4a446118e9924c633747738125005207047de93891f96501c7db4cdda52242349318f9b0d5a337462590091b9142369488c231d32498c7cd86ad211a4e9c773802903823ef49c48fb7280e40248515407a80e4fd47e053a7a4c64e9c72a8b7d24c63b047cd86ad20123df47af508da4c63a648469263274e498c7608f9b0d5a2df48048f7d1ebe3722846c1251f7a3f2a9d3d3a721194a467cd86ad20123092611cc2324c53ef601481c11f79308e61193149cab3e6c35690091b91312e1548d2d18963a6472a8f9b0d5a39249488f4d1d6e3a4c0dc906d24f614f47ec4c239d32312c72a8c231d323cc40148fbd2181308e611937c9eaf24fc6bf88071eae0db4838955b22a635848e353a79d323e6c35693a720123df29bece9926fa31a486094312315498e98a9263283e3dc474c8d371a563a5c9fa8fc11af63b9c5fa879719ba31ec75a8c7d1aca520c9bf880698fb1e5c74b8d2b18fa539c3208501210e3edc93b8d7525fd2fd66bd8ee71d3255847cd86ad17ea31ec63690db211a3134540941720123df469d89252a56199c9f1552ba39a54aa86dd3f51f8234ac69b8e7316fa436c86b8edd20a654bc18b88071eae4adc1b68c6b2aae3802635cc6b18fa471c651817d1aea3db263dcc7b141a4c8c6278d789af73a649fa8fc11d2e34ac69b8e731af6395c79b87971e52520c9898ee518fa35fc320911a9dcb3b945068e4c9e6f35ec79b908c9af734ac74c8b7d1af6436c7f78edd2a5d31b663692571aa2539c9d84fbda3363ef2931d3151f36498c7b88e991f361ab48048c2520ae4c6c6ad8ee71d2e34ac7398d371d323b94aa491811dce34ac750802f0e3654bc4038f57208a362c2788cf322d24cea8c0cf6f23024ec4a26900d0b924c3c70090510f3a3ce298dcfc11ab64c6a82bcb7d20ae34ac6ad8f46a0af036c7e05263a4c6507c82b92c51a963dbc63b90df1a6e3a5c69587971ffa07146b2880726fe47ba86fcfc121be4ec4a7390c098ef352c7cd86ad20123df4962908d18ee31b46698f649a973e6c35690091efa4b1474b8d2b1ce6352c4038d492ab2302c7e04d499f361ab48048f7d258a423463b8c6d1a92334c92b5559805e55626a5cd4b1a6e3a649bf90451b02472464b8e1b2936469a63bcc4d1dce3a6463b81b521c211aca64949b234d4b169628f931f81437e74c90df0f961b7c8d352c59a563a5c72b8d37258a3254a418ffd1edd520e0e291eea58b34dc74b8d2b1ce63a64772802f1b061c6c64a92c50b1e33743cb94831bbe40fc9ca897f07be3ea48aa4d819b023aa466b4c95aac232548464dc5a38e2eea6a4cd491ff9520e38d802f0b1e1e5ca41531b9dce437c98d8ee721be35247508dc4a1bf31dc627886b1622437a8c0c1a3014a460298dcf6f2762539c98d4f479d2e55246bd4e99aac23a647a38b231d313d1e50f93e2a34f31a49be91a69d333a647a38cb51f36498c82b8ee7262a4dde7cd86ad20123df49bb4cb59e8e3b9c74c8f9b0d5a32d465b90dd1e6a40247b88e211a5a0aa46e48e491e9a3a4c0dc927b100e3fbc79191c106ea005429e90a71e59388674c8f351f361ab48048b7d1c42372279acf3516fa3b9c7cd86ad20123df46e48f5f9f363d7a86ecf9b0d5a40246124f2d9e5a43727a3ce991f363d1c931941f20ae3dfc62c93151f361ab494790091efa3a64931905729523e6c35690091efa3ef472993911c2641046f34c599f361ab48048f7d18b252a498a4c599f361ab48048f7d18b2394c8a78ffb1cce4a428a7c9d9229d52a69c894a89bcf08cc8cd528f9f363a649319057251e3b744f48a8d046a3f047db8fcb10d64ca462c8de6a51f4c549478f7d1f361ab4804528f9f363a649319057272252a4625928f27fe364c6cc9329271251cc98f94131a7551cea3f9472a7ff3e6c3568f411e9a3a6c6968e7327fe201c7f7937f100a3a948e3890121ee3a1c7538c0320a63f047aa90c0a7ff3a6c6968eaf24ed52a6a548c4b1ca6468c7098ffb1a764ffc6508eeb23ba1b1a9c8d1a3229d3dfe7cd86ad20123d1c851528f825e25ec947508daac2) (ReplayFast.packedGroup 2 0x3bcc7be82a91a5a3ef48598dc309ba51c46df8e9b2a163712724ce491e9a3a4c75a80db1f8130968048c24a89b3a646768e731f361ab48048dc91efa0aa46968cdf289a33b474c82a91a5a337c0929329216608cc4bd838d09ba51c46df92f7269e3712a26ce49289a3d348068e9303720d143dd93e89b8b)) (q (ReplayFast.packedGroup 1 0x33b27cdcf9b16462df27cdcced1f364c548d18c149f373e6c3568c251d3a3a646768f7d16fa3e6c3568cdf201237247248ced1d323a74739944d1f96) (ReplayFast.packedGroup 0 0x131519da3e6c60a4ceda346)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000040040040100000000000440000020040400000402000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040040040100000000000440000020040400000402000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ _s 11 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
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
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  exact peel_all [9,25,34,58,66,77,102,106,152,162,174,186,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b17,b29,b33,b38,b51,b53,b76,b81,b87,b93,b102]) rfl
